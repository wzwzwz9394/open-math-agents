import OMAReductions.R_OeisA238902_conjecture_2_R1

/-!
A signed character sum criterion for the triangular double prime count.

Write K = (n+1)/2 and D(k) = 8 pi(pi(k*n)) + 1. Sample every Jacobi
character on the same interval of length K * D(K).

H1 is a general incomplete-period bound. If m is not triangular then
8*m+1 is not a square (an odd square is (2*j+1)^2). A prime with odd
exponent in this modulus gives, by CRT, a unit with symbol -1.
Multiplication by it interchanges the positive and negative classes.
Full periods cancel and the final segment contains at most half the
totient in positive entries.

H2 asks for an aggregate lower bound at the sampled moduli. This is the
open analytic input. A square modulus contributes one on every unit,
but tails at the other moduli have signs. No converse is assumed.
-/

namespace OMA.R_OeisA238902_conjecture_2_R1_H2_R2

def H1 : Prop :=
  ∀ m M : ℕ, ¬ m.IsTriangular →
    2 * (∑ a ∈ Finset.range M, jacobiSym (a : ℤ) (8 * m + 1)) ≤
      (Nat.totient (8 * m + 1) : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    let K := (n + 1) / 2
    let D := fun k : ℕ => 8 * Nat.primeCounting (Nat.primeCounting (k * n)) + 1
    (∑ k ∈ Finset.Icc 1 K, (Nat.totient (D k) : ℤ)) <
      ∑ k ∈ Finset.Icc 1 K,
        2 * (∑ a ∈ Finset.range (K * D K), jacobiSym (a : ℤ) (D k))

theorem main : H1 → H2 → OMA.R_OeisA238902_conjecture_2_R1.H2 := by
  intro h1 h2 n hn
  by_contra h
  apply (not_le_of_gt (h2 n hn))
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  apply h1 (Nat.primeCounting (Nat.primeCounting (k * n)))
  intro ht
  exact h ⟨k, hk1, hk2, ht⟩

end OMA.R_OeisA238902_conjecture_2_R1_H2_R2

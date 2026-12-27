import OMAReductions.R_oeis_a182580_R1

-- Reduction oeis-a182580.R1.H1.R1 of step oeis-a182580.R1.H1
-- Credit: @Williamwzy18

namespace OMA.R_oeis_a182580_R1_H1_R1

open Nat OMA.S_oeis_a182580

/-- H1: every 2k-term Zeckendorf index list bounded by 4k+3 is described by three cut points
1 <= p <= q <= r <= 2k+1 (start from (4k+3, 4k+1, ..., 5) and shift the suffix at p, then q, then r). -/
def H1 : Prop := ∀ k : ℕ, ∀ l : List ℕ, l.IsZeckendorfRep → l.length = 2*k →
  (∀ i ∈ l, i ≤ 4*k+3) → ∃ p q r : ℕ, 1 ≤ p ∧ p ≤ q ∧ q ≤ r ∧ r ≤ 2*k+1 ∧
  l = (List.range (2*k)).map (fun i => 4*k+5 - 2*(i+1) - ((if p ≤ i+1 then 1 else 0) + (if q ≤ i+1 then 1 else 0) + (if r ≤ i+1 then 1 else 0)))

/-- H2: telescoping Fibonacci sum identity for the three-cut-point family. -/
def H2 : Prop := ∀ k p q r : ℕ, 1 ≤ p → p ≤ q → q ≤ r → r ≤ 2*k+1 →
  (((List.range (2*k)).map (fun i => 4*k+5 - 2*(i+1) - ((if p ≤ i+1 then 1 else 0) + (if q ≤ i+1 then 1 else 0) + (if r ≤ i+1 then 1 else 0)))).map fib).sum
    + fib (4*k+4-2*p) + fib (4*k+3-2*q) + fib (4*k+2-2*r) = fib (4*k+4) - 1

/-- H3: no square lies strictly below L^2 in the three-cut-point family, L = fib(2k) + fib(2k+2). -/
def H3 : Prop := ∀ k : ℕ, 12 < k → ∀ p q r : ℕ, 1 ≤ p → p ≤ q → q ≤ r → r ≤ 2*k+1 →
  fib (4*k+4-2*p) + fib (4*k+3-2*q) + fib (4*k+2-2*r) > fib (4*k) + 1 →
  ¬ IsSquare ((fib (2*k)+fib (2*k+2))^2 -
    (fib (4*k+4-2*p) + fib (4*k+3-2*q) + fib (4*k+2-2*r) - (fib (4*k) + 1)))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a182580_R1.H1 := by
  intro h1 h2 h3 k hk l ok len bd lt
  obtain ⟨p, q, r, hp, hpq, hqr, hr, hl⟩ := h1 k l ok len bd
  have sum := h2 k p q r hp hpq hqr hr
  rw [← hl] at sum
  have cap := OMA.R_oeis_a182580_R1.square_cap k
  have e1 : fib (4*k+4) = fib (4*k+3) + fib (4*k+2) := by
    have h := fib_add_two (n := 4*k+2)
    rw [show 4*k+2+1 = 4*k+3 by omega, show 4*k+2+2 = 4*k+4 by omega] at h
    rw [h]
    omega
  have e2 : fib (4*k+2) = fib (4*k+1) + fib (4*k) := by
    have h := fib_add_two (n := 4*k)
    rw [show 4*k+1 = 4*k+1 by omega, show 4*k+2 = 4*k+2 by omega] at h
    rw [h]
    omega
  have e3 : fib (4*k+3) = fib (4*k+2) + fib (4*k+1) := by
    have h := fib_add_two (n := 4*k+1)
    rw [show 4*k+1+1 = 4*k+2 by omega, show 4*k+1+2 = 4*k+3 by omega] at h
    rw [h]
    omega
  have key : fib (4*k+4) - 1 = (fib (2*k)+fib (2*k+2))^2 + fib (4*k) + 1 := by
    have hpos : 0 < fib (4*k+4) := Nat.fib_pos.mpr (by omega)
    omega
  rw [key] at sum
  have big : fib (4*k+4-2*p) + fib (4*k+3-2*q) + fib (4*k+2-2*r) > fib (4*k) + 1 := by
    omega
  have eq : (l.map fib).sum = (fib (2*k)+fib (2*k+2))^2 -
      (fib (4*k+4-2*p) + fib (4*k+3-2*q) + fib (4*k+2-2*r) - (fib (4*k) + 1)) := by
    omega
  rw [eq]
  exact h3 k hk p q r hp hpq hqr hr big

end OMA.R_oeis_a182580_R1_H1_R1

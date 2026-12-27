import OMAReductions.R_oeis_a237768_R1_H1_R1
import Mathlib

/-!
# Transporting witnesses across simultaneous prime boundaries
Source: https://oeis.org/A237768 (Zhi-Wei Sun). Statement by @eltociear.
Credit: @Zihanbubu.

Maintain an odd prime and an odd complement at even arguments. The odd
argument immediately following costs nothing. A two-step advance with the
same prime is blocked only if *every* old complement x hits a prime x+2.
Then H2 asks for a pair with the forward gap at p no larger than the
backward gap at x+2. Its right side has no Sophie Germain test at a new
index. H1 is a general prime-counting plateau lemma.

H2 is conjectural. A sieve through 40000 found 19 simultaneous boundaries
for even destinations from 84 onwards, all passing the gap test.
-/

namespace OMA.R_oeis_a237768_R1_H1_R1_H2_R1
open Filter Finset OMA.S_oeis_a237768
open scoped Topology

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ b → (∀ t : ℕ, a < t → t ≤ b → ¬ t.Prime) →
    Nat.primeCounting a = Nat.primeCounting b

def H2 : Prop :=
  ∀ m : ℕ, 82 ≤ m → m % 2 = 0 →
    (∃ p x : ℕ, p.Prime ∧ 2 < p ∧ 3 ≤ x ∧ p + x = m ∧
      IsSophieGermain (Nat.primeCounting x)) →
    (∀ p x : ℕ, p.Prime → 2 < p → 3 ≤ x → p + x = m →
      IsSophieGermain (Nat.primeCounting x) → (x + 2).Prime) →
    ∃ p x d : ℕ, p.Prime ∧ 2 < p ∧ 3 ≤ x ∧ p + x = m ∧
      IsSophieGermain (Nat.primeCounting x) ∧ 2 ≤ d ∧ d + 1 ≤ x ∧
      (p + d).Prime ∧ (∀ t : ℕ, x + 2 - d < t → t < x + 2 → ¬ t.Prime)

lemma evenStep (h : H1) {p x : ℕ} (hp : p.Prime) (hp' : 2 < p)
    (hx : 3 ≤ x) (he : (p + x) % 2 = 0) :
    Nat.primeCounting x = Nat.primeCounting (x + 1) := by
  apply h _ _ (by omega)
  intro t ht hle ht'
  have hpodd := hp.eq_two_or_odd
  have := ht'.eq_two_or_odd
  omega

lemma positive {p x n : ℕ} (hp : p.Prime) (hx : 3 ≤ x)
    (he : p + x = n) (hs : IsSophieGermain (Nat.primeCounting x)) : 0 < a n := by
  apply Finset.card_pos.mpr
  refine ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, ?_⟩⟩
  rwa [show n - p = x by omega]

theorem main : H1 → H2 → OMA.R_oeis_a237768_R1_H1_R1.H2 := by
  intro h g n hn hne
  have allEven : ∀ k : ℕ, ∃ p x : ℕ, p.Prime ∧ 2 < p ∧ 3 ≤ x ∧
      p + x = 82 + 2 * k ∧ IsSophieGermain (Nat.primeCounting x) := by
    intro k
    induction k with
    | zero =>
      refine ⟨79, 3, by decide, by decide, by decide, rfl, ?_⟩
      change (Nat.primeCounting 3).Prime ∧ (2 * Nat.primeCounting 3 + 1).Prime
      decide
    | succ k ih =>
      by_cases hAll : ∀ p x : ℕ, p.Prime → 2 < p → 3 ≤ x → p + x = 82 + 2 * k →
          IsSophieGermain (Nat.primeCounting x) → (x + 2).Prime
      · obtain ⟨p, x, d, hp, hp', hx, he, hs, hd, hd', hj, hw⟩ :=
          g (82 + 2 * k) (by omega) (by omega) ih hAll
        refine ⟨p+d, x+2-d, hj, by omega, by omega, by omega, ?_⟩
        rw [h _ x (by omega) (fun t ht hle => hw t ht (by omega))]
        exact hs
      · push Not at hAll
        obtain ⟨p, x, hp, hp', hx, he, hs, hb⟩ := hAll
        refine ⟨p, x+2, hp, hp', by omega, by omega, ?_⟩
        have heq := evenStep h hp hp' hx (by omega)
        have eq2 : Nat.primeCounting (x+1) = Nat.primeCounting (x+2) := by
          apply h _ _ (by omega)
          intro t ht hu
          rwa [show t = x+2 by omega]
        rwa [← eq2, ← heq]
  obtain ⟨p, x, hp, hp', hx, he, hs⟩ := allEven ((n-82)/2)
  by_cases hpar : n % 2 = 0
  · exact positive hp hx (by omega) hs
  · apply positive (x := x+1) hp (by omega) (by omega)
    rwa [← evenStep h hp hp' hx (by omega)]

end OMA.R_oeis_a237768_R1_H1_R1_H2_R1

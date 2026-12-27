import OMAStatements.S_oeis_a003001

-- Reduction oeis-a003001.R2 of OEIS A003001 (Smeets's conjecture on reduced numbers of
-- multiplicative persistence p ≠ 2): eliminates IsReduced and low persistences p = 0, 1,
-- reducing the conjecture via p10 to finiteness of zero-free, non-multiple-of-10, 7-smooth
-- numbers of persistence p ≥ 2.

namespace OMA.R_oeis_a003001_R2

open OMA.S_oeis_a003001

/-- **Low-persistence finiteness, injectivity on reduced numbers, and 7-smooth digit-product structure.**
1. Only finitely many reduced numbers have persistence `0` (the single digits `0..9`), and only
   finitely many have persistence `1` (in fact none, since `p10 n < 10` implies `p10 (p10 n) = p10 n`).
2. `p10` is injective on `IsReduced` numbers.
3. Every reduced number `n` with `persistence n ≥ 3` maps under `p10` to an integer `m = p10 n`
   satisfying `10 ≤ m`, `¬ (10 ∣ m)`, `0 ∉ Nat.digits 10 m`, `m` is `7`-smooth
   (every prime divisor of `m` is `≤ 7`), and `persistence m = persistence n - 1`. -/
def H1 : Prop :=
  {n : ℕ | IsReduced n ∧ persistence n = 0}.Finite ∧
  {n : ℕ | IsReduced n ∧ persistence n = 1}.Finite ∧
  (∀ m n : ℕ, IsReduced m → IsReduced n → p10 m = p10 n → m = n) ∧
  (∀ n : ℕ, IsReduced n → 3 ≤ persistence n →
    10 ≤ p10 n ∧
    ¬ (10 ∣ p10 n) ∧
    0 ∉ Nat.digits 10 (p10 n) ∧
    (∀ q : ℕ, q.Prime → q ∣ p10 n → q ≤ 7) ∧
    persistence (p10 n) = persistence n - 1)

/-- **Finiteness of zero-free 7-smooth numbers of persistence `p ≥ 2`.**
For every `p ≥ 2`, there are only finitely many integers `m ≥ 10` with `¬ (10 ∣ m)`, no decimal
digit `0`, all prime factors `≤ 7`, and `persistence m = p`.

Because every positive `7`-smooth integer is attained as `p10 n` for a unique reduced `n`,
this hypothesis is equivalent to Smeets's conjecture for all `p ≥ 3` while completely eliminating
`IsReduced` and isolating the open zero-free `7`-smooth persistence problem. -/
def H2 : Prop :=
  ∀ p : ℕ, 2 ≤ p →
    {m : ℕ | 10 ≤ m ∧ ¬ (10 ∣ m) ∧ 0 ∉ Nat.digits 10 m ∧
      (∀ q : ℕ, q.Prime → q ∣ m → q ≤ 7) ∧
      persistence m = p}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003001.main := by
  rintro ⟨h0, h1, hinj, hstruct⟩ h2 p hp
  by_cases hp0 : p = 0
  · subst hp0
    exact h0
  by_cases hp1 : p = 1
  · subst hp1
    exact h1
  have hp3 : 3 ≤ p := by omega
  have hT := h2 (p - 1) (by omega)
  have hsub : p10 '' {n : ℕ | IsReduced n ∧ persistence n = p} ⊆
      {m : ℕ | 10 ≤ m ∧ ¬ (10 ∣ m) ∧ 0 ∉ Nat.digits 10 m ∧
        (∀ q : ℕ, q.Prime → q ∣ m → q ≤ 7) ∧
        persistence m = p - 1} := by
    rintro m ⟨n, ⟨hnred, hnpers⟩, rfl⟩
    obtain ⟨h10, hndvd, hno0, h7, hrec⟩ := hstruct n hnred (by omega)
    exact ⟨h10, hndvd, hno0, h7, by omega⟩
  have hinjOn : Set.InjOn p10 {n : ℕ | IsReduced n ∧ persistence n = p} := by
    intro a ha b hb hab
    exact hinj a b ha.1 hb.1 hab
  exact (hT.subset hsub).of_finite_image hinjOn

end OMA.R_oeis_a003001_R2

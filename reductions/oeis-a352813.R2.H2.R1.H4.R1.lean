import OMAReductions.R_oeis_a352813_R2_H2_R1

/-!
Reduction of the step oeis-a352813.R2.H2.R1.H4: for n > 38, an optimal subset of {1, ..., 2n} with
fewer than n elements has a companion with exactly n elements and the same product.  (This is the
conjecture a(n) = A038667(2n) of OEIS A352813 for n > 38.)

-- Credit: @Pampasgras
-- Source: OEIS A352813 and A038667 (the conjecture was checked there for n <= 70 by M. Alekseyev).

The range n > 38 is cut into two finite slices and a tail.

* `H1`: 38 < n <= 39, that is n = 39.
* `H2`: 39 < n <= 40, that is n = 40.
* `H3`: n > 40 (the open core).

The finite slices are computations: for each n one shows that no product of a subset of
{1, ..., 2n} lies strictly between the best balanced product P and its complement (2n)! / P, by a
meet-in-the-middle search over the odd divisors of (2n)!, each kept as the multiple d * 2^s in a
fixed octave [T, 2T).  For n = 39 and 40 the two lists of the search are built once per kernel check
and then scanned for several divisors c of a third part of (2n)!: multiplying a list by c / 2^k keeps
its order, so each c only costs one scan.

`step_imp_H1`, `step_imp_H2`, `step_imp_H3`: the step implies each hypothesis, so nothing stronger
than the step is assumed.
-/

namespace OMA.R_oeis_a352813_R2_H2_R1_H4_R1

def H1 : Prop := ∀ n : ℕ, 38 < n → n ≤ 39 → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) →
    (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) S ≤ OMA.S_oeis_a352813.diff (2 * n) T) →
    S.card < n →
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) ∧ T.card = n ∧ ∏ x ∈ T, x = ∏ x ∈ S, x

def H2 : Prop := ∀ n : ℕ, 39 < n → n ≤ 40 → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) →
    (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) S ≤ OMA.S_oeis_a352813.diff (2 * n) T) →
    S.card < n →
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) ∧ T.card = n ∧ ∏ x ∈ T, x = ∏ x ∈ S, x

def H3 : Prop := ∀ n : ℕ, 40 < n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) →
    (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) S ≤ OMA.S_oeis_a352813.diff (2 * n) T) →
    S.card < n →
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) ∧ T.card = n ∧ ∏ x ∈ T, x = ∏ x ∈ S, x

theorem main : H1 → H2 → H3 → OMA.R_oeis_a352813_R2_H2_R1.H4 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a352813_R2_H2_R1.H4
  intro n hn
  rcases Nat.lt_or_ge 39 n with h39 | h39
  · rcases Nat.lt_or_ge 40 n with h40 | h40
    · exact h3 n h40
    · exact h2 n h39 h40
  · exact h1 n hn h39

theorem step_imp_H1 : OMA.R_oeis_a352813_R2_H2_R1.H4 → H1 :=
  fun h n hn _ => h n hn

theorem step_imp_H2 : OMA.R_oeis_a352813_R2_H2_R1.H4 → H2 :=
  fun h n hn _ => h n (by omega)

theorem step_imp_H3 : OMA.R_oeis_a352813_R2_H2_R1.H4 → H3 :=
  fun h n hn => h n (by omega)

end OMA.R_oeis_a352813_R2_H2_R1_H4_R1

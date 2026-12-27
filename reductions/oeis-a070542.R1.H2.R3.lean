import OMAReductions.R_oeis_a070542_R1
import Mathlib

-- Reduction oeis-a070542.R1.H2.R3 of step oeis-a070542.R1.H2
-- Credit: @markbentzjr

/-!
The band n/2 < p <= 2n/3 alone misses legitimate pairs, e.g. 5 + 101
at n = 53. Check n < 4096 directly, allowing either of two base-p carries.
For larger n first remove the cases with a small carrying prime. For the
rest, correlate the primes in the band with the reflected primes 2n - r.
The cyclic modulus is just larger than the width of the band, so there
are no spurious coincidences. Split the correlation at frequencies k
for which some multiple j*k, 1 <= j <= log_2 n, is within log_2 n of zero.

Source: https://oeis.org/A070542. The two-carry test and factorial gcd
shortcut adapt @Eloitor's oeis-a070542.R1.H2.R2. The finite check here
searches a fixed set of 42 primes instead of storing a witness per n.
-/

namespace OMA.R_oeis_a070542_R1_H2_R3

open Finset

-- The major arcs supply at least 3/4 of the zero frequency contribution.
def H1 : Prop := ∀ n : ℕ, 4096 ≤ n →
    (∀ p : ℕ, p < 128 → p.Prime → (p ≤ 2*(n%p) ∨ p^2 ≤ 2*(n%p^2)) →
      ¬ (2*n-p).Prime) →
    let I := Ioc (n/2) (2*n/3)
    let P := I.filter Nat.Prime
    let Q := I.filter fun r => (2*n-r).Prime
    let M := 2*(n/12)+2
    let L := Nat.log 2 n
    let A := univ.filter fun k : ZMod M =>
      ((Icc 1 L).filter fun j => (j*k.val+L)%M ≤ 2*L).Nonempty
    let F := fun k : ZMod M => (∑ p ∈ P, ∑ r ∈ Q,
      ZMod.stdAddChar (((p : ZMod M) - (r : ZMod M)) * k)).re
    3 * (P.card : ℝ) * Q.card ≤ 4 * ∑ k ∈ A, F k

-- Only a one-sided bound on the remaining signed sum is needed.
def H2 : Prop := ∀ n : ℕ, 4096 ≤ n →
    (∀ p : ℕ, p < 128 → p.Prime → (p ≤ 2*(n%p) ∨ p^2 ≤ 2*(n%p^2)) →
      ¬ (2*n-p).Prime) →
    let I := Ioc (n/2) (2*n/3)
    let P := I.filter Nat.Prime
    let Q := I.filter fun r => (2*n-r).Prime
    let M := 2*(n/12)+2
    let L := Nat.log 2 n
    let A := univ.filter fun k : ZMod M =>
      ((Icc 1 L).filter fun j => (j*k.val+L)%M ≤ 2*L).Nonempty
    let F := fun k : ZMod M => (∑ p ∈ P, ∑ r ∈ Q,
      ZMod.stdAddChar (((p : ZMod M) - (r : ZMod M)) * k)).re
    (-(3 * (P.card : ℝ) * Q.card) < 4 * ∑ k ∈ Aᶜ, F k)

lemma pair {n p : ℕ} (hlt : p < n) (hp : p.Prime) (hq : (2*n-p).Prime)
    (hc : p ≤ 2*(n%p) ∨ p^2 ≤ 2*(n%p^2)) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a ∣ Nat.choose (2*n) n ∧
      b ∣ Nat.choose (2*n) n ∧ a+b = 2*n := by
  refine ⟨p, 2*n-p, hp, hq, by omega, ?_, hq.dvd_choose (by omega) (by omega)
    (by omega), by omega⟩
  obtain ⟨j,hj,carry⟩ : ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*(n%p^j) := by
    rcases hc with h | h
    · exact ⟨1, le_rfl, by simpa using h⟩
    · exact ⟨2, by decide, h⟩
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _),
    show 2*n-n = n by omega]
  have hj' := Nat.le_log_of_pow_le hp.one_lt
    (carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
  apply Nat.ne_of_gt
  apply card_pos.mpr
  refine ⟨j, ?_⟩
  rw [mem_filter, mem_Ico, ← two_mul]
  exact ⟨⟨hj, Nat.lt_succ_of_le hj'⟩, carry⟩

lemma primeTest {q : ℕ}
    (h : (q ≤ 90 ∧ q.Prime) ∨ (90 < q ∧ q < 8192 ∧ q.gcd (Nat.factorial 90) = 1)) :
    q.Prime := by
  rcases h with ⟨_, hq⟩ | ⟨hlo, hhi, hg⟩
  · exact hq
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro r hr hs hd
  have : q.sqrt < 91 := Nat.sqrt_lt.mpr (by omega)
  have hdiv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < r) (by omega : r ≤ 90))
  rw [hg, Nat.dvd_one] at hdiv
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma initial (n : ℕ) (hn : 1 ≤ n) (ht : n < 4096)
    (no : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Nat.choose (2*n) n ∧
      q ∣ Nat.choose (2*n) n ∧ p+q = 2*n) :
    n ∈ ({1,2,3,4,6,10,15,26,28,64} : Set ℕ) := by
  let primes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,
    83,89,97,103,107,109,113,127,131,139,149,151,157,167,179,181,193,257,271,307,331]
  have hp : primes.all (fun p => decide p.Prime) = true := by decide +kernel
  have check : (List.range 4096).all (fun m =>
      decide (m ∈ ([0,1,2,3,4,6,10,15,26,28,64] : List ℕ)) ||
      primes.any (fun p =>
        let q := 2*m-p
        decide (p < m ∧ (p ≤ 2*(m%p) ∨ p^2 ≤ 2*(m%p^2)) ∧
          ((q ≤ 90 ∧ q.Prime) ∨ (90 < q ∧ q < 8192 ∧ q.gcd (Nat.factorial 90) = 1))))) =
      true := by decide +kernel
  have h := List.all_eq_true.mp check n (List.mem_range.mpr ht)
  rcases Bool.or_eq_true_iff.mp h with e | e
  · have he := of_decide_eq_true e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact he.resolve_left (by omega)
  · obtain ⟨p, hm, he⟩ := List.any_eq_true.mp e
    obtain ⟨hlt,hc,hq⟩ := of_decide_eq_true he
    exact (no (pair hlt (of_decide_eq_true (List.all_eq_true.mp hp p hm))
      (primeTest hq) hc)).elim

lemma orthogonal {M : ℕ} [NeZero M] (P Q : Finset ℕ)
    (hne : ∀ p ∈ P, ∀ r ∈ Q, (p : ZMod M) ≠ r) :
    (∑ k : ZMod M, (∑ p ∈ P, ∑ r ∈ Q,
      ZMod.stdAddChar (((p : ZMod M) - (r : ZMod M)) * k)).re) = 0 := by
  rw [← Complex.re_sum, sum_comm]
  suffices h : (∑ p ∈ P, ∑ k : ZMod M, ∑ r ∈ Q,
      ZMod.stdAddChar (((p : ZMod M) - (r : ZMod M)) * k)) = 0 by rw [h, Complex.zero_re]
  apply sum_eq_zero
  intro p hp
  rw [sum_comm]
  apply sum_eq_zero
  intro r hr
  exact AddChar.sum_eq_zero_of_ne_one
    (ZMod.isPrimitive_stdAddChar M (sub_ne_zero.mpr (hne p hp r hr)))

theorem main : H1 → H2 → OMA.R_oeis_a070542_R1.H2 := by
  rintro h₁ h₂ n ⟨hn, no⟩
  by_cases ht : n < 4096
  · exact initial n hn ht no
  exfalso
  have small : ∀ p : ℕ, p < 128 → p.Prime → (p ≤ 2*(n%p) ∨ p^2 ≤ 2*(n%p^2)) →
      ¬ (2*n-p).Prime := fun p _ hp hc hq => no (pair (by omega) hp hq hc)
  let I := Ioc (n/2) (2*n/3)
  let P := I.filter Nat.Prime
  let Q := I.filter fun r => (2*n-r).Prime
  let M := 2*(n/12)+2
  have sep : ∀ p ∈ P, ∀ r ∈ Q, (p : ZMod M) ≠ r := by
    intro p hp r hr eq
    obtain ⟨bp,pp⟩ := mem_filter.mp hp
    obtain ⟨br,qq⟩ := mem_filter.mp hr
    obtain ⟨pl,pu⟩ := mem_Ioc.mp bp
    obtain ⟨rl,ru⟩ := mem_Ioc.mp br
    have shift : ((p-(n/2+1) : ℕ) : ZMod M) = ((r-(n/2+1) : ℕ) : ZMod M) := by
      rw [Nat.cast_sub (show n/2+1 ≤ p by omega), Nat.cast_sub (show n/2+1 ≤ r by omega), eq]
    rw [ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (show p-(n/2+1) < M by unfold M; omega),
      Nat.mod_eq_of_lt (show r-(n/2+1) < M by unfold M; omega)] at shift
    have : r = p := by omega
    subst r
    apply no (pair (by omega) pp qq (.inl ?_))
    rw [Nat.mod_eq_sub_mod (show p ≤ n by omega), Nat.mod_eq_of_lt (show n-p < p by omega)]
    omega
  have major := h₁ n (by omega) small
  have minor := h₂ n (by omega) small
  dsimp only at major minor
  have pos := add_lt_add_of_le_of_lt major minor
  rw [add_neg_cancel, ← mul_add, sum_add_sum_compl, orthogonal P Q sep, mul_zero] at pos
  exact lt_irrefl _ pos

end OMA.R_oeis_a070542_R1_H2_R3

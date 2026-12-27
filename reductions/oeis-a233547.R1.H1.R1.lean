import OMAReductions.R_oeis_a233547_R1
import Mathlib

/-!
# Sifting both translates, then bounding one-sided losses
Credit: @Zihanbubu. https://oeis.org/A233547. Part (i) of Sun's conjecture.

First remove composites witnessed by a prime at most max(256,n^(3/4))
whose square is at most the translate. At this point positivity is
a small-prime sieve question. On that common set, estimate the two
remaining losses separately. Late hits are deliberately overcounted:
even a factor above the square root of the translate can count.
The endpoint n/2 follows from the elementary product bound H1.
-/

namespace OMA.R_oeis_a233547_R1_H1_R1
open Filter Finset OMA.S_oeis_a233547
open scoped Topology

def H1 : Prop :=
  ∀ n k p : ℕ, 0 < k → 2*k < n →
    p^2 ≤ Nat.totient k * Nat.totient (n-k) + 1 → 2*p ≤ n

def H2 : Prop := by
  classical
  exact ∀ n : ℕ, 5 < n →
    let m := fun k => Nat.totient k * Nat.totient (n-k)
    let good := fun t : ℕ => ∀ p : ℕ, p.Prime → p ∣ t → p^2 ≤ t → 256 < p ∧ n^3 < p^4
    let S := (Ioo 0 n).filter fun k => 2*k < n ∧ 3 ≤ m k ∧ good (m k-1) ∧ good (m k+1)
    0 < S.card

def H3 : Prop := by
  classical
  exact ∀ n : ℕ, 5 < n →
    let m := fun k => Nat.totient k * Nat.totient (n-k)
    let good := fun t : ℕ => ∀ p : ℕ, p.Prime → p ∣ t → p^2 ≤ t → 256 < p ∧ n^3 < p^4
    let S := (Ioo 0 n).filter fun k => 2*k < n ∧ 3 ≤ m k ∧ good (m k-1) ∧ good (m k+1)
    let lateHit := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ 256 < p ∧ n^3 < p^4 ∧ 2*p ≤ n ∧ p ∣ t
    5 * (S.filter fun k => lateHit (m k-1)).card ≤ 2 * S.card

def H4 : Prop := by
  classical
  exact ∀ n : ℕ, 5 < n →
    let m := fun k => Nat.totient k * Nat.totient (n-k)
    let good := fun t : ℕ => ∀ p : ℕ, p.Prime → p ∣ t → p^2 ≤ t → 256 < p ∧ n^3 < p^4
    let S := (Ioo 0 n).filter fun k => 2*k < n ∧ 3 ≤ m k ∧ good (m k-1) ∧ good (m k+1)
    let lateHit := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ 256 < p ∧ n^3 < p^4 ∧ 2*p ≤ n ∧ p ∣ t
    5 * (S.filter fun k => lateHit (m k+1)).card ≤ 2 * S.card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a233547_R1.H1 := by
  classical
  intro bound sift left right n hn
  let m := fun k => Nat.totient k * Nat.totient (n-k)
  let good := fun t : ℕ => ∀ p : ℕ, p.Prime → p ∣ t → p^2 ≤ t → 256 < p ∧ n^3 < p^4
  let S := (Ioo 0 n).filter fun k => 2*k < n ∧ 3 ≤ m k ∧ good (m k-1) ∧ good (m k+1)
  let lateHit := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ 256 < p ∧ n^3 < p^4 ∧ 2*p ≤ n ∧ p ∣ t
  let L := S.filter fun k => lateHit (m k-1)
  let R := S.filter fun k => lateHit (m k+1)
  have aS : 0 < S.card := sift n hn
  have aL : 5 * L.card ≤ 2 * S.card := left n hn
  have aR : 5 * R.card ≤ 2 * S.card := right n hn
  have lt : (L ∪ R).card < S.card := by
    have := card_union_le L R
    omega
  obtain ⟨k,hk,free⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨ki,kn,km,gl,gr⟩ := mem_filter.mp hk
  have prime : ∀ t : ℕ, 2 ≤ t → t ≤ m k+1 → good t → ¬ lateHit t → t.Prime := by
    intro t ht ub gd out
    by_contra np
    have hp := Nat.minFac_prime (show t ≠ 1 by omega)
    have sq := Nat.minFac_sq_le_self (by omega : 0 < t) np
    obtain ⟨h1,h2⟩ := gd t.minFac hp (Nat.minFac_dvd t) sq
    exact out ⟨_, hp, h1, h2, bound n k _ (mem_Ioo.mp ki).1 kn (sq.trans ub), Nat.minFac_dvd t⟩
  refine card_pos.mpr ⟨k,mem_filter.mpr ⟨ki,kn,?_,?_⟩⟩
  · exact prime (m k-1) (by omega) (by omega) gl
      (fun h => free (mem_union_left R (mem_filter.mpr ⟨hk,h⟩ : k ∈ L)))
  · exact prime (m k+1) (by omega) le_rfl gr
      (fun h => free (mem_union_right L (mem_filter.mpr ⟨hk,h⟩ : k ∈ R)))

end OMA.R_oeis_a233547_R1_H1_R1

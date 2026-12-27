import OMAReductions.R_oeis_a233539_R1

/-!
# A233539(ii) via separate counts on arithmetic progressions

H1 is bounded, with a short initial segment of k to search even at
the upper end. For larger n use the multiples of d in [n/8,n/3].
H2 is solely about the image of a totient sum. Choose one progression
with few holes, counting distinct missing values rather than pairs.
H3 is solely about the one-based prime sequence, uniformly over the
same family of progressions. Both bounds use the same scale, inverse
square of the binary logarithm, motivated by two primality tests.

Finite calibration (not a proof of any hypothesis): for 60 ≤ n < 32768
the largest least witness k was 556 at n = 10865. From 32768 through
100000, tabulating totients and sieving primes, the maximum over n
of the minimum scaled hole fraction was 225/103 at n = 41681. Thus
using 2 instead of 3 in H2 would already fail there. The minimum
scaled prime-pair fraction over all tested n and d was 450/79.
Here scaled means multiplied by the square of the floored log.
-/

namespace OMA.R_oeis_a233539_R1_H2_R1

open OMA.S_oeis_a233539

def H1 : Prop :=
  ∀ n : ℕ, 59 < n → n < 32768 →
    ∃ k : ℕ, k ≤ 556 ∧ 0 < k ∧ k < n ∧ 4 ∣ Nat.totient (n - k) ∧
      let m := Nat.totient k + Nat.totient (n - k) / 4
      (prime m - m).Prime ∧ (prime m + m).Prime

def H2 : Prop :=
  ∀ n : ℕ, 32768 ≤ n →
    ∃ d : ℕ, 0 < d ∧ 12 ∣ d ∧ d^3 ≤ 64*n ∧
      let G := (Finset.range n).filter (fun m => n ≤ 8*m ∧ 3*m ≤ n ∧ d ∣ m)
      let K := (Finset.range n).filter (fun k => 0 < k ∧ 4 ∣ Nat.totient (n-k))
      let M := K.image (fun k => Nat.totient k + Nat.totient (n-k) / 4)
      (G \ M).card * (Nat.log 2 n)^2 ≤ 3 * G.card

def H3 : Prop :=
  ∀ n : ℕ, 32768 ≤ n → ∀ d : ℕ, 0 < d → 12 ∣ d → d^3 ≤ 64*n →
    let G := (Finset.range n).filter (fun m => n ≤ 8*m ∧ 3*m ≤ n ∧ d ∣ m)
    3 * G.card <
      (G.filter (fun m => (prime m - m).Prime ∧ (prime m + m).Prime)).card *
        (Nat.log 2 n)^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a233539_R1.H2 := by
  intro small holes pairs n hn
  by_cases h : n < 32768
  · obtain ⟨k, _, hk⟩ := small n hn h
    exact ⟨k, hk⟩
  have large := Nat.le_of_not_lt h
  obtain ⟨d, hd, h12, hsize, bound⟩ := holes n large
  have many := pairs n large d hd h12 hsize
  let G := (Finset.range n).filter (fun m => n ≤ 8*m ∧ 3*m ≤ n ∧ d ∣ m)
  let K := (Finset.range n).filter (fun k => 0 < k ∧ 4 ∣ Nat.totient (n-k))
  let M := K.image (fun k => Nat.totient k + Nat.totient (n-k) / 4)
  let P := G.filter (fun m => (prime m - m).Prime ∧ (prime m + m).Prime)
  have hit : ∃ m ∈ P, m ∈ M := by
    by_contra miss
    have sub : P ⊆ G \ M := by
      intro m hm
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hm).1, fun e => miss ⟨m, hm, e⟩⟩
    have cmp := Nat.mul_le_mul_right ((Nat.log 2 n)^2) (Finset.card_le_card sub)
    exact (not_lt_of_ge (le_trans cmp bound)) many
  obtain ⟨m, hm, hm'⟩ := hit
  obtain ⟨k, hk, eq⟩ := Finset.mem_image.mp hm'
  obtain ⟨kn, hk0, div⟩ := Finset.mem_filter.mp hk
  refine ⟨k, hk0, Finset.mem_range.mp kn, div, ?_⟩
  subst m
  exact (Finset.mem_filter.mp hm).2

end OMA.R_oeis_a233539_R1_H2_R1

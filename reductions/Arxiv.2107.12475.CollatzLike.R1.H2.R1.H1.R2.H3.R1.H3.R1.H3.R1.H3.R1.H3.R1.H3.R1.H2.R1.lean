import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
Three more bounded blocks of length `2 * 3 ^ 15` above the verified range, and the rest.

The parent range ends at `82 * 2 * 3 ^ 15 = 2353220748`. Each block below is
`(m * 2 * 3 ^ 15, (m + 1) * 2 * 3 ^ 15]` for `m = 82, 83, 84`. In each block every residue class
modulo `2 * 3 ^ 15` meets the block once, and the low `54` ternary digits of `2 ^ n` (a
computation modulo `3 ^ 54`) already contain a digit `2` for all exponents in the fourteen
classes. The last hypothesis keeps every filter of the target above `2439314190`, and also
asks for the low `54` digits (not only `48`) to be free of the digit `2`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo)

/-- The fourteen open classes modulo `162`. -/
private def classes : Finset ℕ :=
  {2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150}

/-- The shifted `3`-adic valuation around the exponent `s`. -/
private def val (s n : ℕ) : ℕ := padicValNat 3 ((n - s) / 2)

/-- The `3`-free part around the exponent `s`. -/
private def free (s n : ℕ) : ℕ := (n - s) / 2 / 3 ^ val s n

/-- Block `82`: `2353220748 < n ≤ 2381918562`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2353220748 < n → n ≤ 2381918562 → n % 162 ∈ classes →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Block `83`: `2381918562 < n ≤ 2410616376`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2381918562 < n → n ≤ 2410616376 → n % 162 ∈ classes →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Block `84`: `2410616376 < n ≤ 2439314190`. -/
def H3 : Prop :=
  ∀ n : ℕ, 2410616376 < n → n ≤ 2439314190 → n % 162 ∈ classes →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- The rest above `2439314190`, with both shifted valuations below `16`. -/
def H4 : Prop :=
  ∀ n : ℕ, 2439314190 < n → n % 162 ∈ classes →
    177000 < free 2 n → 177000 < free 8 n →
    (∀ i < 54, 2 ^ n / 3 ^ i % 3 ≠ 2) →
    2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 6) = 729 →
    (∀ i < 24, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 23)) / 3 ^ i % 3 ≠ 2) →
    val 2 n < 16 → val 8 n < 16 →
    2 ∈ Nat.digits 3 (2 ^ n)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n hr hv2 hv8
  obtain ⟨hn, hc, hf2, hf8, _, hpref, htop⟩ := hr
  have hc' : n % 162 ∈ classes := hc
  by_cases b1 : n ≤ 2381918562
  · exact h1 n (by omega) b1 hc'
  by_cases b2 : n ≤ 2410616376
  · exact h2 n (by omega) b2 hc'
  by_cases b3 : n ≤ 2439314190
  · exact h3 n (by omega) b3 hc'
  by_contra hno
  have hlow : ∀ i < 54, 2 ^ n / 3 ^ i % 3 ≠ 2 := fun i _ hi => hno (digitTwo hi)
  exact hno (h4 n (by omega) hc' hf2 hf8 hlow hpref htop hv2 hv8)

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1

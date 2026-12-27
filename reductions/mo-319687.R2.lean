import OMAStatements.S_mo_319687

/-!
# Reduction mo-319687.R2

Sieve each partition value x > 1 at its own cube root, discarding x if it
has a divisor d > 1 with d³ ≤ x. This retains every prime. A composite
survivor must be a product of two primes, counted with multiplicity:
among three or more prime factors the smallest would have cube at most x.
Thus the second estimate concerns contamination by balanced semiprimes.
For example among indices 1 through 200 the sieve leaves 20 indices,
of which 13 give primes. No asymptotic bound is inferred from this sample.

The first question is the order of the sifted count, without any primality
test. The second is whether the proportion of composite survivors stays
uniformly below one. Neither estimate is proved here.

Credit: @TheBeems
-/

namespace OMA.R_mo_319687_R2

open OMA.S_mo_319687 Filter Classical

def H1 : Prop :=
  let R := fun x : ℕ => 1 < x ∧ ∀ d : ℕ, d ∣ x → 1 < d → x < d ^ 3
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ N : ℕ in atTop,
    let u : ℝ := ((Finset.Icc 1 N).filter (fun n => R (partitionCount n))).card
    a * Real.sqrt N ≤ u ∧ u ≤ b * Real.sqrt N

def H2 : Prop :=
  let R := fun x : ℕ => 1 < x ∧ ∀ d : ℕ, d ∣ x → 1 < d → x < d ^ 3
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
    let u : ℝ := ((Finset.Icc 1 N).filter (fun n => R (partitionCount n))).card
    let v : ℝ := ((Finset.Icc 1 N).filter (fun n =>
      R (partitionCount n) ∧ ¬ (partitionCount n).Prime)).card
    v ≤ (1 - δ) * u

theorem main : H1 → H2 → type_of% @OMA.S_mo_319687.main := by
  classical
  intro h₁ h₂
  let R := fun x : ℕ => 1 < x ∧ ∀ d : ℕ, d ∣ x → 1 < d → x < d ^ 3
  have hPrime : ∀ {p : ℕ}, p.Prime → R p := by
    intro p hp
    have hOne := hp.one_lt
    have hPos : 0 < p := by omega
    refine ⟨hOne, ?_⟩
    intro d hd hD
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · omega
    · subst d
      calc
        p = p * 1 := by simp
        _ < p * p := Nat.mul_lt_mul_of_pos_left hOne hPos
        _ = (p * p) * 1 := by simp
        _ ≤ (p * p) * p := Nat.mul_le_mul_left _ (by omega)
        _ = p ^ 3 := by ring
  obtain ⟨a, b, ha, hb, hU⟩ := h₁
  obtain ⟨δ, hδ, hV⟩ := h₂
  refine ⟨δ * a, b, mul_pos hδ ha, hb, ?_⟩
  filter_upwards [hU, hV] with N hu hv
  let s := Finset.Icc 1 N
  let P : ℕ → Prop := fun n => (partitionCount n).Prime
  let A := s.filter P
  let B := s.filter (fun n => R (partitionCount n) ∧ ¬ P n)
  let U := s.filter (fun n => R (partitionCount n))
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro n ha' hb'
    simp only [A, Finset.mem_filter] at ha'
    simp only [B, Finset.mem_filter] at hb'
    exact hb'.2.2 ha'.2
  have hUnion : A ∪ B = U := by
    ext n
    by_cases hp : P n
    · have hr : R (partitionCount n) := hPrime hp
      simp [A, B, U, hp, hr]
    · simp [A, B, U, hp]
  have hA : A.card = primePartitionCount N := by
    unfold primePartitionCount
    apply congrArg Finset.card
    ext n
    simp [A, s, P]
  have hc : U.card = primePartitionCount N + B.card := by
    rw [← hUnion, Finset.card_union_of_disjoint hd, hA]
  have hcr : (U.card : ℝ) = (primePartitionCount N : ℝ) + (B.card : ℝ) := by
    exact_mod_cast hc
  change a * Real.sqrt N ≤ (U.card : ℝ) ∧ (U.card : ℝ) ≤ b * Real.sqrt N at hu
  change (B.card : ℝ) ≤ (1 - δ) * (U.card : ℝ) at hv
  constructor
  · have hl := mul_le_mul_of_nonneg_left hu.1 hδ.le
    linarith only [hl, hv, hcr]
  · have hz : (0 : ℝ) ≤ (B.card : ℝ) := by positivity
    linarith only [hu.2, hcr, hz]

end OMA.R_mo_319687_R2

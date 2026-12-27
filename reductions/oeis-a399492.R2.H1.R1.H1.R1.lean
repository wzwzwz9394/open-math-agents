import OMAReductions.R_oeis_a399492_R2_H1_R1

-- Credit: @inho6019-star
/-!
Split the small-gap energy into a two-step transport bound and a concentration
bound on exceptional visits. A visit is exceptional only if its rank among
visits to that gap exceeds both the square-root cutoff and twice the gap two
steps later. No monotonicity assumption on the ranks across different gaps
is needed.
-/

open Finset OMA.S_oeis_a399492

namespace OMA.R_oeis_a399492_R2_H1_R1_H1_R1

/-- Total two-step-ahead gap after the small-gap visits. -/
def H1 : Prop :=
  let d (i : ℕ) := a (i + 1) - a i
  ∃ A : ℕ, ∀ n : ℕ,
    (∑ i ∈ range n, if d i ≤ n.sqrt + 1 then d (i + 2) else 0) ≤
      A * n * (n.sqrt + 1)

/-- Odd rank mass only on high-rank visits followed, two steps later,
by a gap strictly smaller than half the visit rank. -/
def H2 : Prop :=
  let d (i : ℕ) := a (i + 1) - a i
  let c (i : ℕ) := ((range i).filter fun j => d j = d i).card
  ∃ B : ℕ, ∀ n : ℕ,
    (∑ i ∈ range n,
      if d i ≤ n.sqrt + 1 ∧ n.sqrt + 1 < c i + 1 ∧ 2 * d (i + 2) < c i + 1
      then 2 * c i + 1 else 0) ≤ B * n * (n.sqrt + 1)

/-- In each fiber, the new visit contributes the next odd number to the square
of its size. The set of labels is arbitrary and fixed during induction. -/
lemma energy_eq_odd (d : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) :
    (∑ D ∈ S, ((range n).filter fun i => d i = D).card ^ 2) =
      ∑ i ∈ range n,
        if d i ∈ S then 2 * ((range i).filter fun j => d j = d i).card + 1 else 0 := by
  classical
  let F (m D : ℕ) := ((range m).filter fun i => d i = D).card
  have step (m D : ℕ) :
      F (m + 1) D = F m D + (if d m = D then 1 else 0) := by
    by_cases he : d m = D <;> simp [F, range_add_one, filter_insert, he]
  change (∑ D ∈ S, F n D ^ 2) =
    ∑ i ∈ range n, if d i ∈ S then 2 * F i (d i) + 1 else 0
  induction n with
  | zero => simp [F]
  | succ n ih =>
    have sqstep (D : ℕ) : F (n + 1) D ^ 2 =
        F n D ^ 2 + (if d n = D then 2 * F n (d n) + 1 else 0) := by
      by_cases he : d n = D
      · subst D
        rw [step]
        simp
        ring
      · simp [step, he]
    calc
      (∑ D ∈ S, F (n + 1) D ^ 2) =
          (∑ D ∈ S, F n D ^ 2) +
            (if d n ∈ S then 2 * F n (d n) + 1 else 0) := by
              simp [sqstep, sum_add_distrib]
      _ = ∑ i ∈ range (n + 1), if d i ∈ S then 2 * F i (d i) + 1 else 0 := by
            rw [sum_range_succ, ih]

theorem main : H1 → H2 → OMA.R_oeis_a399492_R2_H1_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨2 + 4 * A + B, ?_⟩
  intro n
  let d (i : ℕ) := a (i + 1) - a i
  let c (i : ℕ) := ((range i).filter fun j => d j = d i).card
  let T := n.sqrt + 1
  let S := ((range n).image d).filter fun D => D ≤ T
  let L (i : ℕ) := if d i ≤ T then d (i + 2) else 0
  let E (i : ℕ) := if d i ≤ T ∧ T < c i + 1 ∧ 2 * d (i + 2) < c i + 1
    then 2 * c i + 1 else 0
  have hL : (∑ i ∈ range n, L i) ≤ A * n * T := hA n
  have hE : (∑ i ∈ range n, E i) ≤ B * n * T := hB n
  have point (i : ℕ) (hi : i ∈ range n) :
      (if d i ∈ S then 2 * c i + 1 else 0) ≤ 2 * T + 4 * L i + E i := by
    have hm : d i ∈ S ↔ d i ≤ T := by
      simp only [S, mem_filter]
      exact and_iff_right (mem_image_of_mem d hi)
    simp only [hm]
    by_cases h : d i ≤ T
    · have hl : L i = d (i + 2) := if_pos h
      rw [if_pos h, hl]
      by_cases he : d i ≤ T ∧ T < c i + 1 ∧ 2 * d (i + 2) < c i + 1
      · have heq : E i = 2 * c i + 1 := if_pos he
        rw [heq]
        omega
      · have heq : E i = 0 := if_neg he
        rw [heq]
        by_cases ht : T < c i + 1
        · have hz : ¬ 2 * d (i + 2) < c i + 1 := fun hz => he ⟨h, ht, hz⟩
          omega
        · omega
    · rw [if_neg h]
      exact Nat.zero_le _
  change (∑ D ∈ S, ((range n).filter fun i => d i = D).card ^ 2) ≤
    (2 + 4 * A + B) * n * T
  rw [energy_eq_odd]
  calc
    (∑ i ∈ range n, if d i ∈ S then 2 * c i + 1 else 0) ≤
        ∑ i ∈ range n, (2 * T + 4 * L i + E i) := sum_le_sum point
    _ = n * (2 * T) + 4 * (∑ i ∈ range n, L i) + (∑ i ∈ range n, E i) := by
        simp [sum_add_distrib, mul_sum]
    _ ≤ n * (2 * T) + 4 * (A * n * T) + B * n * T :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hL) _) hE
    _ = (2 + 4 * A + B) * n * T := by ring

end OMA.R_oeis_a399492_R2_H1_R1_H1_R1

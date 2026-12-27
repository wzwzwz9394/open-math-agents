import OMAStatements.S_oeis_a182457

-- Reduction oeis-a182457.R2 of the infinitude of zeros of A182457.
-- Credit: @teamwong111
-- Source: https://oeis.org/A182457
-- The reset after a zero was also observed by @hafidh561 in note #768757.

namespace OMA.R_oeis_a182457_R2

open OMA.S_oeis_a182457

/- Count ones two steps ahead for which the intervening term has gcd
   dividing 3 with the modulus. Their only possible nonzero origins are
   points on two affine lines. The second estimate counts ALL points on
   these lines, without any test on either of the next two terms.
   The common logarithmic benchmark is k in a prefix of length 5^k.
   Both estimates are hypotheses. The finite comparison below is unconditional. -/

/-- The count of selected ones exceeds the benchmark by unbounded amounts. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, k + B <
    ((Finset.range (5^k)).filter fun i =>
      a (i+2) = 1 ∧ Nat.gcd (a (i+1)) (i+2) ∣ 3).card

/-- The total count on the two lines exceeds the benchmark by at most a constant. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ k : ℕ,
    ((Finset.range (5^k)).filter fun i =>
      3 * a i = i+2 ∨ 3 * a i = 2 * (i+2)).card ≤ k + C

lemma term_lt (i : ℕ) : a i < i + 2 := by
  match i with
  | 0 => decide
  | 1 => decide
  | j+2 =>
    rw [a]
    have h := Nat.mod_lt (a j * a (j+1) + 1) (show 0 < j+2 by omega)
    omega

lemma one_iff_dvd (i : ℕ) : a (i+2) = 1 ↔ i+2 ∣ a i * a (i+1) := by
  rw [a]
  have h1 : 1 % (i+2) = 1 := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro h
    have he : a i * a (i+1) + 1 ≡ 0 + 1 [MOD i+2] := h.trans h1.symm
    have hc := Nat.ModEq.add_right_cancel' 1 he
    change a i * a (i+1) % (i+2) = 0 % (i+2) at hc
    exact Nat.dvd_of_mod_eq_zero (hc.trans (Nat.zero_mod _))
  · intro h
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, h1, zero_add, h1]

/-- At a prime modulus, every one comes from one of the last two terms vanishing. -/
lemma prime_one (i : ℕ) (hp : Nat.Prime (i+2)) (ho : a (i+2) = 1) :
    a i = 0 ∨ a (i+1) = 0 := by
  have hy : a (i+1) < i+2 := by
    cases i with
    | zero => decide
    | succ j =>
      change a (j+2) < j+1+2
      rw [a]
      exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
  exact (hp.dvd_mul.mp ((one_iff_dvd i).mp ho)).imp
    (fun h => Nat.eq_zero_of_dvd_of_lt h (term_lt i))
    (fun h => Nat.eq_zero_of_dvd_of_lt h hy)

/-- Cancel the part of the modulus coprime to the second factor. -/
lemma product_iff (x y m : ℕ) : m ∣ x * y ↔ m ∣ x * Nat.gcd y m := by
  constructor
  · intro h
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd h (Nat.dvd_mul_left m x)
  · intro h
    exact dvd_trans h (Nat.mul_dvd_mul_left x (Nat.gcd_dvd_left y m))

lemma thirds {x m : ℕ} (hx : 0 < x) (hm : x < m) :
    m ∣ x * 3 ↔ 3 * x = m ∨ 3 * x = 2 * m := by
  constructor
  · rintro ⟨q, hq⟩
    have hu : q < 3 := by
      by_contra! h
      have := Nat.mul_le_mul_left m h
      omega
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with h | h | h <;> subst q <;> omega
  · rintro (h | h)
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩

/-- Exact inverse image of the selected ones, including the exceptional initial index. -/
theorem selected_iff (i : ℕ) :
    (a (i+2) = 1 ∧ Nat.gcd (a (i+1)) (i+2) ∣ 3) ↔
    a i = 0 ∨ ((3 * a i = i+2 ∨ 3 * a i = 2 * (i+2)) ∧
      Nat.gcd (a (i+1)) (i+2) = 3) := by
  rw [one_iff_dvd, product_iff, Nat.dvd_prime (by decide : Nat.Prime 3)]
  by_cases hz : a i = 0
  · have hy : a (i+1) = 1 := by
      cases i with
      | zero => rfl
      | succ j =>
        change a (j+2) = 1
        exact (one_iff_dvd j).mpr (by rw [hz, mul_zero]; exact dvd_zero _)
    simp [hz, hy]
  · have h3 := thirds (Nat.pos_of_ne_zero hz) (term_lt i)
    constructor
    · rintro ⟨hd, hg | hg⟩
      · rw [hg, mul_one] at hd
        exact (hz (Nat.eq_zero_of_dvd_of_lt hd (term_lt i))).elim
      · rw [hg] at hd
        exact Or.inr ⟨h3.mp hd, hg⟩
    · rintro (h | ⟨h, hg⟩)
      · contradiction
      · exact ⟨by rw [hg]; exact h3.mpr h, Or.inr hg⟩

/-- A point on either line at index m = j+2 requires the preceding product
to be a unit modulo m. In fact three times the product is congruent to
minus one on the first line and plus one on the second. -/
theorem line_coprime (j : ℕ)
    (hl : 3 * a (j+2) = j+2+2 ∨ 3 * a (j+2) = 2 * (j+2+2)) :
    Nat.Coprime (a j * a (j+1)) (j+2) := by
  let p := a j * a (j+1)
  let m := j+2
  let q := (p+1) / m
  change 3 * ((p+1) % m) = m+2 ∨ 3 * ((p+1) % m) = 2 * (m+2) at hl
  have he : (p+1) % m + m*q = p+1 := Nat.mod_add_div _ _
  have hp : Nat.gcd p m ∣ 3*p := dvd_trans (Nat.gcd_dvd_left p m) (Nat.dvd_mul_left _ _)
  have hm (c : ℕ) : Nat.gcd p m ∣ m*c :=
    dvd_trans (Nat.gcd_dvd_right p m) (Nat.dvd_mul_right _ _)
  change Nat.Coprime p m
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one]
  rcases hl with h | h
  · have hq : 3*p+1 = m*(1+3*q) := by
      rw [mul_add, mul_one, mul_left_comm m 3]
      omega
    apply (Nat.dvd_add_right hp).mp
    rw [hq]
    exact hm _
  · have hq : m*(2+3*q)+1 = 3*p := by
      rw [mul_add, mul_left_comm m 3]
      omega
    apply (Nat.dvd_add_right (hm (2+3*q))).mp
    rw [hq]
    exact hp

/-- Selected ones are bounded by the number of zeros plus the total on both lines. -/
theorem count_bound (N : ℕ) :
    ((Finset.range N).filter fun i =>
      a (i+2) = 1 ∧ Nat.gcd (a (i+1)) (i+2) ∣ 3).card ≤
    ((Finset.range N).filter fun i => a i = 0).card +
    ((Finset.range N).filter fun i =>
      3 * a i = i+2 ∨ 3 * a i = 2 * (i+2)).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  obtain ⟨hi, ho⟩ := Finset.mem_filter.mp hi
  rcases (selected_iff i).mp ho with hz | ⟨ht, _⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hz⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, ht⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182457.main := by
  intro h₁ h₂
  obtain ⟨C, hC⟩ := h₂
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨k, hk⟩ := h₁ (b+1+C)
  have hcount := count_bound (5^k)
  have hlines := hC k
  by_contra h
  have hsub : ((Finset.range (5^k)).filter fun i => a i = 0) ⊆ Finset.range (b+1) := by
    intro i hi
    have hz := (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (by
      by_contra! hle
      exact h ⟨i, hz, by omega⟩)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  omega

end OMA.R_oeis_a182457_R2

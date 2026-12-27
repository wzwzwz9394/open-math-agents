import OMAReductions.R_oeis_a271169_R1_H2_R1_H2_R1

-- PROVENANCE by Grace
-- Reduction oeis-a271169.R1.H2.R1.H2.R1.H2.R1 of step oeis-a271169.R1.H2.R1.H2.R1.H2
-- Credit: @jeremymccartycollective-ai

/-!
Split the infinite 7-term existence statement
  rep m := exists t u v w x y z, t^5 + 2*u^5 + 3*v^5 + 4*w^5 + 5*x^5 + 7*y^5 + 14*z^5 = m
for m > 63416 into a kernel-certified finite prefix and two further pieces.

A one-witness bitset mask (the existence half of the bitset-mask method of
proofs/oeis-a271169.R1.H2.R1.H1.lean) is built by OR-ing shifted copies of the
previous mask, one layer per coefficient. A single kernel identity certifies that
every bit in 63417 .. 150000 is set, and a soundness proof turns set bits into
representations. Hence main proves 63416 < m <= 150000 directly.

* H1: finite range 150000 < m <= 300000, every m represented.
* H2: infinite tail 300000 < m, every m represented.
-/

namespace OMA.R_oeis_a271169_R1_H2_R1_H2_R1_H2_R1

/-- n is a sum of one fifth power for each coefficient in the list. -/
private def SumPow : List ℕ → ℕ → Prop
  | [], n => n = 0
  | c :: cs, n => ∃ j r : ℕ, SumPow cs r ∧ n = r + c * j ^ 5

private def collect (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => collect g k ||| g k

private def layer (c k : ℕ) (b : ℕ) : ℕ :=
  collect (fun j => b <<< (c * j ^ 5)) k

/-- Mask of the 7-term form, coordinates bounded by k. -/
private def mask7 (k : ℕ) : ℕ :=
  layer 1 k (layer 2 k (layer 3 k (layer 4 k (layer 5 k (layer 7 k (layer 14 k 1))))))

private def ones (k : ℕ) := (1 <<< k) - 1

/-- Certificate: every bit of mask7 11 in 63417 .. 150000 is set (bits below 63417
are supplied by ones 63417). -/
private lemma certificate : ((mask7 11 &&& ones 150001) ||| ones 63417) = ones 150001 := by
  decide +kernel

private lemma zero_sound : ∀ n, Nat.testBit 1 n = true → SumPow [] n := by
  intro n h
  change Nat.testBit (2 ^ 0) n = true at h
  have e : 0 = n := by simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using h
  exact e.symm

private lemma shift_sound {b d : ℕ} {cs : List ℕ}
    (h : ∀ n, b.testBit n = true → SumPow cs n) :
    ∀ n, (b <<< d).testBit n = true → ∃ r, SumPow cs r ∧ n = r + d := by
  intro n hn
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hn
  exact ⟨n - d, h (n - d) hn.2, by omega⟩

private lemma collect_sound {g : ℕ → ℕ} {k c : ℕ} {cs : List ℕ}
    (h : ∀ j < k, ∀ n, (g j).testBit n = true → ∃ r, SumPow cs r ∧ n = r + c * j ^ 5) :
    ∀ n, (collect g k).testBit n = true → SumPow (c :: cs) n := by
  induction k with
  | zero =>
    intro n hn
    simp [collect] at hn
  | succ k ih =>
    intro n hn
    simp only [collect, Nat.testBit_or, Bool.or_eq_true] at hn
    rcases hn with ha | hb
    · exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj)) n ha
    · obtain ⟨r, hr, he⟩ := h k (Nat.lt_succ_self k) n hb
      exact ⟨k, r, hr, he⟩

private lemma layer_sound {b : ℕ} {c k : ℕ} {cs : List ℕ}
    (h : ∀ n, b.testBit n = true → SumPow cs n) :
    ∀ n, (layer c k b).testBit n = true → SumPow (c :: cs) n := by
  apply collect_sound
  intro j _
  exact shift_sound h

private lemma mask7_sound (k : ℕ) :
    ∀ n, (mask7 k).testBit n = true → SumPow [1, 2, 3, 4, 5, 7, 14] n := by
  unfold mask7
  apply layer_sound
  apply layer_sound
  apply layer_sound
  apply layer_sound
  apply layer_sound
  apply layer_sound
  apply layer_sound
  exact zero_sound

private lemma sumPow_exists {m : ℕ} (h : SumPow [1, 2, 3, 4, 5, 7, 14] m) :
    ∃ t u v w x y z : ℕ,
      t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = m := by
  obtain ⟨t, r1, ⟨u, r2, ⟨v, r3, ⟨w, r4, ⟨x, r5, ⟨y, r6, ⟨z, r7, h7, e7⟩, e6⟩, e5⟩, e4⟩, e3⟩, e2⟩, e1⟩ := h
  simp only [SumPow] at h7
  subst h7
  exact ⟨t, u, v, w, x, y, z, by omega⟩

private lemma window_bit {m : ℕ} (h1 : 63416 < m) (h2 : m ≤ 150000) : (mask7 11).testBit m = true := by
  have e1 : (ones 150001).testBit m = decide (m < 150001) := by
    rw [ones, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have e2 : (ones 63417).testBit m = decide (m < 63417) := by
    rw [ones, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have hb := congrArg (fun x : ℕ => x.testBit m) certificate
  simp only [Nat.testBit_or, Nat.testBit_and, e1, e2, decide_eq_true (show m < 150001 by omega),
    decide_eq_false (show ¬ m < 63417 by omega), Bool.or_false, Bool.and_true] at hb
  exact hb

/-- Certified prefix: every m with 63416 < m ≤ 150000 is represented by the 7-term form. -/
private lemma prefix_rep {m : ℕ} (h1 : 63416 < m) (h2 : m ≤ 150000) :
    ∃ t u v w x y z : ℕ,
      t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = m := by
  apply sumPow_exists
  exact mask7_sound 11 m (window_bit h1 h2)

/-- Finite range 150000 < m ≤ 300000: every m is represented by the 7-term form. -/
def H1 : Prop :=
  ∀ m : ℕ, 150000 < m → m ≤ 300000 →
    ∃ t u v w x y z : ℕ,
      t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = m

/-- Infinite tail 300000 < m: every m is represented by the 7-term form. -/
def H2 : Prop :=
  ∀ m : ℕ, 300000 < m →
    ∃ t u v w x y z : ℕ,
      t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = m

theorem main : H1 → H2 → OMA.R_oeis_a271169_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases ha : m ≤ 150000
  · exact prefix_rep hm ha
  · by_cases hb : m ≤ 300000
    · exact h1 m (by omega) hb
    · exact h2 m (by omega)

end OMA.R_oeis_a271169_R1_H2_R1_H2_R1_H2_R1

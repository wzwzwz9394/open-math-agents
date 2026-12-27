import OMAStatements.S_oeis_a189025
import Mathlib.Data.Nat.Find

-- Reduction oeis-a189025.R3 of A189025: Number of primes in the range (n - 2*sqrt(n), n].
-- Credit: @teamwong111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a189025_R3

/-!
The three conditions are jointly equivalent to A189025. The first supplies the
primes on either side of each square. The others concern only gaps where one
of the two short intervals next to the square is empty. In particular, both
would hold vacuously under Oppermann's conjecture.

For consecutive primes p < k² < q, put n = q - 1. The inequality
(n - p)² < 4n allows n - p = 2k + 1 precisely when n > k² + k.
This explains the different constants on the two sides of the square.
-/

/-- Legendre's conjecture. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

/-- The last prime before the square is farther than k from it. -/
def H2 : Prop := ∀ k p q : ℕ, 2 ≤ k → p.Prime → q.Prime →
    (k - 1) ^ 2 < p → p + k < k ^ 2 → k ^ 2 < q → q < (k + 1) ^ 2 →
    (∀ r : ℕ, r.Prime → p < r → q ≤ r) → q ≤ p + 2 * k + 1

/-- A prime is close on the left but the first on the right is farther than k + 2. -/
def H3 : Prop := ∀ k p q : ℕ, 2 ≤ k → p.Prime → q.Prime →
    (k - 1) ^ 2 < p → p < k ^ 2 → k ^ 2 ≤ p + k →
    k ^ 2 + k + 2 < q → q < (k + 1) ^ 2 →
    (∀ r : ℕ, r.Prime → p < r → q ≤ r) → q ≤ p + 2 * k + 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a189025.R1.lean#L20-L29 (via LTS Wiki)
theorem real_iff (n p : ℕ) (h : p ≤ n) :
    (n : ℝ) - 2 * Real.sqrt (n : ℝ) < (p : ℝ) ↔ (n - p) ^ 2 < 4 * n := by
  have hc : ((n - p : ℕ) : ℝ) = n - p := by rw [Nat.cast_sub h]
  have h1 : (n : ℝ) - 2 * Real.sqrt (n : ℝ) < (p : ℝ) ↔ ((n - p : ℕ) : ℝ) / 2 < Real.sqrt n := by
    rw [hc]; constructor <;> intro <;> linarith
  rw [h1, Real.lt_sqrt (by positivity)]
  have h2 : ((n - p) ^ 2 < 4 * n) ↔ (((n - p) ^ 2 : ℕ) : ℝ) < ((4 * n : ℕ) : ℝ) := by
    exact_mod_cast Iff.rfl
  rw [h2, Nat.cast_pow, Nat.cast_mul]
  constructor <;> intro <;> push_cast at * <;> nlinarith

/-- Take the two primes immediately adjacent to a square. -/
lemma neighbors (h : H1) (k : ℕ) (hk : 2 ≤ k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (k - 1) ^ 2 < p ∧ p < k ^ 2 ∧
      k ^ 2 < q ∧ q < (k + 1) ^ 2 ∧ (∀ r : ℕ, r.Prime → p < r → q ≤ r) := by
  obtain ⟨a, ha, hal, hau⟩ := h (k - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hau
  let p := Nat.findGreatest Nat.Prime (k ^ 2)
  have hp : p.Prime := Nat.findGreatest_spec hau.le ha
  have hap : a ≤ p := Nat.le_findGreatest hau.le ha
  have hpk : p < k ^ 2 := by
    refine lt_of_le_of_ne (Nat.findGreatest_le (k ^ 2)) ?_
    intro he
    exact Nat.Prime.not_prime_pow (le_refl 2) (he ▸ hp : (k ^ 2).Prime)
  have hex := h k (by omega)
  obtain ⟨hq, hqk, hqu⟩ := Nat.find_spec hex
  refine ⟨p, Nat.find hex, hp, hq, hal.trans_le hap, hpk, hqk, hqu, ?_⟩
  intro r hr hpr
  by_cases hrk : r ≤ k ^ 2
  · exact (Nat.findGreatest_is_greatest hpr hrk hr).elim
  by_cases hru : r < (k + 1) ^ 2
  · exact Nat.find_min' hex ⟨hr, by omega, hru⟩
  · omega

/-- Away from the exceptional gaps, the bounds follow from the endpoints alone. -/
lemma cover (h₁ : H1) (h₂ : H2) (h₃ : H3) (n : ℕ) (hn : 4 ≤ n) :
    ∃ r : ℕ, r.Prime ∧ r ≤ n ∧ (n - r) ^ 2 < 4 * n := by
  obtain ⟨k, hk, hlo, hhi⟩ : ∃ k : ℕ, 2 ≤ k ∧ k ^ 2 ≤ n ∧ n < (k + 1) ^ 2 :=
    ⟨n.sqrt, Nat.le_sqrt.mpr hn, Nat.sqrt_le' n, Nat.lt_succ_sqrt' n⟩
  obtain ⟨p, q, hp, hq, ha, hb, hc, hd, hnext⟩ := neighbors h₁ k hk
  have htop : n ≤ k ^ 2 + 2 * k := by nlinarith
  by_cases hqn : q ≤ n
  · refine ⟨q, hq, hqn, ?_⟩
    have hs := Nat.pow_lt_pow_left (show n - q < 2 * k by omega) (by decide : 2 ≠ 0)
    nlinarith only [hs, hlo]
  refine ⟨p, hp, by omega, ?_⟩
  by_cases he : n = k ^ 2
  · have hnear : k ^ 2 < p + 2 * k := by
      conv_lhs => rw [show k = k - 1 + 1 by omega]
      nlinarith
    have hs := Nat.pow_lt_pow_left (show n - p < 2 * k by omega) (by decide : 2 ≠ 0)
    nlinarith only [hs, hlo]
  by_cases hs : n - p ≤ 2 * k
  · nlinarith only [Nat.pow_le_pow_left hs 2, show k ^ 2 < n by omega]
  have hleft : k ^ 2 ≤ p + k := by
    by_contra! hfar
    have := h₂ k p q hk hp hq ha hfar hc hd hnext
    omega
  have hgap : q ≤ p + 2 * k + 2 := by
    by_cases hfar : k ^ 2 + k + 2 < q
    · exact h₃ k p q hk hp hq ha hb hleft hfar hd hnext
    · omega
  have heq : n - p = 2 * k + 1 := by omega
  rw [heq]
  nlinarith only [show k ^ 2 + k + 1 ≤ n by omega]

/-- Extract the integer bound without using any of the three hypotheses. -/
lemma witness (h : type_of% @OMA.S_oeis_a189025.main) (n : ℕ) (hn : 2 ≤ n) :
    ∃ r : ℕ, r.Prime ∧ r ≤ n ∧ (n - r) ^ 2 < 4 * n := by
  have hex : ∃ r : ℕ, r.Prime ∧ (n : ℝ) - 2 * Real.sqrt n < r ∧ r ≤ n := by
    by_contra hno
    have := (h n (by omega)).mp hno
    omega
  obtain ⟨r, hr, hs, hu⟩ := hex
  exact ⟨r, hr, hu, (real_iff n r hu).mp hs⟩

/-- At the last index before q, the witness is no larger than p. -/
lemma necessary_gap (h : type_of% @OMA.S_oeis_a189025.main)
    (k p q : ℕ) (hk : 2 ≤ k) (hc : k ^ 2 < q) (hd : q < (k + 1) ^ 2)
    (hnext : ∀ r : ℕ, r.Prime → p < r → q ≤ r) :
    q ≤ p + 2 * k + 2 ∧ (p + k < k ^ 2 → q ≤ p + 2 * k + 1) := by
  have hq : 2 ≤ q - 1 := by
    have : 4 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    omega
  obtain ⟨r, hr, hu, hs⟩ := witness h (q - 1) hq
  have hrp : r ≤ p := by
    by_contra! hpr
    have := hnext r hr hpr
    omega
  have hsmall : q - 1 - r < 2 * (k + 1) := by
    by_contra! hbig
    nlinarith only [hs, Nat.pow_le_pow_left hbig 2, hd, show q - 1 < q by omega]
  refine ⟨by omega, ?_⟩
  intro hfar
  by_contra! hlong
  have he : q - 1 - r = 2 * k + 1 := by omega
  rw [he] at hs
  nlinarith only [hs, show q - 1 ≤ k ^ 2 + k by omega]

/-- Conversely the original assertion gives every one of the three conditions. -/
theorem necessary (h : type_of% @OMA.S_oeis_a189025.main) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨p, hp, hu, hs⟩ := witness h ((m + 1) ^ 2) (by nlinarith)
    have hsmall : (m + 1) ^ 2 - p < 2 * (m + 1) := by
      by_contra! hbig
      nlinarith only [hs, Nat.pow_le_pow_left hbig 2]
    have hlo : m ^ 2 ≤ p := by
      have he : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      omega
    have hne : ∀ a : ℕ, p ≠ a ^ 2 := by
      intro a ha
      exact Nat.Prime.not_prime_pow (le_refl 2) (ha ▸ hp : (a ^ 2).Prime)
    exact ⟨p, hp, lt_of_le_of_ne hlo (hne m).symm, lt_of_le_of_ne hu (hne (m + 1))⟩
  · intro k p q hk _ _ _ hfar hc hd hnext
    exact (necessary_gap h k p q hk hc hd hnext).2 hfar
  · intro k p q hk _ _ _ _ _ hc hd hnext
    exact (necessary_gap h k p q hk (by omega) hd hnext).1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a189025.main := by
  intro h₁ h₂ h₃ n hn
  constructor
  · intro hno
    by_contra hne
    apply hno
    by_cases hsmall : n < 4
    · have hp : n.Prime := by
        rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
        · exact Nat.prime_two
        · exact Nat.prime_three
      exact ⟨n, hp, (real_iff n n le_rfl).mpr (by simp; omega), le_rfl⟩
    obtain ⟨p, hp, hle, hgap⟩ := cover h₁ h₂ h₃ n (by omega)
    exact ⟨p, hp, (real_iff n p hle).mpr hgap, hle⟩
  · rintro rfl ⟨p, hp, -, hle⟩
    exact (not_le_of_gt hp.one_lt) hle

/-- The split does not strengthen the original conjecture. -/
theorem exact_equivalence : (type_of% @OMA.S_oeis_a189025.main) ↔ H1 ∧ H2 ∧ H3 :=
  ⟨necessary, fun ⟨h₁, h₂, h₃⟩ => main h₁ h₂ h₃⟩

/-- Oppermann's two prime intervals suffice. The first supplies Legendre,
and a prime strictly between p and q rules out each exceptional gap. -/
theorem of_oppermann (h : ∀ k : ℕ, 2 ≤ k →
    (∃ r : ℕ, r.Prime ∧ k * (k - 1) < r ∧ r < k ^ 2) ∧
    (∃ r : ℕ, r.Prime ∧ k ^ 2 < r ∧ r < k * (k + 1))) :
    type_of% @OMA.S_oeis_a189025.main := by
  apply main
  · intro m hm
    obtain ⟨r, hr, hl, hu⟩ := (h (m + 1) (by omega)).1
    rw [Nat.add_sub_cancel] at hl
    exact ⟨r, hr, by nlinarith, hu⟩
  · intro k p q hk _ _ _ hfar hc _ hnext
    obtain ⟨r, hr, hl, hu⟩ := (h k hk).1
    have he : k * (k - 1) + k = k ^ 2 := by
      rw [← Nat.mul_succ, show (k - 1).succ = k by omega, sq]
    have := hnext r hr (by omega)
    omega
  · intro k p q hk _ _ _ hb _ hfar _ hnext
    obtain ⟨r, hr, hl, hu⟩ := (h k hk).2
    have := hnext r hr (hb.trans hl)
    nlinarith

end OMA.R_oeis_a189025_R3

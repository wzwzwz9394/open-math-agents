import OMAReductions.R_oeis_a271169_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The mask construction follows the parent reduction by
@jeremymccartycollective-ai. On this interval, no residue exceptions
are needed. The two adjacent bits alone give complete coverage.
-/

private def sums : List ℕ → ℕ → Prop
  | [], m => m = 0
  | c :: cs, m => ∃ j r, sums cs r ∧ m = r + c * j^5

private def shifts (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => shifts b c k ||| (b <<< (c*k^5))

private def mask : List ℕ → ℕ
  | [] => 1
  | c :: cs => shifts (mask cs) c 13

private lemma witness (cs : List ℕ) (n : ℕ) (h : (mask cs).testBit n) : sums cs n := by
  induction cs generalizing n with
  | nil =>
    change Nat.testBit (2^0) n = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact h.symm
  | cons c cs ih =>
    rw [mask] at h
    generalize 13 = k at h
    induction k with
    | zero => simp [shifts] at h
    | succ k hk =>
      rw [shifts, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with ht | ht
      · exact hk ht
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ht
        exact ⟨k, _, ih _ ht.2, (Nat.sub_add_cancel ht.1).symm⟩

private def reachable := mask [1, 2, 3, 4, 5, 7, 14]

private lemma unpack {n : ℕ} (h : reachable.testBit n) :
    ∃ t u v w x y z : ℕ,
      t^5 + 2*u^5 + 3*v^5 + 4*w^5 + 5*x^5 + 7*y^5 + 14*z^5 = n := by
  have h' := witness [1, 2, 3, 4, 5, 7, 14] n h
  simp only [sums] at h'
  obtain ⟨t, _, ⟨u, _, ⟨v, _, ⟨w, _, ⟨x, _, ⟨y, _, ⟨z, _, _, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h'
  exact ⟨t, u, v, w, x, y, z, by omega⟩

private def window : ℕ := ((1 <<< 150000) - 1) <<< 150001

private lemma certified : (reachable ||| (reachable <<< 1)) &&& window = window := by
  decide +kernel

private lemma low_bits (k n : ℕ) :
    Nat.testBit ((1 <<< k) - 1) n = decide (n < k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private lemma covered {n : ℕ} (lo : 150000 < n) (hi : n ≤ 300000) :
    reachable.testBit n = true ∨ reachable.testBit (n-1) = true := by
  have hw : window.testBit n = true := by
    rw [window, Nat.testBit_shiftLeft, low_bits, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    omega
  have h := congrArg (fun b : ℕ => b.testBit n) certified
  rw [Nat.testBit_and, hw, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft,
    decide_eq_true (show 1 ≤ n by omega), Bool.true_and, Bool.or_eq_true] at h
  exact h

theorem OMA.solution : OMA.R_oeis_a271169_R1_H1_R1_H1_R1.H1 := by
  intro n lo hi hn hp
  rcases covered lo hi with h | h
  · exact (hn (unpack h)).elim
  · exact (hp (unpack h)).elim

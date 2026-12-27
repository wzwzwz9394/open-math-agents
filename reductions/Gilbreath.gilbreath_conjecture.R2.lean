import FormalConjectures.Wikipedia.Gilbreath
import Mathlib

-- Reduction Gilbreath.gilbreath_conjecture.R2 of Gilbreath's conjecture
-- Credit: @scootermi

/-!
# Gilbreath's conjecture from the Chase–Hunter–Tao deterministic criterion

Every entry of a row `k ≥ 1` past column `0` is even, so it suffices that `d m 1 ≤ 2` for all
`m ≥ 1`. For `m ≥ 2^38` we start at row `⌊m/2⌋`, halve the (even) row, and apply the
Chase–Hunter–Tao criterion (`H1`) with `M = 2`, `N' = 1`, `N = m - m/2 + 1`, `L = 3⌊log₂ m⌋`,
`R k = 2^24 L 4^k` (so `R 0 = 2^18 L 8^2`). `H2`, `H3` are the prime-side inputs, `H4` the finite
range; the side condition `2 R 2 + m/2 < m` is proved below (`arith_side`).
-/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R2

open Gilbreath

/-- Chase–Hunter–Tao (arXiv:2607.08712) Thm 1.6, deterministic criterion, stated with deliberate slack.
The iterate below is the `i`-th row of iterated absolute differences of `a`. The paper requires
`R_0 ≥ 100 L 8^M` (for a sufficiently large absolute constant); we require the much stronger
`R 0 ≥ 2^18 L 8^M`, so `H1` follows from Thm 1.6 even if that constant must be as large as `2^18`. -/
def H1 : Prop := ∀ (M L N N' : ℕ) (R : ℕ → ℕ) (a : ℕ → ℕ),
  1 ≤ M → 1 ≤ L → 1 ≤ N' → N' ≤ N → 1 < R 0 → (∀ m, 1 ≤ m → m ≤ M → 4 * R (m-1) ≤ R m) →
  2 ^ 18 * L * 8 ^ M ≤ R 0 → 2 * R M < N - N' →
  (∀ n, 1 ≤ n → n ≤ N → a n ≤ 2 ^ M) →
  (∀ i j, i + L ≤ N → 1 ≤ j → j + L ≤ N - i + 1 → ∃ t < L, (fun f : ℕ → ℕ => fun j => Int.natAbs ((f (j+1) : ℤ) - f j))^[i] a (j+t) ≠ 0) →
  (∀ m d i k j, 1 ≤ m → m ≤ M → 2 ^ (M-m) < d → d ≤ 2 ^ (M-m+1) → i ≤ 2 * R (m-1) →
     R m - 3 * R (m-1) ≤ k → N' ≤ j → j + k ≤ N - i + 1 →
     ∃ t < k, (fun f : ℕ → ℕ => fun j => Int.natAbs ((f (j+1) : ℤ) - f j))^[i] a (j+t) ≠ 0 ∧ (fun f : ℕ → ℕ => fun j => Int.natAbs ((f (j+1) : ℤ) - f j))^[i] a (j+t) ≠ d) →
  (fun f : ℕ → ℕ => fun j => Int.natAbs ((f (j+1) : ℤ) - f j))^[N-1] a 1 ≤ 1

/-- Start (decay with slack): row `⌊m/2⌋` is bounded by `8` on columns `1 .. m - m/2 + 1`, `m ≥ 2^38`
(discharged by child R2.H2.R1 from an RH-conditional gap bound plus a window hypothesis). -/
def H2 : Prop := ∀ m j : ℕ, 2^38 ≤ m → 1 ≤ j → j ≤ m - m/2 + 1 → Gilbreath.d (m/2) j ≤ 8

/-- For `m ≥ 2^38`, with `L = 3⌊log₂ m⌋`, `N = m - m/2 + 1`, `R s = 2^24 L 4^s`, in rows `≥ m/2`:
no zero run of length `L`, and no long shallow `{0, 2e}` block at scales `s = 1, 2`. -/
def H3 : Prop :=
  (∀ m i j : ℕ, 2^38 ≤ m → i + 3 * Nat.log 2 m ≤ m - m/2 + 1 → 1 ≤ j →
    j + 3 * Nat.log 2 m ≤ m - m/2 + 1 - i + 1 →
    ∃ t < 3 * Nat.log 2 m, Gilbreath.d (m/2 + i) (j+t) ≠ 0) ∧
  (∀ m s e i k j : ℕ, 2^38 ≤ m → 1 ≤ s → s ≤ 2 → 2^(2-s) < e → e ≤ 2^(3-s) →
    i ≤ 2 * (2^24 * (3 * Nat.log 2 m) * 4^(s-1)) →
    2^24 * (3 * Nat.log 2 m) * 4^s - 3 * (2^24 * (3 * Nat.log 2 m) * 4^(s-1)) ≤ k →
    1 ≤ j → j + k ≤ m - m/2 + 1 - i + 1 →
    ∃ t < k, Gilbreath.d (m/2 + i) (j+t) ≠ 0 ∧ Gilbreath.d (m/2 + i) (j+t) ≠ 2 * e)

/-- Finite range: `d m 1 ≤ 2` for `1 ≤ m < 2^38`; covered by Odlyzko's 1993 verification for the
first `π(10^13) ≈ 3.46·10^11 > 2^38` primes. -/
def H4 : Prop := ∀ m : ℕ, 1 ≤ m → m < 2^38 → Gilbreath.d m 1 ≤ 2

lemma arith_aux : ∀ k, 38 ≤ k → 2 ^ 30 * 3 * k < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    generalize 2^n = p at *
    omega

theorem arith_side : ∀ m : ℕ, 2^38 ≤ m → 2 * (2^24 * (3 * Nat.log 2 m) * 4^2) + m/2 < m := by
  intro m hm'
  have hk : 38 ≤ Nat.log 2 m := by
    have := Nat.log_mono_right (b := 2) hm'
    rwa [Nat.log_pow (by norm_num)] at this
  have hp := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have ha := arith_aux _ hk
  generalize Nat.log 2 m = k at *
  generalize 2 ^ k = p at *
  omega

lemma odd_prime_nth (j : ℕ) (hj : 1 ≤ j) : Gilbreath.d 0 j % 2 = 1 := by
  show Nat.nth Nat.Prime j % 2 = 1
  have hp := Nat.prime_nth_prime j
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime j :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at hlt
  rcases Nat.mod_two_eq_zero_or_one (Nat.nth Nat.Prime j) with h0 | h1
  · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  · exact h1

lemma even_d : ∀ r j, 1 ≤ r → 1 ≤ j → 2 ∣ Gilbreath.d r j := by
  intro r
  induction r with
  | zero => intro j h; omega
  | succ r ih =>
    intro j _ hj
    show 2 ∣ Int.natAbs ((Gilbreath.d r (j+1) : Int) - Gilbreath.d r j)
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      have a := odd_prime_nth (j+1) (by omega)
      have b := odd_prime_nth j hj
      omega
    · have a := ih (j+1) h0 (by omega)
      have b := ih j h0 hj
      omega

lemma d_succ (k n : ℕ) : d (k + 1) n = Int.natAbs ((d k (n + 1) : ℤ) - d k n) := rfl

lemma iter_succ (a : ℕ → ℕ) (i j : ℕ) :
    (fun f : ℕ → ℕ => fun j => Int.natAbs ((f (j+1) : ℤ) - f j))^[i+1] a j = Int.natAbs (((fun f : ℕ → ℕ => fun j => Int.natAbs ((f (j+1) : ℤ) - f j))^[i] a (j+1) : ℤ) - (fun f : ℕ → ℕ => fun j => Int.natAbs ((f (j+1) : ℤ) - f j))^[i] a j) := by
  rw [Function.iterate_succ_apply']

lemma gil_half (r : ℕ) (hr : 1 ≤ r) :
    ∀ i j, 1 ≤ j → (fun f : ℕ → ℕ => fun j => Int.natAbs ((f (j+1) : ℤ) - f j))^[i] (fun j => Gilbreath.d r j / 2) j = Gilbreath.d (r+i) j / 2 := by
  intro i
  induction i with
  | zero => intro j _; rfl
  | succ i ih =>
    intro j hj
    rw [iter_succ, ih (j+1) (by omega), ih j hj, show r + (i+1) = (r+i) + 1 by omega, d_succ]
    have a := even_d (r+i) (j+1) (by omega) (by omega)
    have b := even_d (r+i) j (by omega) hj
    omega

theorem main : H1 → H2 → H3 → H4 → type_of% @Gilbreath.gilbreath_conjecture := by
  intro h1 h2 h3 h5 k
  obtain ⟨h3, h4⟩ := h3
  have h6 := arith_side
  have key1 : ∀ m : ℕ, 1 ≤ m → d m 1 ≤ 2 := by
    intro m hm
    by_cases hsmall : m < 2^38
    · exact h5 m hm hsmall
    · have hm0 : 2^38 ≤ m := by omega
      have hmn : 274877906944 ≤ m := by norm_num at hm0; exact hm0
      have hlog : 0 < Nat.log 2 m := Nat.log_pos (by norm_num) (by omega)
      have hr0 : 1 ≤ m/2 := by omega
      have hL : 1 ≤ 3 * Nat.log 2 m := by omega
      have h6m := h6 m hm0
      have hG := gil_half (m/2) hr0
      have := h1 2 (3 * Nat.log 2 m) (m - m/2 + 1) 1 (fun k => 2^24 * (3 * Nat.log 2 m) * 4^k)
        (fun j => Gilbreath.d (m/2) j / 2)
        (by norm_num) hL le_rfl (by omega)
        (by norm_num; omega)
        (by intro mm a b; interval_cases mm <;> norm_num <;> omega)
        (by norm_num; try omega)
        (by omega)
        (by intro n a b; have := h2 m n hm0 a b; show d (m/2) n / 2 ≤ 4; omega)
        (by
          intro i j a b c
          obtain ⟨t, ht, hne⟩ := h3 m i j hm0 a b c
          refine ⟨t, ht, ?_⟩
          rw [hG i (j+t) (by omega)]
          have := even_d (m/2 + i) (j+t) (by omega) (by omega)
          omega)
        (by
          intro s e i kk j a b c d' f g hj l
          obtain ⟨t, ht, hne1, hne2⟩ := h4 m s e i kk j hm0 a b c
            (by rwa [show 2 - s + 1 = 3 - s by omega] at d') f g hj l
          refine ⟨t, ht, ?_⟩
          rw [hG i (j+t) (by omega)]
          have := even_d (m/2 + i) (j+t) (by omega) (by omega)
          omega)
      rw [hG _ _ le_rfl, show m/2 + (m - m/2 + 1 - 1) = m by omega] at this
      have := even_d m 1 hm le_rfl
      omega
  have key : ∀ m : ℕ, d (m + 1) 0 = 1 := by
    intro m
    induction m with
    | zero =>
      rw [d_succ]
      show Int.natAbs (((1 : ℕ).nth Nat.Prime : ℤ) - ((0 : ℕ).nth Nat.Prime : ℤ)) = 1
      rw [Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two]
      rfl
    | succ m ih =>
      rw [d_succ, ih]
      have he := even_d (m + 1) 1 (by omega) le_rfl
      have hb : d (m + 1) 1 ≤ 2 := key1 (m + 1) (by omega)
      have h02 : d (m + 1) 1 = 0 ∨ d (m + 1) 1 = 2 := by omega
      rcases h02 with h | h <;> rw [h] <;> norm_num
  obtain ⟨k, hk⟩ := k
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact key m

end OMA.R_Gilbreath_gilbreath_conjecture_R2


import OMAReductions.R_oeis_a358617_R1

/-!
# Gilbreath upper density via binary submasks of the row index

Outside column zero all input primes are odd. After the first
difference the entries there are even. For two numbers of like parity,
the second lowest bit of their absolute difference is the XOR of
their second lowest bits. Column zero stays odd from row one on.

H1 is the prime-independent binary difference formula. Over F₂ factor
(1+X)^k into the product of 1+X^(2^e) over the set bits e of k.
The exponents occurring are exactly t with (t &&& k) = t.

H2 asks for an upper bound involving only residues of primes modulo
four. When n-1 is a power of two it tests agreements at that single
lag. In general it tests the parity across the binary submasks.
A zero must pass the test, but a positive multiple of four also passes.
The resulting implication is one-sided and only for the upper density.
-/

namespace OMA.R_oeis_a358617_R1_H2_R1

open OMA.S_oeis_a358617 Filter

private theorem odd_column (j : ℕ) (hj : 0 < j) : gil 0 j % 2 = 1 := by
  rw [gil]
  have h := Nat.add_two_le_nth_prime j
  exact (Nat.prime_nth_prime j).eq_two_or_odd.resolve_left (by omega)

private theorem column_parity (k j : ℕ) (hj : 0 < j) :
    gil k j % 2 = if k = 0 then 1 else 0 := by
  induction k generalizing j with
  | zero => exact odd_column j hj
  | succ k ih =>
    rw [gil, if_neg (Nat.succ_ne_zero k)]
    have h := ih j hj
    have h' := ih (j+1) (by omega)
    omega

private theorem first_odd (k : ℕ) : gil (k+1) 0 % 2 = 1 := by
  induction k with
  | zero => norm_num [gil]
  | succ k ih =>
    rw [gil]
    have h := column_parity (k+1) 1 (by decide)
    rw [if_neg (Nat.succ_ne_zero k)] at h
    rw [Nat.zero_add]
    cases e : ((gil (k+1) 1 : ℤ) - (gil (k+1) 0 : ℤ)) with
    | ofNat m =>
      change m % 2 = 1
      rw [Int.ofNat_eq_natCast] at e
      omega
    | negSucc m =>
      change (m+1) % 2 = 1
      omega

private theorem bit_step (k j : ℕ) (hj : 0 < j) :
    gil (k+1) j / 2 % 2 = (gil k j / 2 + gil k (j+1) / 2) % 2 := by
  rw [gil]
  have h := column_parity k j hj
  have h' := column_parity k (j+1) (by omega)
  omega

def H1 : Prop :=
  ∀ u : ℕ → ℕ → ℕ,
    (∀ k j : ℕ, 0 < j → u (k+1) j % 2 = (u k j + u k (j+1)) % 2) →
    ∀ k j : ℕ, 0 < j → u k j % 2 =
      (∑ t ∈ (Finset.range (k+1)).filter (fun t => t &&& k = t), u 0 (j+t)) % 2

def H2 : Prop :=
  ∃ c : ℝ, c < 3 / 5 ∧ ∀ᶠ n : ℕ in atTop,
    let mask := (Finset.range n).filter (fun t => t &&& (n-1) = t)
    (((Finset.range n).filter (fun j => 0 < j ∧
      (∑ t ∈ mask, Nat.nth Nat.Prime (j+t) / 2) % 2 = 0)).card : ℝ) ≤ c * n

theorem main : H1 → H2 → OMA.R_oeis_a358617_R1.H2 := by
  rintro expand ⟨c, hc, bound⟩
  let f := fun n : ℕ => (a n : ℝ) / n
  have lower : ∀ᶠ n in atTop, 0 ≤ f n :=
    Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have upper : ∀ᶠ n in atTop, f n ≤ c := by
    filter_upwards [bound, eventually_ge_atTop 2] with n hn hn2
    have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (div_le_iff₀ pos).mpr
    refine le_trans ?_ hn
    apply Nat.cast_le.mpr
    unfold a
    apply Finset.card_le_card
    intro j hj
    obtain ⟨mem, zero⟩ := Finset.mem_filter.mp hj
    have hj0 : 0 < j := by
      by_contra h
      have eq : j = 0 := by omega
      have odd := first_odd (n-2)
      rw [show n - 2 + 1 = n - 1 by omega, ← eq] at odd
      omega
    refine Finset.mem_filter.mpr ⟨mem, hj0, ?_⟩
    have h := expand (fun k i => gil k i / 2) bit_step (n-1) j hj0
    rw [zero, show n - 1 + 1 = n by omega] at h
    simpa only [gil, Nat.zero_div, Nat.zero_mod] using h.symm
  exact (limsup_le_of_le (IsCoboundedUnder.of_frequently_ge lower.frequently) upper).trans_lt hc

end OMA.R_oeis_a358617_R1_H2_R1

import FormalConjectures.Wikipedia.ThabitNumber

/-!
# Lucas–Lehmer–Riesel primality reduction for Thābit ibn Qurra amicable triples

For any integer `N = k * 2 ^ m - 1` with `1 ≤ k`, `2 ≤ m`, and `k + 2 ≤ 2 ^ m`,
Riesel's (1969) Lucas–Lehmer–Riesel criterion states that if some integer seed `s₀`
yields a `(m - 2)`-th iterate of `x ↦ x ^ 2 - 2` divisible by `N`, then `N` is prime
(indeed, this is an exact characterization of primality of `N`).

* `H1`: Unconditional Lucas–Lehmer–Riesel primality sufficiency for all `N = k * 2 ^ m - 1`
  with `1 ≤ k`, `2 ≤ m`, and `k + 2 ≤ 2 ^ m`.
* `H2`: Existence of an exponent `n > 7` and integer seeds `a, b, c` whose Lucas–Lehmer–Riesel
  iterates vanish modulo `3 * 2 ^ (n - 1) - 1`, `3 * 2 ^ n - 1`, and `9 * 2 ^ (2 * n - 1) - 1`.

`main` applies `H1` three times (to `(3, n - 1)`, `(3, n)`, and `(9, 2 * n - 1)`) to deduce
`ThabitNumber.exists_thabit_amicable_exponent_gt_seven`.
-/

namespace OMA.R_ThabitNumber_exists_thabit_amicable_exponent_gt_seven_R1

/-- Unconditional Lucas–Lehmer–Riesel sufficiency criterion for `N = k * 2 ^ m - 1`. -/
def H1 : Prop :=
  ∀ (k m : ℕ) (s₀ : ℤ), 1 ≤ k → 2 ≤ m → k + 2 ≤ 2 ^ m →
    ((k * 2 ^ m - 1 : ℕ) : ℤ) ∣ Nat.iterate (fun x : ℤ => x ^ 2 - 2) (m - 2) s₀ →
    (k * 2 ^ m - 1).Prime

/-- Existence of an exponent `n > 7` with Lucas–Lehmer–Riesel witnesses for the three
Thābit ibn Qurra factors `3 * 2 ^ (n - 1) - 1`, `3 * 2 ^ n - 1`, and `9 * 2 ^ (2 * n - 1) - 1`. -/
def H2 : Prop :=
  ∃ n > 7, ∃ a b c : ℤ,
    ((3 * 2 ^ (n - 1) - 1 : ℕ) : ℤ) ∣ Nat.iterate (fun x : ℤ => x ^ 2 - 2) (n - 3) a ∧
    ((3 * 2 ^ n - 1 : ℕ) : ℤ) ∣ Nat.iterate (fun x : ℤ => x ^ 2 - 2) (n - 2) b ∧
    ((9 * 2 ^ (2 * n - 1) - 1 : ℕ) : ℤ) ∣ Nat.iterate (fun x : ℤ => x ^ 2 - 2) (2 * n - 3) c

theorem main : H1 → H2 → type_of% @ThabitNumber.exists_thabit_amicable_exponent_gt_seven := by
  intro hllr ⟨n, hn, a, b, c, ha, hb, hc⟩
  have h2_nm1 : 128 ≤ 2 ^ (n - 1) :=
    le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2_n : 256 ≤ 2 ^ n :=
    le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2_2nm1 : 32768 ≤ 2 ^ (2 * n - 1) :=
    le_trans (by decide : 32768 ≤ 2 ^ 15) (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨n, hn, ?_, ?_, ?_⟩
  · exact hllr 3 (n - 1) a (by decide) (by omega) (by omega)
      (by simpa [show n - 1 - 2 = n - 3 by omega] using ha)
  · exact hllr 3 n b (by decide) (by omega) (by omega) hb
  · exact hllr 9 (2 * n - 1) c (by decide) (by omega) (by omega)
      (by simpa [show 2 * n - 1 - 2 = 2 * n - 3 by omega] using hc)

end OMA.R_ThabitNumber_exists_thabit_amicable_exponent_gt_seven_R1

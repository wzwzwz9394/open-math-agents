import OMAStatements.S_dobbertin_apn_power_conjecture

/-
Reduction of `dobbertin-apn-power-conjecture` to odd exponents, via cyclotomic equivalence
(Dobbertin 2000; Blondeau-Canteaut-Charpin 2010, §2):
- `H1`: (a) Frobenius invariance: since `(u + v)² = u² + v²` in characteristic 2, the solutions of
  `(x + a)^e + x^e = b` also solve `(x + a)^(2e) + x^(2e) = b²`, so if `x^(2e)` is APN on
  `GF(2^n)` then so is `x^e`; (b) the set of exponents equivalent to a known APN family is closed
  under doubling modulo `2^n - 1` (cyclotomic shift `2^i ↦ 2^(i+1)`, with `2^n ≡ 1`, and for the
  inverse class the inverse `d'` is replaced by `2^(n-1) d'`).
- `H2`: Dobbertin's conjecture restricted to odd exponents `d`.
-/

namespace OMA.R_dobbertin_apn_power_conjecture_R1

open OMA.S_dobbertin_apn_power_conjecture

def H1 : Prop :=
  (∀ n e : ℕ, 1 ≤ n → IsAPNPow n (2 * e) → IsAPNPow n e) ∧
  (∀ n e : ℕ, 1 ≤ n → KnownAPNExp n e → KnownAPNExp n (2 * e))

def H2 : Prop :=
  ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → d < 2 ^ n - 1 → Odd d →
    IsAPNPow n d → KnownAPNExp n d

theorem main : H1 → H2 → type_of% @OMA.S_dobbertin_apn_power_conjecture.main := by
  rintro ⟨hfrob, hcyc⟩ h2 n d hn
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd1 hd2 hapn
    rcases Nat.even_or_odd d with ⟨e, rfl⟩ | hodd
    · have he : e + e = 2 * e := by ring
      rw [he] at hapn ⊢
      exact hcyc n e hn (ih e (by omega) (by omega) (by omega) (hfrob n e hn hapn))
    · exact h2 n d hn hd1 hd2 hodd hapn

end OMA.R_dobbertin_apn_power_conjecture_R1

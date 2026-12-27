import OMAStatements.S_oeis_a259269
import Mathlib

open PowerSeries

-- With H = X - 3 A² G and G ∘ H = X, both sides of A ∘ H = 2 X H - X² + A³ have the same derivative. Modulo 3, H = X,
-- so A = X² + A³ = X² + A(X³): the coefficient of x^(2m) is 1 when m is a power of 3 and 0 otherwise.
theorem OMA.solution : type_of% @OMA.S_oeis_a259269.main := by
  intro A G h d g
  obtain ⟨H, e⟩ : ∃ H, H = X - C (3 : ℤ) * A ^ 2 * G := ⟨_, rfl⟩
  rw [← e] at g
  have c : constantCoeff H = 0 := by simp [e, h]
  have K := HasSubst.of_constantCoeff_zero' c
  let f := Int.castRingHom (ZMod 3)
  have m : map f H = X := by
    rw [e, map_sub, map_mul, map_mul, map_C, show f 3 = 0 from rfl]
    simp
  have p : map _ _ = subst (map _ _) (map _ _) := map_subst K A (h := f)
  rw [show subst H A = X * H + X * H - X ^ 2 + A ^ 3 by
    apply derivative.ext
    · rw [derivative_subst K, d, subst_mul K, subst_C, g]
      simp [d, e, Derivation.leibniz_pow]
      ring
    · exact (constantCoeff_subst_eq_zero c _ h).trans (by simp [h])] at p
  have := Fact.mk Nat.prime_three
  rw [m, ← map_algebraMap_eq_subst_X, map_add, map_sub, map_add, map_mul, m, map_pow, map_pow, ← MvPowerSeries.map_frobenius_expand 3 (by simp)] at p
  simp [ZMod.frobenius_zmod] at p
  classical
  have j : ∀ n, ((coeff (2 * (n + 1)) A : ℤ) : ZMod 3) = if ∃ k, n + 1 = 3 ^ k then 1 else 0 := fun n => n.strongRec fun n i => by
    have := congrArg (coeff (2 * (n + 1))) p
    simp [f, ← pow_two, show coeff _ (MvPowerSeries.expand 3 _ _) = _ from coeff_expand .., coeff_X_pow] at this
    rw [← this]
    by_cases z : 3 ∣ n + 1
    · obtain ⟨_ | m, _⟩ := z
      · simp_all
      have e : (∃ k, n + 1 = 3 ^ k) ↔ ∃ k, m + 1 = 3 ^ k := ⟨fun ⟨k, e⟩ => ⟨k - 1, by cases k <;> grind⟩, fun ⟨k, e⟩ => ⟨k + 1, by grind⟩⟩
      rw [if_neg (by omega), if_pos (by omega), show 2 * (n + 1) / 3 = 2 * (m + 1) by omega, i m (by omega)]
      simp [e]
    · have e : (∃ k, n + 1 = 3 ^ k) ↔ n = 0 := ⟨fun ⟨k, e⟩ => by cases k <;> grind, fun e => ⟨0, by simp [e]⟩⟩
      simp [e, show ¬ 3 ∣ 2 * (n + 1) by omega]
  intro n hn
  have := j (2 * n - 2)
  rw [show 2 * (2 * n - 2 + 1) = 4 * n - 2 by omega, show 2 * n - 2 + 1 = 2 * n - 1 by omega] at this
  have a x := ZMod.intCast_eq_intCast_iff' (coeff (4 * n - 2) A) x 3
  have b := a 0
  have a := a 1
  simp at a b
  split_ifs at this <;> simp_all

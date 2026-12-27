import OMAStatements.S_oeis_a303563
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open PowerSeries
open scoped Classical

namespace OMA.P_oeis_a303563

open OMA.S_oeis_a303563

private lemma sq_exp (F : PowerSeries (ZMod 2)) : F ^ 2 = expand 2 (by decide) F := by
  simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)).symm

private noncomputable def B : PowerSeries (ZMod 2) :=
  mk fun n => if n = 0 ∨ ∃ k : ℕ, n = 2 ^ k then 1 else 0

private lemma b_eq : B = B ^ 2 + X := by
  ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [map_add, sq_exp, coeff_expand_mul, coeff_X, if_neg (by omega), add_zero]
    simp only [B, coeff_mk]
    congr 1; exact propext ⟨fun h => h.elim (fun _ => Or.inl (by omega)) fun ⟨k, hk⟩ => by
      rcases k with _ | k; · simp at hk
      · rw [pow_succ'] at hk; exact Or.inr ⟨k, by omega⟩,
      fun h => h.elim (fun _ => Or.inl (by omega)) fun ⟨k, hk⟩ => Or.inr ⟨k + 1, by rw [pow_succ', hk]⟩⟩
  · rw [map_add, sq_exp, coeff_expand_of_not_dvd (h := by omega), zero_add, coeff_X]
    simp only [B, coeff_mk]
    congr 1; exact propext ⟨fun h => h.elim (fun _ => by omega) fun ⟨k, hk⟩ => by
      rcases k with _ | k; · exact hk
      · rw [pow_succ'] at hk; omega, fun h => Or.inr ⟨0, h⟩⟩

private lemma odd_pow (e : ℕ) : B ^ (2 * e + 1) = (B ^ (e + 1)) ^ 2 + X * (B ^ e) ^ 2 := by
  rw [pow_succ, mul_comm 2 e, pow_mul, mul_comm, pow_succ B e, mul_pow]
  linear_combination (B ^ e) ^ 2 * b_eq

private lemma diag_odd (m q : ℕ) (hm : 0 < m) (hq : Odd q) : (B ^ (m * q + 1)).coeff m = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
      rw [show 2 * (j + 1) * q + 1 = 2 * ((j + 1) * q) + 1 by ring, odd_pow, map_add, sq_exp,
        coeff_expand_mul, show 2 * (j + 1) = (2 * j + 1) + 1 by omega, coeff_succ_X_mul, sq_exp,
        coeff_expand_of_not_dvd (h := by omega), add_zero]
      exact ih (j + 1) (by omega) (by omega)
    · obtain ⟨t, rfl⟩ := hq
      rw [show (2 * j + 1) * (2 * t + 1) + 1 = (2 * j * t + j + t + 1) * 2 by ring, pow_mul, sq_exp]
      exact coeff_expand_of_not_dvd 2 (by decide) _ (by omega)

theorem parity (n : ℕ) : Odd (series.coeff n) ↔ ∃ k : ℕ, n = 2 ^ k - 1 := by
  let φ := Int.castRingHom (ZMod 2)
  have h0 : recipCoeff 0 = 1 := by rw [recipCoeff]; decide
  have hid : (mk recipCoeff).map φ = B := by
    let F := (mk recipCoeff).map φ
    have f0 : F.constantCoeff = 1 := by simp [F, ← coeff_zero_eq_constantCoeff_apply, h0]
    have b0 : B.constantCoeff = 1 := by simp [B, ← coeff_zero_eq_constantCoeff_apply]
    change F = B; ext m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | _ | r
      · simpa [coeff_zero_eq_constantCoeff] using f0.trans b0.symm
      · have h1 : recipCoeff 1 = -1 := by rw [recipCoeff]; decide
        simp [F, B, h1, show ∃ k : ℕ, 1 = 2 ^ k from ⟨0, rfl⟩]
      · set m := r + 2
        let e := m ^ 2 + m + 1
        let P : PowerSeries ℤ := mk fun k => if k < m then recipCoeff k else 0
        have hdiv : ((m : ℤ) ^ 2 + m + 1) ∣ (P ^ e).coeff m := by
          have hd := congrArg (coeff (R := ℤ) (r + 1)) (derivative_pow P e)
          rw [coeff_derivative, mul_assoc, show (e : PowerSeries ℤ) = C (e : ℤ) by simp, coeff_C_mul] at hd
          refine ⟨(P ^ e).coeff m - ((r : ℤ) + 3) * (P ^ (e - 1) * derivative ℤ P).coeff (r + 1), ?_⟩
          dsimp [e, m] at hd ⊢; linear_combination -((r : ℤ) + 3) * hd
        have he : ((e : ℕ) : ZMod 2) = 1 := by
          rcases Nat.even_or_odd' m with ⟨j, hm | hm⟩ <;> simp [e, hm, show (2 : ZMod 2) = 0 by decide]; decide
        have hF : F.coeff m = -((P.map φ ^ e).coeff m) := by
          have hex := congrArg φ (Int.ediv_mul_cancel (dvd_neg.mpr hdiv))
          have hrec : recipCoeff m = -((P ^ e).coeff m) / ((m : ℤ) ^ 2 + m + 1) := by
            conv_lhs => rw [recipCoeff]
            simp [P, e, show ¬m < 2 by omega]; rfl
          rw [← hrec, map_mul, show φ ((m : ℤ) ^ 2 + m + 1) = 1 by exact_mod_cast he, mul_one] at hex
          simpa [F, ← map_pow, coeff_map] using hex
        have hB : (B ^ e).coeff m = 0 := by
          dsimp [e]
          rcases Nat.even_or_odd' m with ⟨j, hm | hm⟩
          · rw [hm, show (2 * j) ^ 2 + 2 * j + 1 = 2 * j * (2 * j + 1) + 1 by ring]
            exact diag_odd _ _ (by omega) ⟨j, rfl⟩
          · rw [hm, show (2 * j + 1) ^ 2 + (2 * j + 1) + 1 = 2 * (j * (2 * (j + 1) + 1) + 1) + 1 by ring,
              odd_pow, map_add, sq_exp, coeff_expand_of_not_dvd (h := by omega), coeff_succ_X_mul, sq_exp,
              coeff_expand_mul, zero_add]
            exact diag_odd _ _ (by omega) ⟨j + 1, rfl⟩
        let Q := P.map φ
        obtain ⟨T, hT⟩ : (X : PowerSeries (ZMod 2)) ^ m ∣ B - Q :=
          X_pow_dvd_iff.mpr fun k hk => by simp [Q, P, hk, ← ih k hk, F]
        have sh (U : PowerSeries (ZMod 2)) : (X ^ m * U).coeff m = U.constantCoeff := by
          simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul U m 0
        have q0 : Q.constantCoeff = 1 := by simp [Q, P, ← coeff_zero_eq_constantCoeff_apply, h0]
        have hd : (B ^ e).coeff m - (Q ^ e).coeff m = (e : ZMod 2) * (B.coeff m - Q.coeff m) := by
          rw [← map_sub, ← (Commute.all B Q).mul_geom_sum₂ e, hT, mul_assoc, sh, map_mul,
            show constantCoeff (∑ i ∈ Finset.range e, B ^ i * Q ^ (e - 1 - i)) = e by simp [b0, q0],
            show B.coeff m - Q.coeff m = T.constantCoeff by rw [← map_sub, hT, sh], mul_comm]
        rw [hB, he, show Q.coeff m = 0 by simp [Q, P], zero_sub, sub_zero, one_mul] at hd
        exact hF.trans hd
  let A := series.map φ
  have hinv : A * B = 1 := by
    rw [← hid]; dsimp [A]; rw [← map_mul,
      show series * mk recipCoeff = 1 from invOfUnit_mul _ _ (by simp [h0]), map_one]
  have hc := congrArg (coeff (R := ZMod 2) (n + 1)) (show X * A = 1 - B by
    have : (X : PowerSeries (ZMod 2)) = B * (1 - B) := by linear_combination -b_eq
    linear_combination A * this + (1 - B) * hinv)
  rw [coeff_succ_X_mul, map_sub, coeff_one, if_neg (by omega), zero_sub] at hc
  simp only [B, coeff_mk, Nat.succ_ne_zero, false_or] at hc
  rw [← ZMod.intCast_eq_one_iff_odd]; change A.coeff n = 1 ↔ _
  have hpow : (∃ k : ℕ, n + 1 = 2 ^ k) ↔ ∃ k : ℕ, n = 2 ^ k - 1 :=
    exists_congr fun k => by have := Nat.one_le_two_pow (n := k); omega
  rw [hc, ← hpow]; split_ifs with h <;> simp [h]

end OMA.P_oeis_a303563

theorem OMA.solution : type_of% @OMA.S_oeis_a303563.main := OMA.P_oeis_a303563.parity

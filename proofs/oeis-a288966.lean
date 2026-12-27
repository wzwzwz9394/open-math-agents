import OMAStatements.S_oeis_a288966
import Mathlib

open OMA.S_oeis_a288966
theorem Z {n i : ℕ} {p q : ℤ} (hn : 1 < n) (hp : 1 ≤ p) (hq : 1 ≤ q) (h : n < (p + 1) * (q + 1)) (h1 : p + 1 ≤ n.minFac) (h2 : p + n - q = i) : ((p + 1) * q = n ↔ i + 1 = n + n.minFac - n / n.minFac) ∧ ((p + 1) * q < n → p + 1 < n.minFac) := by
  have ⟨c, hc⟩ := n.minFac_dvd
  have := (Nat.minFac_prime hn.ne').two_le
  have := Nat.div_le_self n n.minFac
  have e : n / n.minFac = c := Nat.div_eq_of_eq_mul_right (by omega) hc
  zify at hc
  have a : (c : ℤ) < q + 1 := by
    apply lt_of_mul_lt_mul_left (a := (n.minFac : ℤ)) <;> nlinarith
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have := Nat.minFac_le_of_dvd (m := (p + 1).toNat) (n := n) (by omega) (by zify; rw [Int.toNat_of_nonneg (by omega), ← h]; simp)
    have b : p + 1 = n.minFac := by omega
    have : q = c := by
      apply mul_left_cancel₀ (a := p + 1) <;> grind
    omega
  · have : q = c := by omega
    have : p + 1 = n.minFac := by omega
    grind
  · by_contra
    have : p + 1 = n.minFac := by omega
    have : q < c := by
      apply lt_of_mul_lt_mul_left (a := (n.minFac : ℤ)) <;> grind
    omega
theorem J {n : ℕ} (hn : 1 < n) (i : ℕ) : i + 3 ≤ n + n.minFac - n / n.minFac → ∃ x p q : ℤ, run n (i + 1) = some (x, n - (p + 1) * q, p, q) ∧ 1 ≤ p ∧ 1 ≤ q ∧ n < (p + 1) * (q + 1) ∧ p + 1 ≤ n.minFac ∧ p + n - q = (i + 2 : ℕ) := by
  have := (Nat.minFac_prime hn.ne').two_le
  have := n.minFac_le (by omega)
  induction i with
  | zero => exact fun _ => ⟨0, 1, n - 1, by simp [run, body]; grind, by grind⟩
  | succ i ih =>
    intro h
    obtain ⟨x, p, q, h1, h2, h3, h4, h5, h6⟩ := ih (by omega)
    have ⟨a, b⟩ := Z hn h2 h3 h4 h5 h6
    rw [run, h1]
    simp only [body]
    split_ifs
    · have : 1 < q := by nlinarith
      exact ⟨n - (p + 1) * q + q, p, q - 1, by grind, by grind⟩
    · have := b (by omega)
      exact ⟨n - (p + 1) * q - (p + 1), p + 1, q, by grind, by grind⟩
    all_goals omega
theorem OMA.solution : type_of% @OMA.S_oeis_a288966.main := by
  intro n hn
  have := (Nat.minFac_prime hn.ne').two_le
  have := Nat.div_le_div_left this two_pos (a := n)
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨x, p, q, h1, h2, h3, h4, h5, h6⟩ := J hn (n + n.minFac - n / n.minFac - 3) (by omega)
    have := Z hn h2 h3 h4 h5 h6
    refine ⟨by omega, _, by convert h1 using 2; omega, ?_⟩
    grind [body]
  · rintro (_ | _ | i) ⟨h, s, h1, h2⟩
    · grind
    · simp_all [run, body]
      grind
    by_contra
    obtain ⟨x, p, q, h1, h2, h3, h4, h5, h6⟩ := J hn i (by omega)
    have := Z hn h2 h3 h4 h5 h6
    grind [body]

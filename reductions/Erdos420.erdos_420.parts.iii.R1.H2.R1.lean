import OMAReductions.R_Erdos420_erdos_420_parts_iii_R1

namespace OMA.R_Erdos420_erdos_420_parts_iii_R1_H2_R1

-- A monotone integer function below log cannot jump on every dyadic interval.
def H1 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → Monotone g →
    (∀ n : ℕ, 1 ≤ n → Real.exp (g n : ℝ) ≤ (n : ℝ)) →
    (∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ g n) →
    ∀ M : ℕ, ∃ X : ℕ, 1 ≤ X ∧ M ≤ g X ∧ g (2 * X) = g X

-- Fixed width estimate. The base (k+1)/k models the contribution from
-- a prime whose factorial valuation increases from k-1 to k.
def H2 : Prop :=
  ∀ k r : ℕ, 2 ≤ k → 1 ≤ r →
    ∃ M : ℕ, ∀ X h : ℕ, 1 ≤ X → M ≤ h → Real.exp (h : ℝ) ≤ (X : ℝ) →
      ∃ n : ℕ, X ≤ n ∧ n ≤ 2 * X ∧
        let T := fun m : ℕ => ∏ p ∈ (Finset.Icc 1 m).filter Nat.Prime,
          (m.factorial.factorization p + 1)
        let q := ((k : ℝ) + 1) / k
        q ^ r * (T n : ℝ) ≤ (T (n + h) : ℝ) ∧
          (T (n + h) : ℝ) ≤ q ^ (r + 1) * (T n : ℝ)

lemma mesh (x y : ℝ) (hx : 1 ≤ x) (hxy : x < y) :
    ∃ k r : ℕ, 2 ≤ k ∧ 1 ≤ r ∧
      let q := ((k : ℝ) + 1) / k
      x < q ^ r ∧ q ^ (r + 1) < y := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (3 * x / (y - x)))
  obtain ⟨hk2, hkx⟩ := max_lt_iff.mp hk
  have hk0 : (0 : ℝ) < k := by linarith
  let q := ((k : ℝ) + 1) / k
  have hq : 1 < q := (lt_div_iff₀ hk0).mpr (by linarith)
  have bound : x * q ^ 2 < y := by
    have hh := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hkx
    dsimp [q]
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
    nlinarith [mul_lt_mul_of_pos_right hh hk0, mul_le_mul_of_nonneg_left hk2.le
      (show 0 ≤ x by linarith)]
  have he : ∃ i : ℕ, x < q ^ i := pow_unbounded_of_one_lt x hq
  classical
  have hs := Nat.find_spec he
  cases hi : Nat.find he with
  | zero => rw [hi, pow_zero] at hs; exact (not_lt_of_ge hx hs).elim
  | succ i =>
    rw [hi] at hs
    have hp : q ^ i ≤ x := le_of_not_gt (Nat.find_min he (show i < Nat.find he by omega))
    refine ⟨k, i + 1, ?_, by omega, hs, ?_⟩
    · exact_mod_cast hk2.le
    · change q ^ (i + 2) < y
      rw [pow_add]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp (sq_nonneg q)) bound

theorem main : H1 → H2 → OMA.R_Erdos420_erdos_420_parts_iii_R1.H2 := by
  intro flat fixed g gz gm ge gu a b c d hb hd hab hac
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨k, r, hk, hr, hl, hu⟩ := mesh ((a : ℝ) / b) ((c : ℝ) / d)
    ((one_le_div hb').mpr (by exact_mod_cast hab))
    ((div_lt_div_iff₀ hb' hd').mpr (by exact_mod_cast hac))
  obtain ⟨M, hM⟩ := fixed k r hk hr
  obtain ⟨X, hX, hMX, hflat⟩ := flat g gz gm ge gu M
  obtain ⟨n, hn, hn', hlo, hhi⟩ := hM X (g X) hX hMX (ge X hX)
  have heq : g n = g X := le_antisymm ((gm hn').trans hflat.le) (gm hn)
  let T := fun m : ℕ => ∏ p ∈ (Finset.Icc 1 m).filter Nat.Prime,
    (m.factorial.factorization p + 1)
  have ht : (0 : ℝ) < T n := by
    exact_mod_cast (show 0 < T n from Finset.prod_pos fun p _ => Nat.succ_pos _)
  refine ⟨n, ?_⟩
  rw [heq]
  constructor
  · have h := (mul_lt_mul_of_pos_right hl ht).trans_le hlo
    rw [div_mul_eq_mul_div, div_lt_iff₀ hb', mul_comm _ (b : ℝ)] at h
    exact_mod_cast h
  · have h := hhi.trans_lt (mul_lt_mul_of_pos_right hu ht)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hd', mul_comm _ (d : ℝ)] at h
    exact_mod_cast h

end OMA.R_Erdos420_erdos_420_parts_iii_R1_H2_R1

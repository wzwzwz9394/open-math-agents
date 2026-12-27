-- Credit: @longvvy
import OMAReductions.R_dobbertin_apn_power_conjecture_R1

open OMA.S_dobbertin_apn_power_conjecture

private lemma two_pow_mod_eq {n : ℕ} (_hn : 1 ≤ n) :
    2 ^ n % (2 ^ n - 1) = 1 % (2 ^ n - 1) := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  conv_lhs => rw [show 2 ^ n = (2 ^ n - 1) + 1 by omega]
  exact Nat.add_mod_left (2 ^ n - 1) 1

private lemma two_pow_mod_shift {n k : ℕ} (hn : 1 ≤ n) :
    2 ^ k % (2 ^ n - 1) = 2 ^ (k % n) % (2 ^ n - 1) := by
  have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, two_pow_mod_eq hn, ← Nat.pow_mod, one_pow,
    ← Nat.mul_mod, one_mul]

private lemma cycEq_mul_two_pow {n d e k : ℕ} (hn : 1 ≤ n) (h : cycEq n d e) :
    cycEq n (2 ^ k * d) e := by
  rcases h with ⟨i, hi, hmod⟩
  refine ⟨(k + i) % n, Nat.mod_lt _ (by omega), ?_⟩
  calc
    (2 ^ k * d) % (2 ^ n - 1)
        = (2 ^ k % (2 ^ n - 1) * (d % (2 ^ n - 1))) % (2 ^ n - 1) := Nat.mul_mod _ _ _
    _ = (2 ^ k % (2 ^ n - 1) * ((2 ^ i * e) % (2 ^ n - 1))) % (2 ^ n - 1) := by rw [hmod]
    _ = (2 ^ k * (2 ^ i * e)) % (2 ^ n - 1) := (Nat.mul_mod _ _ _).symm
    _ = (2 ^ (k + i) * e) % (2 ^ n - 1) := by rw [← mul_assoc, ← pow_add]
    _ = (2 ^ (k + i) % (2 ^ n - 1) * (e % (2 ^ n - 1))) % (2 ^ n - 1) := Nat.mul_mod _ _ _
    _ = (2 ^ ((k + i) % n) % (2 ^ n - 1) * (e % (2 ^ n - 1))) % (2 ^ n - 1) := by
          rw [two_pow_mod_shift hn]
    _ = (2 ^ ((k + i) % n) * e) % (2 ^ n - 1) := (Nat.mul_mod _ _ _).symm

theorem OMA.solution : OMA.R_dobbertin_apn_power_conjecture_R1.H1 := by
  constructor
  · intro n e _ h2e
    classical
    intro a b ha
    have hsub :
        (Finset.univ.filter (fun x : GaloisField 2 n => (x + a) ^ e + x ^ e = b)) ⊆
        (Finset.univ.filter (fun x : GaloisField 2 n => (x + a) ^ (2 * e) + x ^ (2 * e) = b ^ 2)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have htwo : (2 : GaloisField 2 n) = 0 := by
        simpa using (CharP.cast_eq_zero (GaloisField 2 n) 2)
      have hsq : ∀ u v : GaloisField 2 n, (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
        intro u v
        have h : (u + v) ^ 2 = u ^ 2 + 2 * (u * v) + v ^ 2 := by ring
        rw [h, htwo, zero_mul, add_zero]
      calc
        (x + a) ^ (2 * e) + x ^ (2 * e)
            = ((x + a) ^ e) ^ 2 + (x ^ e) ^ 2 := by rw [mul_comm, pow_mul, pow_mul]
        _ = ((x + a) ^ e + x ^ e) ^ 2 := (hsq _ _).symm
        _ = b ^ 2 := by rw [hx]
    exact (Finset.card_le_card hsub).trans (h2e a (b ^ 2) ha)
  · intro n e hn ⟨f, hf, hcase⟩
    refine ⟨f, hf, ?_⟩
    rcases hcase with hcyc | ⟨d', hinv, hcyc⟩
    · left
      simpa using cycEq_mul_two_pow (k := 1) hn hcyc
    · right
      refine ⟨2 ^ (n - 1) * d', ?_, cycEq_mul_two_pow (k := n - 1) hn hcyc⟩
      have hpow : 2 * e * (2 ^ (n - 1) * d') = 2 ^ n * (e * d') := by
        have h1 : 2 * 2 ^ (n - 1) = 2 ^ n := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
        calc
          2 * e * (2 ^ (n - 1) * d') = (2 * 2 ^ (n - 1)) * (e * d') := by ring
          _ = 2 ^ n * (e * d') := by rw [h1]
      rw [hpow, Nat.mul_mod, two_pow_mod_eq hn, hinv, ← Nat.mul_mod, one_mul]

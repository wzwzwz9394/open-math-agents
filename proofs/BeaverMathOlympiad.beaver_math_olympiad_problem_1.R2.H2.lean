-- Credit: @longvvy
import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_1_R2

/-!
# Block expansion rule for BMO 1 two-register substitutions

Iterating the left substitution `(p, q, s) ↦ (2p + q, q, s + 2p + q)` and
the right substitution `(p, q, s) ↦ (p, p + 4q, s - 2(p + 4q))` yields closed
linear invariants in `2^k` and `4^k` by direct induction on `k`.
-/

namespace BeaverBlockRule

private lemma left_iter (P : ℕ → ℕ → ℤ → Prop)
    (hL : ∀ p q s, P p q s → P (2 * p + q) q (s + (2 * (p : ℤ) + q)))
    (p q : ℕ) (s : ℤ) (h0 : P p q s) :
    ∀ k : ℕ, ∃ u : ℕ, ∃ t : ℤ,
      u + q = 2 ^ k * (p + q) ∧
      t + k * (q : ℤ) + 2 * p = s + 2 * u ∧
      P u q t
  | 0 => ⟨p, s, by simp, by ring, h0⟩
  | k + 1 => by
    obtain ⟨u, t, hu, ht, hp⟩ := left_iter P hL p q s h0 k
    refine ⟨2 * u + q, t + (2 * (u : ℤ) + q), ?_, ?_, hL u q t hp⟩
    · calc (2 * u + q) + q = 2 * (u + q) := by omega
        _ = 2 * (2 ^ k * (p + q)) := by rw [hu]
        _ = 2 ^ (k + 1) * (p + q) := by ring
    · push_cast
      linarith

private lemma right_iter (P : ℕ → ℕ → ℤ → Prop)
    (hR : ∀ p q s, P p q s → P p (p + 4 * q) (s - 2 * ((p : ℤ) + 4 * q)))
    (p q : ℕ) (s : ℤ) (h0 : P p q s) :
    ∀ k : ℕ, ∃ v : ℕ, ∃ t : ℤ,
      p + 3 * v = 4 ^ k * (p + 3 * q) ∧
      3 * t + 8 * v = 3 * s + 8 * q + 2 * (k : ℤ) * p ∧
      P p v t
  | 0 => ⟨q, s, by simp, by ring, h0⟩
  | k + 1 => by
    obtain ⟨v, t, hv, ht, hp⟩ := right_iter P hR p q s h0 k
    refine ⟨p + 4 * v, t - 2 * ((p : ℤ) + 4 * v), ?_, ?_, hR p v t hp⟩
    · calc p + 3 * (p + 4 * v) = 4 * (p + 3 * v) := by omega
        _ = 4 * (4 ^ k * (p + 3 * q)) := by rw [hv]
        _ = 4 ^ (k + 1) * (p + 3 * q) := by ring
    · push_cast
      linarith

end BeaverBlockRule

theorem OMA.solution :
    OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_1_R2.H2 := by
  intro P hL hR p q s u v t k _ h0 hbranch
  rcases hbranch with ⟨hu, hv, ht⟩ | ⟨hu, hv, ht⟩
  · obtain ⟨u', t', hu', ht', hp⟩ := BeaverBlockRule.left_iter P hL p q s h0 k
    have heq_u : u = u' := by omega
    have heq_t : t = t' := by linarith [congrArg (Nat.cast (R := ℤ)) heq_u]
    subst hv; subst heq_u; subst heq_t
    exact hp
  · obtain ⟨v', t', hv', ht', hp⟩ := BeaverBlockRule.right_iter P hR p q s h0 k
    have heq_v : v = v' := by omega
    have heq_t : t = t' := by linarith [congrArg (Nat.cast (R := ℤ)) heq_v]
    subst hu; subst heq_v; subst heq_t
    exact hp

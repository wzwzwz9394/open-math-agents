import OMAStatements.S_oeis_a269688
open PowerSeries

-- Problem: A269688: Number of length-n 0..6 arrays with no repeated value differing from the previous repeated value by plus or minus one modulo 6+1.
-- Upstream: formal-conjectures statements/oeis-a269688.lean:0 (declaration OMA.S_oeis_a269688.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Original argument by @agchua, retained for context. The shorter proof below
-- verifies the recurrence at all starting states instead of introducing G and T.
-- Proof idea (as for A269684): let V(m, p, v) count the admissible arrays of length m+1 that
-- start with v when p is the latest repeated value before them. Splitting off the second entry u
-- (Fin.consEquiv): V(m+1, p, v) = [compat p v] V(m, v, v) + Sum_{u != v} V(m, p, u). Every value
-- is compatible after exactly 5 previous repeated values. With F = Sum_v V(., none, v),
-- G = Sum_r V(., r, r) and T = Sum_r Sum_v V(., r, v) this gives F' = 6F + G, T' = 5G + 6T and
-- G' = T (a value is compatible with itself), so a(n+1) = F(n) satisfies
-- a(n+3) = 12a(n+2) - 31a(n+1) - 30a(n), with a(1), a(2), a(3) = 7, 49, 343. The closed form follows
-- by induction (6 and the roots of x^2 - 6x - 5 are the roots of the characteristic polynomial),
-- and the g.f. by comparing coefficients.

namespace P1A269688

open OMA.S_oeis_a269688

open Finset
abbrev D := Fin 7

-- Count suffixes, keeping only the most recent repeated digit and the last digit.
def W : ℕ → Option D → D → ℕ
  | 0,_,_ => 1
  | n+1,p,x => ∑ y : D,
    if x = y then (if compat (p.map Fin.val) x then W n (some x) y else 0)
    else W n p y

lemma count (n : ℕ) (p : Option D) (x : D) :
    (∑ t : Fin n → D, if ok (p.map Fin.val) (x.val :: List.ofFn fun i => (t i).val)
      then 1 else 0) = W n p x := by
  induction n generalizing p x with
  | zero => simp [W,ok]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => D).sum_comp,Fintype.sum_prod_type,W]
    refine sum_congr rfl fun y _ => ?_
    by_cases e : x = y
    · subst y
      cases h : compat (p.map Fin.val) x <;>
        simp [Fin.consEquiv,List.ofFn_succ,ok,h,← ih]
    · simp [Fin.consEquiv,List.ofFn_succ,ok,e,mt Fin.ext e,← ih]

def F (n : ℕ) := ∑ x : D, W n none x

lemma hAa (n : ℕ) : a (n+1) = F n := by
  rw [a,card_filter,← (Fin.consEquiv fun _ => D).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp [Fin.consEquiv,List.ofFn_succ,← count]

-- The same order-three recurrence holds in every state, so just check it at zero.
lemma base : ∀ p x, W 3 p x + 31*W 1 p x + 30*W 0 p x = 12*W 2 p x := by
  decide +kernel

lemma recur (n : ℕ) (p : Option D) (x : D) :
    W (n+3) p x + 31*W (n+1) p x + 30*W n p x = 12*W (n+2) p x := by
  induction n generalizing p x with
  | zero => exact base p x
  | succ n ih =>
    rw [W,W.eq_2 p x (n+1),W.eq_2 p x n,W.eq_2 p x (n+2),
      mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [ih]

lemma hrecF (m : ℕ) : F (m+3) + 31*F (m+1) + 30*F m = 12*F (m+2) := by
  unfold F
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun x _ => recur m none x

lemma hF0 : F 0 = 7 := by decide +kernel
lemma hF1 : F 1 = 49 := by decide +kernel
lemma hF2 : F 2 = 343 := by decide +kernel

end P1A269688

open OMA.S_oeis_a269688 P1A269688 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269688.main := by
  have hAa := hAa
  have hF0 := hF0
  have hF1 := hF1
  have hF2 := hF2
  have hrecF := hrecF
  generalize P1A269688.F = F at hAa hF0 hF1 hF2 hrecF
  refine ⟨?_, ?_⟩
  · ext (_|_|_|_|m) <;>
      simp [hAa,hF0,hF1,hF2,coeff_succ_X_mul,pow_succ,mul_sub,sub_mul,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)]
    all_goals try (norm_num; done)
    have h := congrArg (Nat.cast : ℕ → ℚ) (hrecF m)
    push_cast at h
    linear_combination h
  · have hsq : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ x, c x = (-7 * 2 ^ (1 + x) * 3 ^ x + (21 - 6 * Real.sqrt 14) * (3 - Real.sqrt 14) ^ x +
        3 * (3 + Real.sqrt 14) ^ x * (7 + 2 * Real.sqrt 14)) / 30 := ⟨_, fun _ => rfl⟩
    have trip : ∀ m, (F m : ℝ) = c (m + 1) ∧ (F (m + 1) : ℝ) = c (m + 2) ∧
        (F (m + 2) : ℝ) = c (m + 3) := by
      intro m
      induction m with
      | zero =>
        show (F 0 : ℝ) = c 1 ∧ (F 1 : ℝ) = c 2 ∧ (F 2 : ℝ) = c 3
        refine ⟨?_, ?_, ?_⟩
        · rw [hF0, hc 1]
          push_cast
          linear_combination ((-2 / 5)) * hsq
        · rw [hF1, hc 2]
          push_cast
          linear_combination ((-19 / 5)) * hsq
        · rw [hF2, hc 3]
          push_cast
          linear_combination ((-29) + (-2 / 5) * Real.sqrt 14 ^ 2) * hsq
      | succ k ih =>
        obtain ⟨i1, i2, i3⟩ := ih
        show (F (k + 1) : ℝ) = c (k + 2) ∧ (F (k + 2) : ℝ) = c (k + 3) ∧
          (F (k + 3) : ℝ) = c (k + 4)
        refine ⟨i2, i3, ?_⟩
        have hR : (F (k + 3) : ℝ) + 31 * F (k + 1) + 30 * F k = 12 * F (k + 2) := by
          exact_mod_cast hrecF k
        rw [hc (k + 1)] at i1
        rw [hc (k + 2)] at i2
        rw [hc (k + 3)] at i3
        rw [hc (k + 4)]
        linear_combination hR + 12 * i3 - 31 * i2 - 30 * i1 +
          (-((21 - 6 * Real.sqrt 14) * (3 - Real.sqrt 14) ^ (k + 1) * (-3 - Real.sqrt 14) +
            3 * (7 + 2 * Real.sqrt 14) * (3 + Real.sqrt 14) ^ (k + 1) * (Real.sqrt 14 - 3)) / 30) * hsq
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hAa m, (trip m).1, hc]

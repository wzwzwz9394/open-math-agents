import OMAStatements.S_oeis_a397347
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


-- Credit: @Volkopat (original proof)
-- Credit: @Carson1903 and @Cameron-Lyons (earlier shortenings)
-- Credit: @StarrySky123123 (simultaneous coefficient and residue induction)
-- Source: https://oeis.org/A397347 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/commit/e1b62f8f6e82e268ae4022e615d5e8766a0b9fe0

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a397347.main := by
  intro a hEq
  set B : PowerSeries ℚ := mk fun n => if n = 0 then 1 else if n = 1 then 1 else (2 * (n : ℚ) / (2 * (n : ℚ) ^ 2 - 1)) * (a n : ℚ)
  set L : PowerSeries ℚ := mk fun n => if n = 0 then 0 else (a n : ℚ) / (n : ℚ)
  have hderiv : derivative ℚ B = B * derivative ℚ L := by
    have hSub : HasSubst L := HasSubst.of_constantCoeff_zero (show constantCoeff L = 0 by rw [← coeff_zero_eq_constantCoeff]; simp [L])
    conv_lhs => rw [hEq]
    rw [derivative_subst hSub, derivative_exp, ← hEq]
  have hdL : ∀ m : ℕ, coeff m (derivative ℚ L) = (a (m + 1) : ℚ) := fun m => by
    rw [coeff_derivative]; simp only [L, coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    push_cast; field_simp
  have ha1 : a 1 = 1 := by
    have hc := congrArg (coeff 0) hderiv
    rw [coeff_derivative, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hdL 0] at hc
    simp only [B, coeff_mk] at hc; norm_num at hc; exact_mod_cast hc.symm
  -- Differentiation has made the logarithmic coefficients integral.
  -- Keep the remaining quotient as a witness attached to the same induction.
  have aux (n : ℕ) : 1 ≤ n →
      (a n : ZMod 4) = (if n % 4 = 1 then 1 else 3) ∧
      (2 ≤ n → ∃ v : ℤ, coeff n B = 2*(n : ℚ)*v ∧
        ((v : ZMod 4) = 1 ∨ (v : ZMod 4) = 3)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases n with _ | _ | r
      · omega
      · simp [ha1]
      have mid (d : ℕ) (hd : d ≤ r) :
          ∃ w : ℤ, (∑ j ∈ Finset.range d, coeff (j+2) B * (a (r-j) : ℚ)) = (w : ℚ) ∧
            (w : ZMod 4) = (d : ZMod 4)*(d+3) := by
        induction d with
        | zero => exact ⟨0,by simp⟩
        | succ d prev =>
          obtain ⟨w,hw,hw'⟩ := prev (by omega)
          obtain ⟨v,hv,hv'⟩ := (ih (d+2) (by omega) (by omega)).2 (by omega)
          refine ⟨w + 2*((d:ℤ)+2)*v*a (r-d), ?_, ?_⟩
          · rw [Finset.sum_range_succ,hw,hv]
            push_cast
            rfl
          · push_cast
            rw [hw',(ih (r-d) (by omega) (by omega)).1]
            rcases hv' with h|h <;> rw [h] <;> split_ifs <;>
              generalize (d : ZMod 4) = x <;> revert x <;> decide
      obtain ⟨w,hw,hw'⟩ := mid r le_rfl
      have hc := congrArg (coeff (r+1)) hderiv
      rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y => coeff x B * coeff y (derivative ℚ L))] at hc
      simp_rw [hdL] at hc
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hc
      have hB0 : coeff 0 B = 1 := by simp [B]
      have hB1 : coeff 1 B = 1 := by simp [B]
      rw [hB0,hB1,one_mul,one_mul,Nat.sub_zero,Nat.add_sub_cancel] at hc
      have hmid : (∑ j ∈ Finset.range r, coeff (j+1+1) B *
          (a (r+1-(j+1+1)+1) : ℚ)) = (w : ℚ) := by
        rw [← hw]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [show r+1-(j+1+1)+1=r-j by omega]
      rw [hmid] at hc
      let v := a (r+1)+w
      let n := r+2
      have hb : (2*(n:ℚ)^2-1)*coeff n B = 2*(n:ℚ)*(a n:ℚ) := by
        have hne : 2*(n:ℚ)^2-1 ≠ 0 := by dsimp [n]; push_cast; nlinarith [Nat.cast_nonneg (α:=ℚ) r]
        rw [show coeff n B = 2*(n:ℚ)/(2*(n:ℚ)^2-1)*(a n:ℚ) from by
          dsimp only [B]; rw [coeff_mk,if_neg (by omega),if_neg (by omega)]]
        field_simp
      have hc' : coeff n B * (n:ℚ) = (a n:ℚ) + v := by
        dsimp [v,n]; push_cast at hc ⊢; linear_combination hc
      have hv : coeff n B = 2*(n:ℚ)*(v:ℚ) := by
        linear_combination 2*(n:ℚ)*hc' - hb
      have ha : a n = (2*(n:ℤ)^2-1)*v := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [hv] at hc'
        linear_combination -hc'
      have hm : (v : ZMod 4) = (if (r+2)%4=3 then 3 else 1) := by
        rw [show v=a (r+1)+w from rfl, Int.cast_add, hw', (ih (r+1) (by omega) (by omega)).1,
          show (r+1)%4=(r%4+1)%4 by omega, show (r+2)%4=(r%4+2)%4 by omega,
          ← ZMod.natCast_mod r]
        have he : r%4 < 4 := by omega
        generalize r%4 = x at he ⊢
        interval_cases x <;> decide
      refine ⟨?_, fun _ => ⟨v,hv, by rw [hm]; split_ifs <;> simp⟩⟩
      change (a n : ZMod 4) = if n%4=1 then 1 else 3
      change (v : ZMod 4) = (if n%4=3 then 3 else 1) at hm
      rw [ha, Int.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_pow,
        Int.cast_natCast, hm, ← ZMod.natCast_mod n]
      have ht : n%4 < 4 := by omega
      generalize n%4=x at ht ⊢
      interval_cases x <;> decide
  intro n hn
  have h4 := (aux n hn).1
  split_ifs at h4 ⊢ <;> have h := congrArg (fun x : ZMod 4 => (x.val : ℤ)) h4 <;>
    rw [ZMod.val_intCast] at h <;> exact h.trans (by decide)

import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @damred
-- The same finite binomial convolution, at -1 and -2, gives inversion
-- and the rescaling identity respectively.
namespace OMA.LaguerreChange
open Finset

noncomputable def tr (N : ℕ) (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Icc j N, (k.choose j : ℝ) * c k

private lemma kernel_sum (k n : ℕ) (h : k ≤ n) (x : ℝ) :
    (∑ m ∈ Icc k n, (n.choose m : ℝ) * m.choose k * x ^ m) =
      (n.choose k : ℝ) * x ^ k * (x + 1) ^ (n - k) := by
  have intv : Icc k n = Ico k (n + 1) := by ext; simp
  rw [intv, sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega,
    add_pow, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have eq := congrArg (fun z : ℕ => (z : ℝ))
    (Nat.choose_mul (n := n) (k := k + j) (s := k) (by omega))
  simp only [Nat.cast_mul, Nat.add_sub_cancel_left] at eq
  rw [eq, pow_add, one_pow]
  ring

private lemma translate (N k : ℕ) (x : ℝ) (c : ℕ → ℝ) :
    tr N (fun m => x ^ m * tr N c m) k =
      ∑ n ∈ Icc k N, ((n.choose k : ℝ) * x ^ k * (x + 1) ^ (n - k)) * c n := by
  unfold tr
  simp only [mul_sum]
  rw [sum_comm' (s' := fun n => Icc k n) (t' := Icc k N)
    (by intro m n; simp only [mem_Icc]; omega)]
  refine sum_congr rfl fun n hn => ?_
  rw [← kernel_sum k n (mem_Icc.mp hn).1, sum_mul]
  exact sum_congr rfl fun m _ => by ring

private lemma invert (N k : ℕ) (hk : k ≤ N) (c : ℕ → ℝ) :
    tr N (fun m => (-1) ^ m * tr N c m) k = (-1) ^ k * c k := by
  rw [translate, sum_eq_single_of_mem k (mem_Icc.mpr ⟨le_rfl, hk⟩)]
  · simp
  · intro n hn hne
    have hpos : n - k ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    simp [zero_pow hpos]

private lemma dual (N k : ℕ) (c : ℕ → ℝ) :
    tr N (fun m => (-2) ^ m * tr N c m) k =
      2 ^ k * tr N (fun n => (-1) ^ n * c n) k := by
  rw [translate, tr, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hkn := (mem_Icc.mp hn).1
  have he : (-1 : ℝ) ^ n = (-1) ^ k * (-1) ^ (n-k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, he,
      show (-2 : ℝ) = 2 * (-1) by norm_num, mul_pow]
  ring

noncomputable def L (k : ℕ) (u : ℝ) :=
  ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * u ^ j / (j.factorial : ℝ)

noncomputable def coeff (N : ℕ) (c : ℕ → ℝ) (m : ℕ) :=
  (-1 : ℝ) ^ m / (m.factorial : ℝ) * tr N c m

private lemma expansion (N : ℕ) (c : ℕ → ℝ) (u : ℝ) :
    (∑ k ∈ range (N + 1), c k * L k u) =
      ∑ m ∈ range (N + 1), coeff N c m * u ^ m := by
  simp only [L, mul_sum]
  rw [sum_comm' (s' := fun m => Icc m N) (t' := range (N + 1))
    (by intro k m; simp only [mem_Icc, mem_range]; omega)]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff, tr, mul_sum, sum_mul]
  exact sum_congr rfl fun k _ => by ring

private lemma clear_fac (N : ℕ) (c : ℕ → ℝ) (m : ℕ) :
    coeff N c m * (m.factorial : ℝ) = (-1) ^ m * tr N c m := by
  have hn : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [coeff]
  field_simp

end OMA.LaguerreChange

open Finset OMA.LaguerreChange

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro N c p
  refine ⟨?_, fun u => (expansion N c u).symm, ?_⟩
  · intro k hk
    rw [← invert N k (Nat.le_of_lt_succ (mem_range.mp hk)) c]
    rw [tr]
    refine sum_congr rfl fun m _ => ?_
    change _ * coeff N c m = _
    rw [← clear_fac N c m]
    ring
  · intro u
    have e (m : ℕ) : p m * (m.factorial : ℝ) * 2 ^ m = (-2) ^ m * tr N c m := by
      change coeff N c m * _ * _ = _
      rw [clear_fac, show (-2 : ℝ) = -1 * 2 by norm_num, mul_pow]
      ring
    change (∑ m ∈ range (N+1), p m * (m.factorial : ℝ) * 2 ^ m * L m (u/2)) =
      ∑ k ∈ range (N+1), (-1 : ℝ) ^ k * c k * L k u
    simp only [e]
    rw [expansion N (fun m => (-2) ^ m * tr N c m) (u / 2),
        expansion N (fun n => (-1) ^ n * c n) u]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff, dual, coeff, div_pow]
    have hn : (2 : ℝ) ^ j ≠ 0 := by exact pow_ne_zero _ (by norm_num)
    field_simp


import OMAStatements.S_oeis_a284540
-- Adapted from the grid proof at https://github.com/lefttosolve2/open-math-agents/blob/c5e9cf8cdf7de743eff47baead24d34de784d2d9/proofs/oeis-a284540.lean


/-!
The front advances with period 4. Inside it a three-row strip stays
filled, since live cells with three or four live neighbors survive.
-/

namespace Axis284540

open OMA.S_oeis_a284540 PowerSeries

/-- One step of the rule on a whole grid stored as one number, on every bit at once. -/
def step (c a b n s : ℕ) : ℕ :=
  c ^^^ ((c &&& (a ||| b ||| n ||| s)) ^^^ ((a ^^^ b ^^^ n ^^^ s) ||| (a &&& b &&& n &&& s)))

/-- Cell (x, y) of stage t is bit x + 256 y + 32896. -/
def G : ℕ → ℕ
  | 0 => 2 ^ 32896
  | t + 1 => step (G t) (G t >>> 1) (G t <<< 1) (G t >>> 256) (G t <<< 256)

theorem next (t : ℕ) (x y : ℤ) : cell 974 (t + 1) x y = (974 : ℕ).testBit ((cell 974 t x y).toNat +
    2 * ((cell 974 t (x + 1) y).toNat + (cell 974 t (x - 1) y).toNat + (cell 974 t x (y + 1)).toNat +
      (cell 974 t x (y - 1)).toNat)) := rfl

theorem G_eq (t : ℕ) (x y : ℤ) (h : x.natAbs + y.natAbs + t < 100) :
    cell 974 t x y = (G t).testBit (x + 256 * y + 32896).toNat := by
  induction t generalizing x y with
  | zero =>
    simp only [cell, G, Nat.testBit_two_pow, decide_eq_decide]
    omega
  | succ t ih =>
    rw [next]
    simp (disch := omega) only [ih]
    set m := (x + 256*y + 32896).toNat
    rw [show (x+1+256*y+32896).toNat=1+m by omega, show (x-1+256*y+32896).toNat=m-1 by omega,
      show (x+256*(y+1)+32896).toNat=256+m by omega, show (x+256*(y-1)+32896).toNat=m-256 by omega]
    all_goals
      simp only [G,step,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,
        Nat.testBit_shiftRight,Nat.testBit_shiftLeft,show m ≥ 1 by omega,show m ≥ 256 by omega,decide_true,Bool.true_and]
      generalize (G t).testBit m = c, (G t).testBit (1+m) = a, (G t).testBit (m-1) = b,
        (G t).testBit (256+m) = n, (G t).testBit (m-256) = s
      revert c a b n s
      decide

theorem outside (t : ℕ) (x y : ℤ) (h : t < x + y.natAbs) : cell 974 t x y = false := by
  induction t generalizing x y with
  | zero => simp [cell]; omega
  | succ t ih =>
    simp (disch := omega) only [next,ih]
    rfl

theorem sym (t : ℕ) (x y : ℤ) : cell 974 t (-x) y = cell 974 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    simp only [next,show -x+1=-(x-1) by ring,show -x-1=-(x+1) by ring,ih]
    congr 1
    ring

theorem cone (t : ℕ) (ht : 8 ≤ t) (x y : ℤ) (h : t + y.natAbs ≤ x + 7) :
    cell 974 (t + 4) (x + 4) y = cell 974 t x y := by
  induction t, ht using Nat.le_induction generalizing x y with
  | base =>
    by_cases o : (8 : ℤ) < x + y.natAbs
    · rw [outside _ _ _ (by omega), outside _ _ _ (by omega)]
    rw [G_eq _ _ _ (by omega), G_eq _ _ _ (by omega)]
    have := (by decide +kernel : ∀ x ∈ Finset.Icc (1 : ℤ) 8, ∀ y ∈ Finset.Icc (-3 : ℤ) 3, 8 + y.natAbs ≤ x + 7 →
      (G 12).testBit (x + 4 + 256 * y + 32896).toNat = (G 8).testBit (x + 256 * y + 32896).toNat)
    exact this x (by simp; omega) y (by simp; omega) (by omega)
  | succ t ht ih =>
    rw [show t + 1 + 4 = t + 4 + 1 by omega]
    generalize t + 4 = u at ih ⊢
    simp only [next, show x + 4 + 1 = x + 1 + 4 by ring, show x + 4 - 1 = x - 1 + 4 by ring]
    simp (disch := omega) only [ih]

theorem fill (t : ℕ) (ht : 8 ≤ t) (x y : ℤ) (hy : y.natAbs ≤ 1)
    (h : x.natAbs + 6 ≤ t+y.natAbs ∨ x.natAbs ≤ 3) : cell 974 t x y = true := by
  induction t using Nat.strong_induction_on generalizing x y with | _ t ih
  by_cases l : t < 12
  · rw [G_eq _ _ _ (by omega)]
    exact (by decide +kernel : ∀ t ∈ Finset.Ico (8 : ℕ) 12, ∀ x ∈ Finset.Icc (-12 : ℤ) 12,
      ∀ y ∈ Finset.Icc (-1 : ℤ) 1, x.natAbs+6≤t+y.natAbs ∨ x.natAbs≤3 →
        (G t).testBit (x + 256*y + 32896).toNat = true)
      t (by simp; omega) x (by simp; omega) y (by simp; omega) h
  by_cases k : x.natAbs+8 ≤ t+y.natAbs
  · obtain ⟨s,rfl⟩ : ∃ s, t = s+1 := ⟨t-1,by omega⟩
    have q := ih s (by omega) (by omega)
    have : -1 ≤ y := by omega
    have : y ≤ 1 := by omega
    interval_cases y <;> simp (disch := omega) only [next,q]
    · cases cell 974 s x (-1 - 1) <;> rfl
    · rfl
    · cases cell 974 s x (1 + 1) <;> rfl
  have u : cell 974 t x y = cell 974 t x.natAbs y := by
    rcases x.natAbs_eq with e | e
    · rw [← e]
    · conv_lhs => rw [e,sym]
  obtain ⟨s,rfl⟩ : ∃ s, t = s+4 := ⟨t-4,by omega⟩
  rw [u,show (x.natAbs:ℤ) = (x.natAbs:ℤ)-4+4 by ring,cone _ (by omega) _ _ (by omega)]
  exact ih s (by omega) (by omega) _ _ hy (by omega)

theorem move (t : ℕ) (ht : 4 ≤ t) (x : ℤ) (hx : 0 ≤ x) (h : x ≤ t) :
    cell 974 (t+4) (x+4) 0 = cell 974 t x 0 := by
  by_cases l : t < 8
  · rw [G_eq _ _ _ (by omega),G_eq _ _ _ (by omega)]
    exact (by decide +kernel : ∀ t ∈ Finset.Ico (4 : ℕ) 8, ∀ x ∈ Finset.Icc (0 : ℤ) 7, x≤t →
      (G (t+4)).testBit (x+4+256*0+32896).toNat = (G t).testBit (x+256*0+32896).toNat)
      t (by simp; omega) x (by simp; omega) h
  by_cases k : x+6≤t
  · simp (disch := omega) only [fill]
  exact cone _ (by omega) _ _ (by omega)

theorem rev (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), if cell 974 n k 0 then (10 : ℤ) ^ k else 0 :=
  (Finset.sum_range_reflect _ _).symm.trans <| Finset.sum_congr rfl fun k hk => by
    have := Finset.mem_range.1 hk
    rw [show n - (n + 1 - 1 - k) = k by omega, show ((n + 1 - 1 - k : ℕ) : ℤ) - n = -k by omega, sym]

/-- The digit sum computed on the grid. -/
def d (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), if (G n).testBit (k + 32896) then (10 : ℤ) ^ k else 0

theorem a_eq (n : ℕ) (h : n < 50) : a n = d n := by
  rw [rev, d]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [G_eq _ _ _ (by omega)]
  rfl

theorem inc (n : ℕ) (hn : 4 ≤ n) : a (n+4) = 1111+10000*a n := by
  rw [rev,rev,show n+4+1=4+(n+1) by omega,Finset.sum_range_add,Finset.mul_sum]
  congr 1
  · simp (disch := omega) [Finset.sum_range_succ,fill]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [Nat.cast_add,add_comm ((4:ℕ):ℤ),Nat.cast_ofNat,move n hn _ (by omega) (by omega),pow_add]
    split <;> ring

theorem rec (m : ℕ) : a (m + 9) = a (m + 8) + 10000 * a (m + 5) - 10000 * a (m + 4) := by
  have i := inc (m+4) (by omega)
  have j := inc (m+5) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

end Axis284540

open Axis284540 OMA.S_oeis_a284540 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a284540.main := by
  refine And.symm ⟨?_, ?_⟩
  · intro n h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact_mod_cast rec m
  · ring_nf
    ext n
    simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_mul_X_pow',
      coeff_X_pow,coeff_X,coeff_mk,coeff_one]
    by_cases h : n < 9
    · obtain ⟨v, hv⟩ : ∃ v, v = d := ⟨d, rfl⟩
      interval_cases n <;> norm_num [a_eq, ← hv] <;> norm_cast <;> rw [hv] <;> decide +kernel
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
      have := congrArg (Int.cast : ℤ → ℚ) (rec m)
      push_cast at this
      simp [this]; ring

import OMAStatements.S_oeis_a283604
-- Adapted from the grid proof at https://github.com/lefttosolve2/open-math-agents/blob/c5e9cf8cdf7de743eff47baead24d34de784d2d9/proofs/oeis-a283604.lean


/-!
The front advances with period 2. Inside it a three-row strip stays
filled, since live cells with three or four live neighbors survive.
-/

namespace Axis283604

open OMA.S_oeis_a283604 PowerSeries

/-- One step of the rule on a whole grid stored as one number, on every bit at once. -/
def step (c a b n s : ℕ) : ℕ :=
  ((a &&& b &&& n &&& s) ^^^ (c ||| a ||| b ||| n ||| s)) ^^^ ((c ^^^ (a ^^^ b ^^^ n ^^^ s)) &&& (a &&& b ||| n &&& s ||| (a ||| b) &&& (n ||| s)))

/-- Cell (x, y) of stage t is bit x + 256 y + 32896. -/
def G : ℕ → ℕ
  | 0 => 2 ^ 32896
  | t + 1 => step (G t) (G t >>> 1) (G t <<< 1) (G t >>> 256) (G t <<< 256)

theorem next (t : ℕ) (x y : ℤ) : cell 670 (t + 1) x y = (670 : ℕ).testBit ((cell 670 t x y).toNat +
    2 * ((cell 670 t (x + 1) y).toNat + (cell 670 t (x - 1) y).toNat + (cell 670 t x (y + 1)).toNat +
      (cell 670 t x (y - 1)).toNat)) := rfl

theorem G_eq (t : ℕ) (x y : ℤ) (h : x.natAbs + y.natAbs + t < 100) :
    cell 670 t x y = (G t).testBit (x + 256 * y + 32896).toNat := by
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

theorem outside (t : ℕ) (x y : ℤ) (h : t < x + y.natAbs) : cell 670 t x y = false := by
  induction t generalizing x y with
  | zero => simp [cell]; omega
  | succ t ih =>
    simp (disch := omega) only [next,ih]
    rfl

theorem sym (t : ℕ) (x y : ℤ) : cell 670 t (-x) y = cell 670 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    simp only [next,show -x+1=-(x-1) by ring,show -x-1=-(x+1) by ring,ih]
    congr 1
    ring

theorem cone (t : ℕ) (ht : 9 ≤ t) (x y : ℤ) (h : t + y.natAbs ≤ x + 7) :
    cell 670 (t + 2) (x + 2) y = cell 670 t x y := by
  induction t, ht using Nat.le_induction generalizing x y with
  | base =>
    by_cases o : (9 : ℤ) < x + y.natAbs
    · rw [outside _ _ _ (by omega), outside _ _ _ (by omega)]
    rw [G_eq _ _ _ (by omega), G_eq _ _ _ (by omega)]
    have := (by decide +kernel : ∀ x ∈ Finset.Icc (2 : ℤ) 9, ∀ y ∈ Finset.Icc (-3 : ℤ) 3, 9 + y.natAbs ≤ x + 7 →
      (G 11).testBit (x + 2 + 256 * y + 32896).toNat = (G 9).testBit (x + 256 * y + 32896).toNat)
    exact this x (by simp; omega) y (by simp; omega) (by omega)
  | succ t ht ih =>
    rw [show t + 1 + 2 = t + 2 + 1 by omega]
    generalize t + 2 = u at ih ⊢
    simp only [next, show x + 2 + 1 = x + 1 + 2 by ring, show x + 2 - 1 = x - 1 + 2 by ring]
    simp (disch := omega) only [ih]

theorem fill (t : ℕ) (ht : 15 ≤ t) (x y : ℤ) (hy : y.natAbs ≤ 1)
    (h : x.natAbs + 5 ≤ t) : cell 670 t x y = true := by
  induction t using Nat.strong_induction_on generalizing x y with | _ t ih
  by_cases l : t < 17
  · rw [G_eq _ _ _ (by omega)]
    exact (by decide +kernel : ∀ t ∈ Finset.Ico (15 : ℕ) 17, ∀ x ∈ Finset.Icc (-12 : ℤ) 12,
      ∀ y ∈ Finset.Icc (-1 : ℤ) 1, x.natAbs+5≤t →
        (G t).testBit (x + 256*y + 32896).toNat = true)
      t (by simp; omega) x (by simp; omega) y (by simp; omega) h
  by_cases k : x.natAbs+7 ≤ t
  · obtain ⟨s,rfl⟩ : ∃ s, t = s+1 := ⟨t-1,by omega⟩
    have q := ih s (by omega) (by omega)
    have : -1 ≤ y := by omega
    have : y ≤ 1 := by omega
    interval_cases y <;> simp (disch := omega) only [next,q]
    · cases cell 670 s x (-1 - 1) <;> rfl
    · rfl
    · cases cell 670 s x (1 + 1) <;> rfl
  have u : cell 670 t x y = cell 670 t x.natAbs y := by
    rcases x.natAbs_eq with e | e
    · rw [← e]
    · conv_lhs => rw [e,sym]
  obtain ⟨s,rfl⟩ : ∃ s, t = s+2 := ⟨t-2,by omega⟩
  rw [u,show (x.natAbs:ℤ) = (x.natAbs:ℤ)-2+2 by ring,cone _ (by omega) _ _ (by omega)]
  exact ih s (by omega) (by omega) _ _ hy (by omega)

theorem move (t : ℕ) (ht : 15 ≤ t) (x : ℤ) (hx : 0 ≤ x) :
    cell 670 (t+2) (x+2) 0 = cell 670 t x 0 := by
  by_cases h : t≤x+7
  · exact cone _ (by omega) _ _ (by omega)
  · simp (disch := omega) only [fill]

theorem rev (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), if cell 670 n k 0 then (10 : ℤ) ^ k else 0 :=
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

theorem inc (n : ℕ) (hn : 15 ≤ n) : a (n+2) = 11+100*a n := by
  rw [rev,rev,show n+2+1=2+(n+1) by omega,Finset.sum_range_add,Finset.mul_sum]
  congr 1
  · simp (disch := omega) [Finset.sum_range_succ,fill]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_add,add_comm ((2:ℕ):ℤ),Nat.cast_ofNat,move n hn _ (by omega),pow_add]
    split <;> ring

theorem rec (m : ℕ) : a (m + 18) = a (m + 17) + 100 * a (m + 16) - 100 * a (m + 15) := by
  have i := inc (m+15) (by omega)
  have j := inc (m+16) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

end Axis283604

open Axis283604 OMA.S_oeis_a283604 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a283604.main := by
  refine ⟨?_, ?_⟩
  · intro n h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact_mod_cast rec m
  · ring_nf
    ext n
    simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_mul_X_pow',
      coeff_X_pow,coeff_X,coeff_mk,coeff_one]
    by_cases h : n < 18
    · obtain ⟨v, hv⟩ : ∃ v, v = d := ⟨d, rfl⟩
      interval_cases n <;> norm_num [a_eq, ← hv] <;> norm_cast <;> rw [hv] <;> decide +kernel
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
      have := congrArg (Int.cast : ℤ → ℚ) (rec m)
      push_cast at this
      simp [this]; ring

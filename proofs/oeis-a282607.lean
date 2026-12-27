import OMAStatements.S_oeis_a282607
-- Adapted from the grid proof at https://github.com/lefttosolve2/open-math-agents/blob/c5e9cf8cdf7de743eff47baead24d34de784d2d9/proofs/oeis-a282607.lean


/-!
A282607: the x-axis of Rule 489. The region behind the moving front repeats every 8 stages, moved by 8
(cone), and the strip |y| ≤ 2 left behind it repeats every 2 stages, whatever happens above it (still). Both
start from finite checks on whole grids stored as numbers, so no pattern is tabulated. The recurrence
follows by induction from its first values, and the generating function from the recurrence.

It replaces a longer proof of the same statement in this repository. Apache License 2.0.
-/

namespace Axis282607

open OMA.S_oeis_a282607 PowerSeries

/-- The background: far from the origin all cells agree. -/
def bg (t : ℕ) : Bool := decide (t % 2 = 1)

/-- One step of the rule on a whole grid stored as one number, on every bit at once. A bit tells
whether the cell differs from the background. -/
def step (t c a b n s : ℕ) : ℕ :=
  if t % 2 = 0 then (a ||| b ||| n ||| s) ^^^ ((c ^^^ (a &&& b &&& n &&& s)) ||| ((a ^^^ b ^^^ n ^^^ s) &&& (a &&& b ||| n &&& s ||| (a ||| b) &&& (n ||| s))))
  else ((a &&& b &&& n &&& s) ^^^ (c ||| a ||| b ||| n ||| s)) ^^^ (c &&& (a &&& b ||| n &&& s ||| (a ||| b) &&& (n ||| s)))

/-- Cell (x, y) of stage t is bit x + 256 y + 32896. -/
def G : ℕ → ℕ
  | 0 => 2 ^ 32896
  | t + 1 => step t (G t) (G t >>> 1) (G t <<< 1) (G t >>> 256) (G t <<< 256)

theorem next (t : ℕ) (x y : ℤ) : cell 489 (t + 1) x y = (489 : ℕ).testBit ((cell 489 t x y).toNat +
    2 * ((cell 489 t (x + 1) y).toNat + (cell 489 t (x - 1) y).toNat + (cell 489 t x (y + 1)).toNat +
      (cell 489 t x (y - 1)).toNat)) := rfl

def g (t k : ℕ) : Bool := (G t).testBit k ^^ bg t

theorem G_eq (t : ℕ) (x y : ℤ) (h : x.natAbs + y.natAbs + t < 100) :
    cell 489 t x y = g t (x + 256 * y + 32896).toNat := by
  induction t generalizing x y with
  | zero =>
    simp only [cell, g, G, show bg 0 = false from rfl, Bool.xor_false, Nat.testBit_two_pow, decide_eq_decide]
    omega
  | succ t ih =>
    rw [next]
    simp (disch := omega) only [ih]
    set m := (x + 256*y + 32896).toNat
    rw [show (x+1+256*y+32896).toNat=1+m by omega, show (x-1+256*y+32896).toNat=m-1 by omega,
      show (x+256*(y+1)+32896).toNat=256+m by omega, show (x+256*(y-1)+32896).toNat=m-256 by omega]
    obtain ⟨z, u, v⟩ | ⟨z, u, v⟩ : (t % 2 = 0 ∧ bg t = false ∧ bg (t + 1) = true) ∨ (¬(t % 2 = 0) ∧ bg t = true ∧ bg (t + 1) = false) := by
      simp [bg]
      omega
    all_goals
      simp only [g,z,u,v,reduceIte,G,step,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,
        Nat.testBit_shiftRight,Nat.testBit_shiftLeft,show m ≥ 1 by omega,show m ≥ 256 by omega,decide_true,Bool.true_and]
      generalize (G t).testBit m = c, (G t).testBit (1+m) = a, (G t).testBit (m-1) = b,
        (G t).testBit (256+m) = n, (G t).testBit (m-256) = s
      revert c a b n s
      decide

theorem outside (t : ℕ) (x y : ℤ) (h : t < x + y.natAbs) : cell 489 t x y = bg t := by
  induction t generalizing x y with
  | zero => simp [cell, bg]; omega
  | succ t ih =>
    simp (disch := omega) only [next,ih]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [bg, h, Nat.add_mod]; decide

theorem sym (t : ℕ) (x y : ℤ) : cell 489 t x y = cell 489 t y x ∧ cell 489 t (-x) y = cell 489 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    constructor
    · rw [next, next, (ih x y).1, (ih (x + 1) y).1, (ih (x - 1) y).1, (ih x (y + 1)).1, (ih x (y - 1)).1]
      congr 1
      ring
    · simp only [next, show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring, fun x y => (ih x y).2]
      congr 1
      ring

theorem quad (t : ℕ) (x y : ℤ) : cell 489 t x y = cell 489 t x.natAbs y.natAbs := by
  have f (x y : ℤ) : cell 489 t x y = cell 489 t x.natAbs y := by
    rcases x.natAbs_eq with h | h
    · rw [← h]
    · conv_lhs => rw [h, (sym _ _ _).2]
  rw [f, (sym _ _ _).1, f, (sym _ _ _).1]

/-- The edge region repeats after 8 stages, moved by 8: it determines its own next stage. -/
theorem cone (t : ℕ) (ht : 20 ≤ t) (x y : ℤ) (h : t + y.natAbs ≤ x + 19) :
    cell 489 (t + 8) (x + 8) y = cell 489 t x y := by
  induction t, ht using Nat.le_induction generalizing x y with
  | base =>
    by_cases o : (20 : ℤ) < x + y.natAbs
    · rw [outside _ _ _ (by omega), outside _ _ _ (by omega)]
      rfl
    rw [G_eq _ _ _ (by omega), G_eq _ _ _ (by omega)]
    have := (by decide +kernel : ∀ x ∈ Finset.Icc (1 : ℤ) 20, ∀ y ∈ Finset.Icc (-9 : ℤ) 9, 20 + y.natAbs ≤ x + 19 →
      g 28 (x + 8 + 256 * y + 32896).toNat = g 20 (x + 256 * y + 32896).toNat)
    exact this x (by simp; omega) y (by simp; omega) (by omega)
  | succ t ht ih =>
    rw [show t + 1 + 8 = t + 8 + 1 by omega]
    generalize t + 8 = u at ih ⊢
    simp only [next, show x + 8 + 1 = x + 1 + 8 by ring, show x + 8 - 1 = x - 1 + 8 by ring]
    simp (disch := omega) only [ih]

/-- Behind the edge the strip y ≤ 2 no longer changes, and row 2 does not see the row above it. -/
abbrev fence (f : ℕ → ℤ → ℤ → Bool) (t : ℕ) (x : ℤ) :=
  2 < x → ∀ u : Bool, (489 : ℕ).testBit ((f t x 2).toNat+2*((f t (x+1) 2).toNat+
    (f t (x-1) 2).toNat+u.toNat+(f t x (2-1)).toNat)) = f (t+1) x 2

def grid (t : ℕ) (x y : ℤ) := g t (x+256*y+32896).toNat

theorem still (t : ℕ) (ht : 20 ≤ t) (x : ℤ) (hx : 0 ≤ x) (hk : x + 12 ≤ t) :
    (∀ y : ℤ, 0 ≤ y → y ≤ 2 → cell 489 (t + 2) x y = cell 489 t x y) ∧ fence (cell 489) t x := by
  induction t using Nat.strong_induction_on generalizing x with | _ t ih
  by_cases l : t < 28
  · have h := (by decide +kernel : ∀ t ∈ Finset.Ico (20 : ℕ) 28, ∀ x ∈ Finset.Icc (0 : ℤ) 15, x+12 ≤ t →
      (∀ y ∈ Finset.Icc (0 : ℤ) 2,grid (t+2) x y = grid t x y) ∧ fence grid t x)
      t (by simp; omega) x (by simp; omega) hk
    refine ⟨fun y h0 h1 => ?_,fun g u => ?_⟩
    · rw [G_eq _ _ _ (by omega),G_eq _ _ _ (by omega)]
      exact h.1 y (by simp; omega)
    · simp (disch := omega) only [G_eq]
      exact h.2 g u
  by_cases k : x + 15 ≤ t
  · have q (s : ℕ) (hs : s < t) (h : 20 ≤ s) (z y : ℤ) (h0 : -1 ≤ y) (h1 : y ≤ 2) (h2 : -1 ≤ z) (h3 : z + 12 ≤ s) :
        cell 489 (s + 2) z y = cell 489 s z y := by
      rw [quad, quad s]
      exact (ih s hs h _ (by omega) (by omega)).1 _ (by omega) (by omega)
    constructor
    · intro y h0 h1
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      push_cast at k
      have q := q s (by omega) (by omega)
      rw [add_right_comm]
      generalize e : cell 489 (s + 1) x y = r
      rw [next]
      simp (disch := omega) only [q]
      rcases h1.eq_or_lt with rfl | h1
      · by_cases g : 2 < x
        · exact ((ih s (by omega) (by omega) x hx (by omega)).2 g _).trans e
        · rw [(sym (s + 2) x _).1, q (2 + 1) x (by omega) (by omega) (by omega) (by omega), (sym s (2 + 1) x).1, ← e, next]
      · rw [q x (y + 1) (by omega) (by omega) (by omega) (by omega), ← e, next]
    · intro g u
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
      push_cast at k
      have q := q s (by omega) (by omega)
      have i := (ih s (by omega) (by omega) x hx (by omega)).2 g
      rw [next (s+2)]
      simp (disch := omega) only [q,i]
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 8 := ⟨t - 8, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, x = z + 8 := ⟨x - 8, by ring⟩
    obtain ⟨i, j⟩ := ih s (by omega) (by omega) z (by omega) (by push_cast at hk; omega)
    push_cast at hk k
    refine ⟨fun y h0 h1 => ?_, fun _ => ?_⟩
    · rw [add_right_comm, cone _ (by omega) _ _ (by omega), cone _ (by omega) _ _ (by omega), i y h0 h1]
    · rw [add_right_comm s,add_right_comm z,add_sub_right_comm]
      simp (disch := omega) only [cone]
      exact j (by omega)

/-- The digit sum computed on the grid. -/
def d (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), if g n (k + 32896) then (10 : ℤ) ^ (n - k) else 0

theorem a_eq (n : ℕ) (h : n < 50) : a n = d n := by
  rw [a, d]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [G_eq _ _ _ (by omega)]
  rfl

theorem tail (n : ℕ) (hn : 20 ≤ n) : a (n+8+2)-100*a (n+8) = a (n+2)-100*a n := by
  let w (n k : ℕ) := if cell 489 n k 0 then (10:ℤ)^(n-k) else 0
  let D (m p : ℕ) := ∑ k ∈ Finset.range (13+p), w (m+p) (m-12+k)
  have cut (m : ℕ) (h : 20 ≤ m) : a (m+2)-100*a m = D m 2-100*D m 0 := by
    change (∑ k ∈ Finset.range (m+2+1), w (m+2) k)-100*∑ k ∈ Finset.range (m+1), w m k = _
    have eq : (∑ k ∈ Finset.range (m-12),w (m+2) k) = 100*∑ k ∈ Finset.range (m-12),w m k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      dsimp [w]
      rw [(still m h i (by omega) (by omega)).1 0 le_rfl (by omega),
        show m+2-i=m-i+2 by omega,pow_add]
      split <;> ring
    rw [show m+2+1 = m-12+(13+2) by omega,show m+1=m-12+13 by omega,
      Finset.sum_range_add,Finset.sum_range_add (w m),eq]
    dsimp [D]
    ring
  have E (p : ℕ) (hp : p ≤ 2) : D (n+8) p = D n p := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := cone (n+p) (by omega) ((n-12+i : ℕ):ℤ) 0 (by omega)
    simp only [w,show n+p+8-(n+8-12+i) = n+p-(n-12+i) by omega,
      add_right_comm n 8 p,show ((n+8-12+i : ℕ) : ℤ) = ((n-12+i : ℕ) : ℤ)+8 by omega,h]
  rw [cut _ (by omega),cut _ hn,E 2 (by omega),E 0 (by omega)]

theorem rec (m : ℕ) : a (m + 14) = 100 * a (m + 12) + a (m + 10) - 100 * a (m + 8) := by
  induction m using Nat.strong_induction_on with | _ m ih
  by_cases h : m < 20
  · repeat rw [a_eq _ (by omega)]
    interval_cases m <;> decide +kernel
  · obtain ⟨l, rfl⟩ : ∃ l, m = l + 8 := ⟨m - 8, by omega⟩
    have i := ih l (by omega)
    have j := tail (l + 12) (by omega)
    have k := tail (l + 8) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

end Axis282607

open Axis282607 OMA.S_oeis_a282607 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a282607.main := by
  refine ⟨?_, ?_⟩
  · intro n h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact_mod_cast rec m
  · ring_nf
    ext n
    simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_mul_X_pow',
      coeff_X_pow,coeff_mk,coeff_one]
    by_cases h : n < 14
    · obtain ⟨v, hv⟩ : ∃ v, v = d := ⟨d, rfl⟩
      interval_cases n <;> norm_num [a_eq, ← hv] <;> norm_cast <;> rw [hv] <;> decide +kernel
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
      have := congrArg (Int.cast : ℤ → ℚ) (rec m)
      push_cast at this
      simp [this]; ring

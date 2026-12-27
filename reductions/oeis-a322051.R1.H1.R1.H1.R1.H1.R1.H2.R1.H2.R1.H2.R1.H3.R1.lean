import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3
-- Credit: @czm111111
-- Source: https://oeis.org/A319018
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379203
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378023

/-!
# Two forced cells two generations before a dyadic time

Write T = 2^n and m = T - 2. The leading diagonal at time m+1 is full.
Inverting its XOR update forces alternating sites at m. In particular
there are always two distinct births with x-y = 2 and x-y = 6 on
the leading diagonal in the enlarged triangle of H2.

A counterexample to the inner test would have a grandparent at m.
A knight step changes the sum by at most three and either weighted
difference by at most five, even after folding into the first octant.
The grandparent therefore lies in the same triangle, but at least four
lines behind its leading diagonal. It would be a third birth.

H1 is a single finite board. H2 is a sufficient scalar bound per scale.
The lower bound of two is unconditional, so H2 asks for the sharp count.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Finset OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1 (parent)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1 (penultimate fastest speed)

/-- At the initial scale the sector has no triangular cutoff. -/
def H1 : Prop :=
  ∀ t : ℕ, t = 32 → ∀ x y : ℤ, 0 < y → y < x → x < 2*y → x+y ≤ 80 →
    (x,y) ∉ gen t \ gen (t-1)

/-- A sharp bound at the earlier time, without a diagonal exclusion. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n →
    ((gen (2^n-2) \ gen (2^n-3)).filter (fun p =>
      0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 2*p.2 + 9 ∧
        4*p.1 - 2*p.2 ≤ 3*(2:ℤ)^n + 20)).card ≤ 2

lemma alternating (n m : ℕ) (h : m+2 = 2^n) (i : ℕ) (hi : 2*i ≤ m) :
    ((m:ℤ)+2*i, 2*(m:ℤ)-2*i) ∈ gen m := by
  let F (x : ℤ) := (x, 3*(m:ℤ)-x) ∈ gen m
  have toggle (x : ℤ) (l : m ≤ x) (u : x ≤ 2*(m:ℤ)) : ¬ (F x ↔ F (x-1)) := by
    have yes := penultimate n (m+1) h (x+1) (by omega) (by omega)
    have diff := (fastest m (x+1)).mp yes
    rw [show x + 1 - 1 = x by omega, show x+1-2 = x-1 by omega] at diff
    exact diff
  have fill (k : ℕ) (hk : 2*k ≤ m) : F ((m:ℤ)+2*k) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have off : ¬ F ((m:ℤ)-1) := by
        intro hit
        have b := (speed m _ ((gen_sw m _ _).mpr hit)).1
        dsimp at b
        omega
      by_contra no
      exact toggle m le_rfl (by omega) (iff_of_false no off)
    | succ k ih =>
      have prev := ih (by omega)
      have d := toggle ((m:ℤ)+2*k+1) (by omega) (by omega)
      have e := toggle ((m:ℤ)+2*(↑(k+1 : ℕ) : ℤ)) (by omega) (by omega)
      rw [show (m:ℤ)+2*k+1-1 = (m:ℤ)+2*k by omega] at d
      rw [show (m:ℤ)+2*(↑(k+1 : ℕ) : ℤ)-1 = (m:ℤ)+2*k+1 by omega] at e
      tauto
  have q := fill i hi
  unfold F at q
  rwa [show 3*(m:ℤ)-(m+2*(i:ℤ)) = 2*(m:ℤ)-2*i by omega] at q

/-- A pair of forced points at the leading edge. -/
lemma forced (n k : ℕ) (hk : 2^n = 4*k) (big : 8 ≤ k)
    (j : ℕ) (hj : j ≤ 1) :
    let a := 6*(k:ℤ)-2+2*j
    let b := 6*(k:ℤ)-4-2*j
    (a,b) ∈ gen (2^n-2) \ gen (2^n-3) ∧
    0 < b ∧ b < a ∧ a ≤ 2*b+9 ∧ 4*a-2*b ≤ 3*(2:ℤ)^n+20 := by
  dsimp only
  have e : (2:ℤ)^n = 4*k := by exact_mod_cast hk
  have hit := alternating n (2^n-2) (by omega) (k+j) (by omega)
  rw [show (↑(2^n-2 : ℕ):ℤ)+2*↑(k+j : ℕ) = 6*(k:ℤ)-2+2*j by omega,
      show 2*(↑(2^n-2 : ℕ):ℤ)-2*↑(k+j : ℕ) = 6*(k:ℤ)-4-2*j by omega] at hit
  refine ⟨mem_sdiff.mpr ⟨hit, ?_⟩, by omega, by omega, by omega, by omega⟩
  intro old
  have lim := (speed _ _ old).2.1
  dsimp only at lim
  omega

lemma folded (p : ℤ × ℤ) (t : ℕ) (hp : p ∈ gen (t+1) \ gen t) :
    (max |p.1| |p.2|, min |p.1| |p.2|) ∈ gen (t+1) \ gen t := by
  obtain ⟨x,y⟩ := p
  have h : (|x|, |y|) ∈ gen (t+1) \ gen t := by
    rw [mem_sdiff] at hp ⊢
    rcases le_total 0 x with h | h <;> rcases le_total 0 y with g | g <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h, g, gen_nx, gen_ny] <;> exact hp
  dsimp only
  rcases le_total |x| |y| with hl | hl
  · rwa [max_eq_right hl, min_eq_left hl, mem_sdiff, gen_sw (t+1), gen_sw t, ← mem_sdiff]
  · rwa [max_eq_left hl, min_eq_right hl]

/-- After each step, sorting the absolute coordinates still changes the
sum by at most three and the weighted differences by at most five. -/
lemma shift (p q : ℤ × ℤ) (h : q ∈ nbrs p) :
    let x := max |p.1| |p.2|
    let y := min |p.1| |p.2|
    let a := max |q.1| |q.2|
    let b := min |q.1| |q.2|
    a+b ≤ x+y+3 ∧ a-2*b ≤ x-2*y+5 ∧ 2*a-b ≤ 2*x-y+5 := by
  have d : |q.1-p.1| + |q.2-p.2| = 3 ∧ |q.1-p.1| ≤ 2 ∧ |q.2-p.2| ≤ 2 := by
    rw [mem_nbrs'] at h
    rcases h with h|h|h|h|h|h|h|h <;> rw [h.1,h.2] <;> decide
  have dx := abs_sub_abs_le_abs_sub q.1 p.1
  have dy := abs_sub_abs_le_abs_sub q.2 p.2
  have dx' := abs_sub_abs_le_abs_sub p.1 q.1
  have dy' := abs_sub_abs_le_abs_sub p.2 q.2
  rw [abs_sub_comm] at dx' dy'
  dsimp only
  generalize |q.1-p.1| = d₁, |q.2-p.2| = d₂ at *
  generalize |q.1| = u, |q.2| = v, |p.1| = x, |p.2| = y at *
  omega

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro base bound n hn x y hy hxy hw hs hc hit
  rcases eq_or_lt_of_le hn with h | h
  · have ht : (2:ℕ)^n = 32 := by rw [← h]; decide
    have hs' : x+y ≤ 80 := by rw [← h] at hs; norm_num at hs; omega
    exact base _ ht x y hy hxy hw hs' hit
  have hc' := hc.resolve_left (by omega)
  let k := 2^(n-2)
  have hk : 2^n = 4*k := by
    rw [show 4*k = (2:ℕ)^2 * 2^(n-2) from rfl, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ n)]
  have big : 8 ≤ k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 3 ≤ n-2)
  have e : (2:ℤ)^n = 4*k := by exact_mod_cast hk
  let t := 2^n-3
  have t1 : t+1 = 2^n-2 := by unfold t; omega
  have t2 : t+2 = 2^n-1 := by unfold t; omega
  have t3 : t+3 = 2^n := by unfold t; omega
  have hh : (x,y) ∈ gen (t+3) \ gen (t+2) := by rw [t2,t3]; exact hit
  obtain ⟨p,hp,adj⟩ := parent (t := t+1) hh
  obtain ⟨q,hq,adj'⟩ := parent (t := t) hp
  let a := max |q.1| |q.2|
  let b := min |q.1| |q.2|
  have fold : (a,b) ∈ gen (t+1) \ gen t := folded q t hq
  have off := off_lines fold
  dsimp only at off
  have hb : 0 < b := lt_of_le_of_ne
    (le_min (abs_nonneg _) (abs_nonneg _)) (Ne.symm off.1)
  have hab : b < a := lt_of_le_of_ne (min_le_max) (Ne.symm off.2.2)
  have u := shift _ _ adj
  have v := shift _ _ adj'
  dsimp only at u v
  rw [abs_of_pos (by omega : 0 < x), abs_of_pos hy, max_eq_left hxy.le, min_eq_right hxy.le] at u
  change a + b ≤ _ ∧ a - 2*b ≤ _ ∧ 2*a - b ≤ _ at v
  have behind : a + b ≤ 3*(2:ℤ)^n - 10 := by omega
  let F := (gen (2^n-2) \ gen (2^n-3)).filter (fun p =>
    0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ 2*p.2 + 9 ∧ 4*p.1 - 2*p.2 ≤ 3*(2:ℤ)^n + 20)
  have inF : (a,b) ∈ F := by
    rw [t1] at fold
    exact mem_filter.mpr ⟨fold, hb, hab, by dsimp; omega, by dsimp; omega⟩
  let A := (6*(k:ℤ)-2, 6*(k:ℤ)-4)
  let B := (6*(k:ℤ), 6*(k:ℤ)-6)
  have first : A ∈ F := by
    apply mem_filter.mpr
    simpa [A] using forced n k hk big 0 (by decide)
  have second : B ∈ F := by
    apply mem_filter.mpr
    have f := forced n k hk big 1 (by decide)
    norm_num only [Nat.cast_one, mul_one] at f
    rw [show 6*(k:ℤ)-2+2 = 6*k by omega, show 6*(k:ℤ)-4-2 = 6*k-6 by omega] at f
    exact f
  have sub : ({A, B, (a,b)} : Finset (ℤ × ℤ)) ⊆ F := by
    exact insert_subset first (insert_subset second (singleton_subset_iff.mpr inF))
  have lt := (card_le_card sub).trans (bound n h)
  have hA : A ∉ ({B,(a,b)} : Finset (ℤ × ℤ)) := by
    simp only [A, B, mem_insert, mem_singleton, Prod.mk.injEq]
    omega
  have hB : B ∉ ({(a,b)} : Finset (ℤ × ℤ)) := by
    simp only [B, mem_singleton, Prod.mk.injEq]
    omega
  rw [card_insert_of_notMem hA, card_insert_of_notMem hB, card_singleton] at lt
  omega

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

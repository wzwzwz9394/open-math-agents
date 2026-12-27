import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @czm111111
-- Source: https://oeis.org/A319018
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/343100
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378023

/-!
# Descent to the inner part of the upper sector

Let t = 2^n. For a point with 0 < y < x < 2y write d = 3t-x-y
and r = t-x+y. If 4x-2y > 3t, subtract (t,t/2). Both coordinates
of the result are positive and each is less than twice the other.
Interchanging the coordinates if necessary gives another point in
the same sector at half the time, with the same d. Equality of
the coordinates is impossible for a birth.

H1 and H2 are consequences of KnightStrip.reset and KnightCopy.copy
in the merged sibling proof #343100. H3 tests only the part where
descent stops. For each pair (d,r) it can occur only at the one
time t = 2 ^ max 5 (1 + floor(log₂ r)), at most max 32 (2r).
In particular if t > 32 and d < 3(t-r), no check is needed there.

Conversely, an H3 violation would yield births at a fixed difference
r at every later dyadic time, contradicting the original gap condition.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1 (birth_parity)

/-- The seven positive even offsets covered by the diagonal reset. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ x y : ℤ,
    3 * (2 : ℤ)^n - 14 ≤ x + y → x + y < 3 * (2 : ℤ)^n →
      (x, y) ∉ gen (2^n) \ gen (2^n-1)

/-- Reversible translation in the part of the comparison zone we need. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ a b : ℤ, 0 < a → 0 < b → b ≤ 2*a → b-a < (2 : ℤ)^n →
    ((a, b) ∈ gen (2^n) \ gen (2^n-1) ↔
      (2 * (2 : ℤ)^n + a, (2 : ℤ)^n + b) ∈ gen (2^(n+1)) \ gen (2^(n+1)-1))

/-- Only the inner triangle and the initial time remain to be checked. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ x y : ℤ, 0 < y → y < x → x < 2*y →
    x + y + 16 ≤ 3 * (2 : ℤ)^n → (n = 5 ∨ 4*x - 2*y ≤ 3 * (2 : ℤ)^n) →
    (x, y) ∉ gen (2^n) \ gen (2^n-1)

lemma swap (n : ℕ) (x y : ℤ) :
    (y, x) ∈ gen (2^n) \ gen (2^n-1) ↔ (x, y) ∈ gen (2^n) \ gen (2^n-1) := by
  rw [mem_sdiff, mem_sdiff, gen_sw _ x y, gen_sw _ x y]

lemma constraints (n : ℕ) (x y : ℤ) (h : (x, y) ∈ gen (2^n) \ gen (2^n-1)) :
    x ≠ y ∧ (x+y-(2 : ℤ)^n) % 2 = 0 := by
  let t := 2^n - 1
  have ht : t + 1 = 2^n := by
    have h : 0 < (2 : ℕ)^n := by positivity
    unfold t
    omega
  have he : (t : ℤ) + 1 = (2 : ℤ)^n := by exact_mod_cast ht
  have hf : (x, y) ∈ gen (t+1) \ gen t := by rw [ht]; exact h
  exact ⟨(off_lines hf).2.2, by rw [← he]; exact birth_parity t _ hf⟩

/-- A birth outside the smaller triangle pulls back into one of two sectors. -/
lemma descent (h2 : H2) (h3 : H3) (n : ℕ) (hn : 5 ≤ n) (x y : ℤ)
    (hy : 0 < y) (hyx : y < x) (hw : x < 2*y) (hd : x+y+16 ≤ 3 * (2 : ℤ)^n) :
    (x, y) ∉ gen (2^n) \ gen (2^n-1) := by
  induction n, hn using Nat.le_induction generalizing x y with
  | base => exact h3 5 le_rfl x y hy hyx hw hd (Or.inl rfl)
  | succ n hn ih =>
    by_cases hc : 4*x - 2*y ≤ 3 * (2 : ℤ)^(n+1)
    · exact h3 _ (by omega) x y hy hyx hw hd (Or.inr hc)
    rw [pow_succ] at hc hd
    let a := x - 2 * (2 : ℤ)^n
    let b := y - (2 : ℤ)^n
    have hx : 2 * (2 : ℤ)^n + a = x := by unfold a; omega
    have he : (2 : ℤ)^n + b = y := by unfold b; omega
    have h := h2 n hn a b (by omega) (by omega) (by omega) (by omega)
    rw [hx, he] at h
    intro hit
    have hb := h.mpr hit
    rcases lt_or_gt_of_ne (constraints n a b hb).1 with hab | hab
    · exact ih b a (by omega) hab (by omega) (by omega) ((swap n a b).mpr hb)
    · exact ih a b (by omega) hab (by omega) (by omega) hb

/-- The stopping region selects a single time for each r = t - x + y. -/
lemma unique_scale (n : ℕ) (hn : 5 ≤ n) (x y r : ℤ) (hyx : y < x)
    (hw : x < 2*y) (hd : x+y+16 ≤ 3 * (2 : ℤ)^n)
    (hc : n = 5 ∨ 4*x - 2*y ≤ 3 * (2 : ℤ)^n) (he : x-y+r = (2 : ℤ)^n) :
    n = max 5 (Nat.log 2 r.toNat + 1) ∧ (2 : ℤ)^n ≤ max 32 (2*r) := by
  have hr : 0 < r := by omega
  have hrn : r.toNat < 2^n := by
    have h : (r.toNat : ℤ) < (2 : ℤ)^n := by omega
    exact_mod_cast h
  have hu := Nat.log_lt_of_lt_pow (by omega : r.toNat ≠ 0) hrn
  rcases hc with rfl | hc
  · exact ⟨by omega, le_max_left 32 _⟩
  have hlo : (2 : ℕ)^(n-1) ≤ r.toNat := by
    have hpow : (2 : ℤ)^n = (2 : ℤ)^(n-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have h : (2 : ℤ)^(n-1) ≤ (r.toNat : ℤ) := by omega
    exact_mod_cast h
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hlo
  omega

/-- The inner test is necessary. Copy ordinarily until the last step,
then transpose before translating to reach the fixed difference r. -/
lemma necessary (h2 : H2) (gaps : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2) : H3 := by
  intro n hn x y hy hyx hw hd _ hit
  let d := 3 * (2 : ℤ)^n - x - y
  let r := (2 : ℤ)^n - x + y
  have e : x+y+d = 3 * (2 : ℤ)^n := by unfold d; omega
  have f : x-y+r = (2 : ℤ)^n := by unfold r; omega
  have par := (constraints n x y hit).2
  have hr : 0 < r := by omega
  obtain ⟨m, hm, gap⟩ := gaps d r (by omega) (by omega) (by omega) (by omega) (n+1)
  cases m with
  | zero => omega
  | succ m =>
    have hnm : n ≤ m := by omega
    have path : ∃ a b : ℤ, 0 < b ∧ b < a ∧ a < 2*b ∧
        a+b+d = 3 * (2 : ℤ)^m ∧ a-b+r = (2 : ℤ)^m ∧
        (a,b) ∈ gen (2^m) \ gen (2^m-1) := by
      clear gap hm
      induction m, hnm using Nat.le_induction with
      | base => exact ⟨x, y, hy, hyx, hw, e, f, hit⟩
      | succ j hj ih =>
        obtain ⟨a,b,hb,hab,hw',hs,ht,h⟩ := ih
        have step := (h2 j (by omega) a b (by omega) hb (by omega) (by omega)).mp h
        rw [pow_succ (2 : ℤ)]
        exact ⟨2 * (2 : ℤ)^j + a, (2 : ℤ)^j + b, by omega, by omega, by omega,
          by omega, by omega, step⟩
    obtain ⟨a,b,hb,hab,hw',hs,ht,h⟩ := path
    have last := (h2 m (by omega) b a hb (by omega) (by omega) (by omega)).mp
      ((swap m a b).mpr h)
    exact gap _ _ (by rw [pow_succ]; omega) (by omega) last

theorem main : H1 → H2 → H3 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 d r hd he hdr _ N
  -- The fixed difference belongs to the sector once the time exceeds 2r.
  let m := max (max 5 N) (Nat.log 2 (2*r).toNat + 1)
  have hm : 5 ≤ m := by unfold m; omega
  have hr : 2*r < (2 : ℤ)^m := by
    have h := Nat.lt_pow_of_log_lt (by decide : 1 < 2)
      (show Nat.log 2 (2*r).toNat < m by unfold m; omega)
    have hh : ((2*r).toNat : ℤ) < (2 : ℤ)^m := by exact_mod_cast h
    omega
  refine ⟨m, by unfold m; omega, ?_⟩
  intro x y hs hxy hit
  by_cases h : d ≤ 14
  · exact h1 m hm x y (by omega) (by omega) hit
  exact descent h2 h3 m hm x y (by omega) (by omega) (by omega) (by omega) hit

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

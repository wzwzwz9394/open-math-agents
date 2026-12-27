import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1
-- Credit: @amp2600
-- H1 := ∀ t : ℕ, t = 32 → ∀ x y : ℤ, 0 < y → y < x → x < 2*y → x+y ≤ 80 →     (x,y) ∉ gen t \ gen (t-1)

open Finset OMA.S_oeis_a322051

-- Adapted from my 32-step board certificate, now excluding the whole inner triangle.
-- Credit: @amp2600
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380488

private def sqBit (x y : ℤ) : ℕ := (32896 + 256*x + y).toNat

private def uniqueEight (a b c d e f g h : ℕ) : ℕ :=
  (a ||| b ||| c ||| d ||| e ||| f ||| g ||| h) ^^^
    ((a &&& b) ||| (c &&& d) ||| (e &&& f) ||| (g &&& h) |||
      ((a ||| b) &&& (c ||| d)) ||| ((e ||| f) &&& (g ||| h)) |||
      ((a ||| b ||| c ||| d) &&& (e ||| f ||| g ||| h)))

private def nextPacked (u : ℕ) : ℕ :=
  u ||| uniqueEight (u >>> 258) (u >>> 513) (u <<< 254) (u <<< 511)
    (u >>> 254) (u >>> 511) (u <<< 258) (u <<< 513)

private def packed : ℕ → ℕ
  | 0 => 2^32896
  | n+1 => nextPacked (packed n)

private lemma singleBit (a b c d e f g h i : ℕ) :
    (uniqueEight a b c d e f g h).testBit i = true ↔
      (a.testBit i).toNat +
      (b.testBit i).toNat +
      (c.testBit i).toNat +
      (d.testBit i).toNat +
      (e.testBit i).toNat +
      (f.testBit i).toNat +
      (g.testBit i).toNat +
      (h.testBit i).toNat = 1 := by
  have hh : ∀ a b c d e f g h : Bool,
      ((a || b || c || d || e || f || g || h) ^^
    ((a && b) || (c && d) || (e && f) || (g && h) ||
      ((a || b) && (c || d)) || ((e || f) && (g || h)) ||
      ((a || b || c || d) && (e || f || g || h)))) = true ↔
        a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat = 1 := by decide +kernel
  simp only [uniqueEight, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  exact hh _ _ _ _ _ _ _ _

private def alive (n : ℕ) (p : ℤ × ℤ) := decide (p ∈ gen n)

private lemma nbCount (n : ℕ) (x y : ℤ) :
    ((nbrs (x,y)).filter (· ∈ gen n)).card =
    (alive n (x + 1, y + 2)).toNat +
    (alive n (x + 2, y + 1)).toNat +
    (alive n (x - 1, y + 2)).toNat +
    (alive n (x - 2, y + 1)).toNat +
    (alive n (x + 1, y - 2)).toNat +
    (alive n (x + 2, y - 1)).toNat +
    (alive n (x - 1, y - 2)).toNat +
    (alive n (x - 2, y - 1)).toNat := by
  rw [card_filter, nbrs, sum_image (by intro a _ b _ h; exact add_left_cancel h)]
  unfold knight
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  have ha (p : ℤ × ℤ) : (alive n p).toNat = if p ∈ gen n then 1 else 0 := by
    by_cases h : p ∈ gen n <;> simp [alive,h]
  simp only [ha, Prod.mk_add_mk, sub_eq_add_neg, add_assoc]

private lemma ruleStep (n : ℕ) (x y : ℤ) :
    (x,y) ∈ gen (n+1) ↔ (x,y) ∈ gen n ∨
      ((nbrs (x,y)).filter (· ∈ gen n)).card = 1 := by
  rw [gen, mem_union, mem_filter]
  constructor
  · exact fun h => h.imp_right fun g => g.2.2
  rintro (h|h)
  · exact Or.inl h
  by_cases old : (x,y) ∈ gen n
  · exact Or.inl old
  have pos := card_pos.mp (show 0 < ((nbrs (x,y)).filter (· ∈ gen n)).card by omega)
  obtain ⟨a,ha⟩ := pos
  obtain ⟨hn,hm⟩ := mem_filter.mp ha
  refine Or.inr ⟨mem_biUnion.mpr ⟨a,hm,?_⟩,old,h⟩
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hn
  have sym : ∀ d ∈ knight, -d ∈ knight := by decide
  exact mem_image.mpr ⟨-d,sym d hd,by simp⟩

set_option maxHeartbeats 1400000 in
private lemma readPacked (n : ℕ) (x y : ℤ) (hx : x + 2*n ≤ 128 ∧ -x + 2*n ≤ 128)
    (hy : y + 2*n ≤ 128 ∧ -y + 2*n ≤ 128) :
    (packed n).testBit (sqBit x y) = alive n (x,y) := by
  induction n generalizing x y with
  | zero =>
    simp only [packed, Nat.testBit_two_pow, alive, gen, mem_singleton, Prod.mk.injEq, sqBit]
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    apply Bool.eq_iff_iff.mpr
    rw [packed, nextPacked, Nat.testBit_or, Bool.or_eq_true, singleBit]
    rw [ih x y (by omega) (by omega)]
    have w0 : (packed n >>> 258).testBit (sqBit x y) = alive n (x + 1, y + 2) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 1) (y + 2) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w0]
    have w1 : (packed n >>> 513).testBit (sqBit x y) = alive n (x + 2, y + 1) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 2) (y + 1) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w1]
    have w2 : (packed n <<< 254).testBit (sqBit x y) = alive n (x - 1, y + 2) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 1) (y + 2) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w2]
    have w3 : (packed n <<< 511).testBit (sqBit x y) = alive n (x - 2, y + 1) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 2) (y + 1) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w3]
    have w4 : (packed n >>> 254).testBit (sqBit x y) = alive n (x + 1, y - 2) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 1) (y - 2) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w4]
    have w5 : (packed n >>> 511).testBit (sqBit x y) = alive n (x + 2, y - 1) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 2) (y - 1) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w5]
    have w6 : (packed n <<< 258).testBit (sqBit x y) = alive n (x - 1, y - 2) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 1) (y - 2) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w6]
    have w7 : (packed n <<< 513).testBit (sqBit x y) = alive n (x - 2, y - 1) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 2) (y - 1) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w7]
    rw [show alive (n+1) (x,y) = true ↔ (x,y) ∈ gen (n+1) by simp [alive],
      ruleStep, nbCount]
    simp [alive]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma frontierPacked : packed 32 ^^^ packed 31 =
    (2^41152) |||
    (2^49312) |||
    (2^24768) |||
    (2^16544) |||
    (2^41024) |||
    (2^49248) |||
    (2^24640) |||
    (2^16480) := by decide +kernel

private lemma seeBirth (m n : ℕ) (x y : ℤ)
    (hx : x + 2*m ≤ 128 ∧ -x + 2*m ≤ 128)
    (hy : y + 2*m ≤ 128 ∧ -y + 2*m ≤ 128)
    (hn : n ≤ m)
    (h : (x,y) ∈ gen m \ gen n) :
    (packed m ^^^ packed n).testBit (sqBit x y) = true := by
  rw [Nat.testBit_xor, readPacked m x y hx hy, readPacked n x y (by omega) (by omega)]
  rw [Finset.mem_sdiff] at h
  unfold alive
  rw [decide_eq_true h.1, decide_eq_false h.2]
  rfl

private lemma avoidBoard (m n : ℕ) (hm : m = 32) (hn : n = 31)
    (hv : packed m ^^^ packed n = 
    (2^41152) |||
    (2^49312) |||
    (2^24768) |||
    (2^16544) |||
    (2^41024) |||
    (2^49248) |||
    (2^24640) |||
    (2^16480) ) :
    ∀ t : ℕ, t = m → ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x ≤ 64 → y ≤ 64 → x+y < 96 → (x,y) ∉ gen t \ gen (t-1) := by
  intro t ht x y hx0 hy0 hx hy hxy h
  subst t
  rw [show m-1=n by omega] at h
  have t := seeBirth m n x y (by omega) (by omega) (by omega) h
  rw [hv] at t
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, sqBit] at t
  omega

theorem OMA.solution : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro t ht x y hy hyx hxy hs
  exact avoidBoard 32 31 rfl rfl frontierPacked t ht x y
    (by omega) (by omega) (by omega) (by omega) (by omega)

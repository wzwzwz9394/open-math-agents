import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1
-- Credit: @amp2600
-- H2 := ∀ x y : ℤ, 0 < y → y < x → x ≤ 2*y + 9 → 4*x - 2*y ≤ 212 → x + y < 186 →     (x, y) ∉ gen 62 \ gen 61

open Finset OMA.S_oeis_a322051

-- Enlarged board, adapted from my generation-32 proof.
-- Credit: @amp2600
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380803

private def sqBit (x y : ℤ) : ℕ := (131328 + 512*x + y).toNat

private def uniqueEight (a b c d e f g h : ℕ) : ℕ :=
  (a ||| b ||| c ||| d ||| e ||| f ||| g ||| h) ^^^
    ((a &&& b) ||| (c &&& d) ||| (e &&& f) ||| (g &&& h) |||
      ((a ||| b) &&& (c ||| d)) ||| ((e ||| f) &&& (g ||| h)) |||
      ((a ||| b ||| c ||| d) &&& (e ||| f ||| g ||| h)))

private def nextPacked (u : ℕ) : ℕ :=
  u ||| uniqueEight (u >>> 514) (u >>> 1025) (u <<< 510) (u <<< 1023)
    (u >>> 510) (u >>> 1023) (u <<< 514) (u <<< 1025)

private def packed : ℕ → ℕ
  | 0 => 2^131328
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
private lemma readPacked (n : ℕ) (x y : ℤ) (hx : x + 2*n ≤ 256 ∧ -x + 2*n ≤ 256)
    (hy : y + 2*n ≤ 256 ∧ -y + 2*n ≤ 256) :
    (packed n).testBit (sqBit x y) = alive n (x,y) := by
  induction n generalizing x y with
  | zero =>
    simp only [packed, Nat.testBit_two_pow, alive, gen, mem_singleton, Prod.mk.injEq, sqBit]
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    apply Bool.eq_iff_iff.mpr
    rw [packed, nextPacked, Nat.testBit_or, Bool.or_eq_true, singleBit]
    rw [ih x y (by omega) (by omega)]
    have w0 : (packed n >>> 514).testBit (sqBit x y) = alive n (x + 1, y + 2) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 1) (y + 2) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w0]
    have w1 : (packed n >>> 1025).testBit (sqBit x y) = alive n (x + 2, y + 1) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 2) (y + 1) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w1]
    have w2 : (packed n <<< 510).testBit (sqBit x y) = alive n (x - 1, y + 2) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 1) (y + 2) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w2]
    have w3 : (packed n <<< 1023).testBit (sqBit x y) = alive n (x - 2, y + 1) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 2) (y + 1) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w3]
    have w4 : (packed n >>> 510).testBit (sqBit x y) = alive n (x + 1, y - 2) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 1) (y - 2) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w4]
    have w5 : (packed n >>> 1023).testBit (sqBit x y) = alive n (x + 2, y - 1) := by
      rw [Nat.testBit_shiftRight]
      convert ih (x + 2) (y - 1) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w5]
    have w6 : (packed n <<< 514).testBit (sqBit x y) = alive n (x - 1, y - 2) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 1) (y - 2) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w6]
    have w7 : (packed n <<< 1025).testBit (sqBit x y) = alive n (x - 2, y - 1) := by
      rw [Nat.testBit_shiftLeft, decide_eq_true (by unfold sqBit; omega), Bool.true_and]
      convert ih (x - 2) (y - 1) (by omega) (by omega) using 2
      unfold sqBit
      omega
    rw [w7]
    rw [show alive (n+1) (x,y) = true ↔ (x,y) ∈ gen (n+1) by simp [alive],
      ruleStep, nbCount]
    simp [alive]

private lemma seeBirth (m n : ℕ) (x y : ℤ)
    (hx : x + 2*m ≤ 256 ∧ -x + 2*m ≤ 256)
    (hy : y + 2*m ≤ 256 ∧ -y + 2*m ≤ 256)
    (hn : n ≤ m)
    (h : (x,y) ∈ gen m \ gen n) :
    (packed m ^^^ packed n).testBit (sqBit x y) = true := by
  rw [Nat.testBit_xor, readPacked m x y hx hy, readPacked n x y (by omega) (by omega)]
  rw [Finset.mem_sdiff] at h
  unfold alive
  rw [decide_eq_true h.1, decide_eq_false h.2]
  rfl


-- Clip each row so it stops before the leading diagonal x + y = 186.
private def zone : ℕ → ℕ
  | 0 => 0
  | n+1 => zone n ||| ((2 ^ min 93 (186-n) - 1) <<< (131328 + 512*n))

private lemma insideZone (n : ℕ) (x y : ℤ)
    (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < 93) (hs : x+y < 186) :
    (zone n).testBit (sqBit x y) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [zone, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : x < n
    · exact Or.inl (ih (by omega))
    right
    rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq]
    unfold sqBit
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma masked : (packed 62 ^^^ packed 61) &&& zone 106 = 0 := by decide +kernel

private lemma avoid (m n : ℕ) (hm : m = 62) (hn : n = 61)
    (hv : (packed m ^^^ packed n) &&& zone 106 = 0)
    (x y : ℤ) (hx : 0 ≤ x ∧ x < 106) (hy : 0 ≤ y ∧ y < 93) (hs : x+y < 186) :
    (x,y) ∉ gen m \ gen n := by
  intro h
  have birth := seeBirth m n x y (by omega) (by omega) (by omega) h
  have eq := congrArg (fun k : ℕ => k.testBit (sqBit x y)) hv
  simp only [Nat.testBit_and, birth, insideZone 106 x y hx hy hs, Bool.true_and,
    Nat.zero_testBit] at eq
  contradiction

theorem OMA.solution : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro x y hy hyx hx hxy hs
  exact avoid 62 61 rfl rfl masked x y (by omega) (by omega) hs

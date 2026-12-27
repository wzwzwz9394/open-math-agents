import OMAReductions.R_oeis_a290268_R1_H1_R1

/-!
Proof of `OMA.R_oeis_a290268_R1_H1_R1.H1`.

We reindex the derivative coefficients by `g(n, r, j) = c n (2 * r - n) j`. On the target range
`n ≤ 300`, `i ≤ -2`, `(n + i) % 2 = 0`, `2 * k ≤ n + i - 2`, the coordinate `r = (n + i) / 2`
satisfies `1 ≤ r ≤ 149` and `0 ≤ k < r`. Since `g(n + 1, r, j)` depends only on `r' ≤ r` and
`j' ≤ r`, the entire triangular state for `0 ≤ r < 150, 0 ≤ j < 150` evolves closed under the
recurrence.

We pack this `150 × 151` grid (with zero guard column `j = 150`) into a single natural number
with 44-bit lanes representing residues in `[0, P]` modulo the Mersenne prime `P = 2^31 - 1`.
All grid masks are built in `O(log R)` shifts via binary doubling (`repPow2`), and both the
active triangle mask and the odd-`n` zero-hole mask advance in `O(1)` bit-operations per step.
Each step `n → n + 1` updates all `22,650` lanes simultaneously using SWAR bit-shifts, binary
bit-plane multiplication for `2 * r` and `j + 1`, bitwise XOR negation `v ^^^ P = P - v`,
two-stage Mersenne folding `u ↦ (u % 2^31) + (u / 2^31)`, and a single bitmask check certifying
`1 ≤ lane ≤ P - 1` on all `1,111,000` non-hole target coordinates across `1 ≤ n ≤ 300`.
-/

namespace OMA.P_oeis_a290268_R1_H1_R1_H1

open OMA.S_oeis_a290268

private def S : ℕ := 151
private def R : ℕ := 150
private def B : ℕ := 44
private def P : ℕ := (1 <<< 31) - 1

private def repPow2 (step : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x =>
    let y := repPow2 step k x
    y ||| (y <<< (step <<< k))

private def rowTrunc : ℕ := (1 <<< (B * R)) - 1
private def gridTrunc : ℕ := (1 <<< (B * S * R)) - 1

private def rowP : ℕ := repPow2 B 8 P &&& rowTrunc
private def rowL13 : ℕ := repPow2 B 8 ((1 <<< 13) - 1) &&& rowTrunc
private def rowBit31 : ℕ := repPow2 B 8 (1 <<< 31)
private def pMask : ℕ := repPow2 (B * S) 8 rowP &&& gridTrunc
private def low13Mask : ℕ := repPow2 (B * S) 8 rowL13 &&& gridTrunc

private def rBitMask (b : ℕ) : ℕ :=
  let blk := repPow2 (B * S) b rowP <<< ((B * S) <<< b)
  repPow2 ((B * S) <<< (b + 1)) (7 - b) blk &&& gridTrunc

private def jBitMask (b : ℕ) : ℕ :=
  let blk := repPow2 B b P <<< (B <<< b)
  let raw := repPow2 (B <<< (b + 1)) (7 - b) blk
  let row := (raw >>> B) &&& rowTrunc
  repPow2 (B * S) 8 row &&& gridTrunc

private structure Masks where
  pM : ℕ
  l13M : ℕ
  r0 : ℕ
  r1 : ℕ
  r2 : ℕ
  r3 : ℕ
  r4 : ℕ
  r5 : ℕ
  r6 : ℕ
  r7 : ℕ
  j0 : ℕ
  j1 : ℕ
  j2 : ℕ
  j3 : ℕ
  j4 : ℕ
  j5 : ℕ
  j6 : ℕ
  j7 : ℕ
  rb31 : ℕ

private def mkMasks : Masks :=
  { pM := pMask, l13M := low13Mask,
    r0 := rBitMask 0, r1 := rBitMask 1, r2 := rBitMask 2, r3 := rBitMask 3,
    r4 := rBitMask 4, r5 := rBitMask 5, r6 := rBitMask 6, r7 := rBitMask 7,
    j0 := jBitMask 0, j1 := jBitMask 1, j2 := jBitMask 2, j3 := jBitMask 3,
    j4 := jBitMask 4, j5 := jBitMask 5, j6 := jBitMask 6, j7 := jBitMask 7,
    rb31 := rowBit31 }

private def mul2r (m : Masks) (X : ℕ) : ℕ :=
  ((X &&& m.r0) <<< 1) + ((X &&& m.r1) <<< 2) + ((X &&& m.r2) <<< 3) + ((X &&& m.r3) <<< 4) +
  ((X &&& m.r4) <<< 5) + ((X &&& m.r5) <<< 6) + ((X &&& m.r6) <<< 7) + ((X &&& m.r7) <<< 8)

private def mulJp1 (m : Masks) (Y : ℕ) : ℕ :=
  (Y &&& m.j0) + ((Y &&& m.j1) <<< 1) + ((Y &&& m.j2) <<< 2) + ((Y &&& m.j3) <<< 3) +
  ((Y &&& m.j4) <<< 4) + ((Y &&& m.j5) <<< 5) + ((Y &&& m.j6) <<< 6) + ((Y &&& m.j7) <<< 7)

private def foldM (m : Masks) (U : ℕ) : ℕ :=
  let u1 := (U &&& m.pM) + ((U >>> 31) &&& m.l13M)
  (u1 &&& m.pM) + ((u1 >>> 31) &&& m.l13M)

private def stepSWAR (m : Masks) (n X : ℕ) : ℕ :=
  let t1 := (X <<< (B * S)) &&& m.pM
  let t2 := ((X <<< (B * (S + 1))) &&& m.pM) <<< 1
  let t3 := mulJp1 m ((X >>> B) &&& m.pM)
  let t4 := mul2r m X
  let t5 := n * (X ^^^ m.pM)
  foldM m (t1 + t2 + t3 + t4 + t5)

private def runLoop (m : Masks) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | rem + 1, n, X, tri, hole =>
    let X' := stepSWAR m n X
    let n' := n + 1
    let tri' :=
      if 4 ≤ n' ∧ n' % 2 = 0 then
        let rNew := (n' - 2) / 2
        tri ||| ((m.rb31 &&& ((1 <<< (B * rNew)) - 1)) <<< (B * S * rNew))
      else
        tri
    let hole' :=
      if n' % 2 = 1 then
        let h1 := (hole >>> B) &&& tri'
        if 7 ≤ n' ∧ n' % 4 = 3 then
          let rH := (n' - 3) / 2
          h1 ||| (1 <<< (B * (S * rH + (rH - 1)) + 31))
        else
          h1
      else
        hole
    let chk := if n' % 2 = 1 then tri' ^^^ hole' else tri'
    let nz := (X' + m.pM) &&& ((X' ^^^ m.pM) + m.pM)
    decide ((nz &&& chk) = chk) && runLoop m rem n' X' tri' hole'

private theorem runLoop_ok : runLoop mkMasks 300 0 1 0 0 = true := by decide +kernel

private def lane (X idx : ℕ) : ℕ :=
  (X >>> (B * idx)) % (2 ^ B)

private theorem lane_testBit (X idx t : ℕ) :
    (lane X idx).testBit t = if t < B then X.testBit (B * idx + t) else false := by
  unfold lane
  rw [Nat.testBit_mod_two_pow]
  split_ifs with h
  · simp [h, Nat.testBit_shiftRight]
  · simp [h]

private theorem lane_zero (idx : ℕ) : lane 0 idx = 0 := by
  simp [lane]

private theorem lane_one (idx : ℕ) : lane 1 idx = if idx = 0 then 1 else 0 := by
  cases idx with
  | zero => decide
  | succ k =>
    unfold lane
    have hge : 1 < 2 ^ (B * (k + 1)) := by
      have : 1 ≤ B * (k + 1) := by unfold B; omega
      exact lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) this)
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hge, Nat.zero_mod]
    rfl

private theorem lane_and (X Y idx : ℕ) : lane (X &&& Y) idx = lane X idx &&& lane Y idx := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, lane_testBit, lane_testBit, lane_testBit]
  split_ifs
  · rw [Nat.testBit_and]
  · simp

private theorem lane_xor (X Y idx : ℕ) : lane (X ^^^ Y) idx = lane X idx ^^^ lane Y idx := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, lane_testBit, lane_testBit, lane_testBit]
  split_ifs
  · rw [Nat.testBit_xor]
  · simp

private theorem lane_shiftLeft_mul (X s idx : ℕ) :
    lane (X <<< (B * s)) idx = if s ≤ idx then lane X (idx - s) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [lane_testBit]
  split_ifs with ht hs hs
  · have hle0 : B * s ≤ B * idx := Nat.mul_le_mul_left B hs
    have hle : B * s ≤ B * idx + t := by omega
    have hsub : B * idx + t - B * s = B * (idx - s) + t := by
      rw [Nat.mul_sub]; omega
    rw [Nat.testBit_shiftLeft, decide_eq_true hle, Bool.true_and,
      lane_testBit, if_pos ht, hsub]
  · have hlt : ¬ B * s ≤ B * idx + t := by
      have h1 : B * (idx + 1) ≤ B * s := Nat.mul_le_mul_left B (by omega)
      have h2 : B * (idx + 1) = B * idx + B := by ring
      omega
    rw [Nat.testBit_shiftLeft, decide_eq_false hlt, Bool.false_and, Nat.zero_testBit]
  · rw [lane_testBit, if_neg ht]
  · rw [Nat.zero_testBit]

private theorem lane_shiftRight_B (X idx : ℕ) :
    lane (X >>> B) idx = lane X (idx + 1) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [lane_testBit, lane_testBit]
  split_ifs with ht
  · rw [Nat.testBit_shiftRight, show B + (B * idx + t) = B * (idx + 1) + t by ring]
  · rfl

private theorem lane_shiftLeft_small (X s : ℕ) (hs : s < B)
    (hbound : ∀ k, lane X k < 2 ^ (B - s)) (idx : ℕ) :
    lane (X <<< s) idx = lane X idx <<< s := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [lane_testBit]
  by_cases ht : t < B
  · rw [if_pos ht, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hts : s ≤ t
    · rw [decide_eq_true (by omega : s ≤ B * idx + t), decide_eq_true hts,
        Bool.true_and, Bool.true_and, lane_testBit, if_pos (by omega : t - s < B),
        show B * idx + t - s = B * idx + (t - s) by omega]
    · rw [decide_eq_false hts, Bool.false_and]
      by_cases hle : s ≤ B * idx + t
      · rw [decide_eq_true hle, Bool.true_and]
        have hidx : 1 ≤ idx := by
          cases idx with
          | zero => omega
          | succ _ => omega
        have heq : B * idx + t - s = B * (idx - 1) + (B + t - s) := by
          have : B * idx = B * (idx - 1) + B := by
            conv_lhs => rw [show idx = (idx - 1) + 1 by omega, mul_add, mul_one]
          omega
        rw [heq]
        have hbit : X.testBit (B * (idx - 1) + (B + t - s)) = (lane X (idx - 1)).testBit (B + t - s) := by
          rw [lane_testBit, if_pos (by omega)]
        rw [hbit]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hbound (idx - 1))
          (Nat.pow_le_pow_right (by decide) (by omega)))
      · rw [decide_eq_false hle, Bool.false_and]
  · rw [if_neg ht, Nat.testBit_shiftLeft]
    by_cases hts : s ≤ t
    · rw [decide_eq_true hts, Bool.true_and]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hbound idx)
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    · rw [decide_eq_false hts, Bool.false_and]

private theorem lane_add :
    ∀ (idx A B_val : ℕ), (∀ k, lane A k + lane B_val k < 2 ^ B) →
      lane (A + B_val) idx = lane A idx + lane B_val idx
  | 0, A, B_val, h => by
    have h0 := h 0
    simp only [lane, mul_zero, Nat.shiftRight_zero] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | idx + 1, A, B_val, h => by
    have h0 := h 0
    simp only [lane, mul_zero, Nat.shiftRight_zero] at h0
    have hdiv : (A + B_val) / 2 ^ B = A / 2 ^ B + B_val / 2 ^ B := by
      have hA := Nat.div_add_mod A (2 ^ B)
      have hB := Nat.div_add_mod B_val (2 ^ B)
      have hsum : A + B_val = 2 ^ B * (A / 2 ^ B + B_val / 2 ^ B) + (A % 2 ^ B + B_val % 2 ^ B) := by
        linarith
      rw [hsum, Nat.mul_add_div (by decide : 0 < 2 ^ B), Nat.div_eq_of_lt h0, add_zero]
    have hshift : ∀ X k, lane (X / 2 ^ B) k = lane X (k + 1) := by
      intro X k
      simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
        show B + B * k = B * (k + 1) by ring]
    have h' : ∀ k, lane (A / 2 ^ B) k + lane (B_val / 2 ^ B) k < 2 ^ B := by
      intro k
      rw [hshift A k, hshift B_val k]
      exact h (k + 1)
    rw [← hshift (A + B_val) idx, hdiv, lane_add idx (A / 2 ^ B) (B_val / 2 ^ B) h',
      hshift A idx, hshift B_val idx]

private theorem lane_add5 (a0 a1 a2 a3 a4 : ℕ)
    (h : ∀ k, lane a0 k + lane a1 k + lane a2 k + lane a3 k + lane a4 k < 2 ^ B) (idx : ℕ) :
    lane (a0 + a1 + a2 + a3 + a4) idx =
      lane a0 idx + lane a1 idx + lane a2 idx + lane a3 idx + lane a4 idx := by
  have h1 : ∀ k, lane (a0 + a1) k = lane a0 k + lane a1 k := fun k =>
    lane_add k a0 a1 (fun m => by have := h m; omega)
  have h2 : ∀ k, lane (a0 + a1 + a2) k = lane a0 k + lane a1 k + lane a2 k := fun k => by
    rw [lane_add k (a0 + a1) a2 (fun m => by rw [h1 m]; have := h m; omega), h1 k]
  have h3 : ∀ k, lane (a0 + a1 + a2 + a3) k = lane a0 k + lane a1 k + lane a2 k + lane a3 k := fun k => by
    rw [lane_add k (a0 + a1 + a2) a3 (fun m => by rw [h2 m]; have := h m; omega), h2 k]
  rw [lane_add idx (a0 + a1 + a2 + a3) a4 (fun m => by rw [h3 m]; have := h m; omega), h3 idx]

private theorem lane_add8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ)
    (h : ∀ k, lane a0 k + lane a1 k + lane a2 k + lane a3 k +
              lane a4 k + lane a5 k + lane a6 k + lane a7 k < 2 ^ B) (idx : ℕ) :
    lane (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) idx =
      lane a0 idx + lane a1 idx + lane a2 idx + lane a3 idx +
      lane a4 idx + lane a5 idx + lane a6 idx + lane a7 idx := by
  have h1 : ∀ k, lane (a0 + a1) k = lane a0 k + lane a1 k := fun k =>
    lane_add k a0 a1 (fun m => by have := h m; omega)
  have h2 : ∀ k, lane (a0 + a1 + a2) k = lane a0 k + lane a1 k + lane a2 k := fun k => by
    rw [lane_add k (a0 + a1) a2 (fun m => by rw [h1 m]; have := h m; omega), h1 k]
  have h3 : ∀ k, lane (a0 + a1 + a2 + a3) k = lane a0 k + lane a1 k + lane a2 k + lane a3 k := fun k => by
    rw [lane_add k (a0 + a1 + a2) a3 (fun m => by rw [h2 m]; have := h m; omega), h2 k]
  have h4 : ∀ k, lane (a0 + a1 + a2 + a3 + a4) k =
      lane a0 k + lane a1 k + lane a2 k + lane a3 k + lane a4 k := fun k => by
    rw [lane_add k (a0 + a1 + a2 + a3) a4 (fun m => by rw [h3 m]; have := h m; omega), h3 k]
  have h5 : ∀ k, lane (a0 + a1 + a2 + a3 + a4 + a5) k =
      lane a0 k + lane a1 k + lane a2 k + lane a3 k + lane a4 k + lane a5 k := fun k => by
    rw [lane_add k (a0 + a1 + a2 + a3 + a4) a5 (fun m => by rw [h4 m]; have := h m; omega), h4 k]
  have h6 : ∀ k, lane (a0 + a1 + a2 + a3 + a4 + a5 + a6) k =
      lane a0 k + lane a1 k + lane a2 k + lane a3 k + lane a4 k + lane a5 k + lane a6 k := fun k => by
    rw [lane_add k (a0 + a1 + a2 + a3 + a4 + a5) a6 (fun m => by rw [h5 m]; have := h m; omega), h5 k]
  rw [lane_add idx (a0 + a1 + a2 + a3 + a4 + a5 + a6) a7 (fun m => by rw [h6 m]; have := h m; omega), h6 idx]

private theorem lane_mul (c A : ℕ) (h : ∀ k, c * lane A k < 2 ^ B) (idx : ℕ) :
    lane (c * A) idx = c * lane A idx := by
  induction c generalizing idx with
  | zero => simp [lane_zero]
  | succ c ih =>
    have hlt : ∀ k, c * lane A k < 2 ^ B := fun k => by
      have := h k
      have : c * lane A k ≤ (c + 1) * lane A k := Nat.mul_le_mul_right _ (Nat.le_succ c)
      omega
    have hsum : ∀ k, lane (c * A) k + lane A k < 2 ^ B := fun k => by
      rw [ih hlt k]
      have := h k
      linarith
    rw [Nat.succ_mul, lane_add idx (c * A) A hsum, ih hlt idx, Nat.succ_mul]

private theorem repPow2_testBit (step : ℕ) (hstep : 0 < step) (x : ℕ) (hx : x < 2 ^ step) :
    ∀ k m, (repPow2 step k x).testBit m = (decide (m / step < 2 ^ k) && x.testBit (m % step))
  | 0, m => by
    simp only [repPow2, pow_zero]
    by_cases hm : m < step
    · rw [Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm, decide_eq_true (by omega : 0 < 1), Bool.true_and]
    · have hge : step ≤ m := by omega
      have hdiv : ¬ m / step < 1 := by
        have : 1 ≤ m / step := (Nat.le_div_iff_mul_le hstep).mpr (by omega)
        omega
      rw [decide_eq_false hdiv, Bool.false_and]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge))
  | k + 1, m => by
    simp only [repPow2, Nat.testBit_or, Nat.testBit_shiftLeft]
    rw [Nat.shiftLeft_eq]
    rw [repPow2_testBit step hstep x hx k m]
    by_cases hlt : m / step < 2 ^ k
    · have hm_lt : m < step * 2 ^ k := by
        have hdm := Nat.div_add_mod m step
        have hml := Nat.mod_lt m hstep
        have hle : step * (m / step + 1) ≤ step * 2 ^ k := Nat.mul_le_mul_left step hlt
        rw [mul_add, mul_one] at hle
        omega
      have hlt2 : m / step < 2 ^ (k + 1) := by rw [pow_succ]; omega
      rw [decide_eq_true hlt, decide_eq_true hlt2, decide_eq_false (by omega : ¬ step * 2 ^ k ≤ m),
        Bool.false_and, Bool.or_false]
    · have hge_div : 2 ^ k ≤ m / step := by omega
      have hge_m : step * 2 ^ k ≤ m := by
        have hdm := Nat.div_add_mod m step
        have h1 : step * 2 ^ k ≤ step * (m / step) := Nat.mul_le_mul_left step hge_div
        omega
      rw [decide_eq_false hlt, Bool.false_and, Bool.false_or, decide_eq_true hge_m, Bool.true_and,
        repPow2_testBit step hstep x hx k (m - step * 2 ^ k)]
      have h1 : m - step * 2 ^ k = step * (m / step - 2 ^ k) + m % step := by
        have hdm := Nat.div_add_mod m step
        rw [Nat.mul_sub]
        have h2 : step * 2 ^ k ≤ step * (m / step) := Nat.mul_le_mul_left step hge_div
        omega
      have hsub_div : (m - step * 2 ^ k) / step = m / step - 2 ^ k := by
        rw [h1, Nat.mul_add_div hstep, Nat.div_eq_of_lt (Nat.mod_lt m hstep), add_zero]
      have hsub_mod : (m - step * 2 ^ k) % step = m % step := by
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt m hstep)]
      rw [hsub_div, hsub_mod]
      have heq_lt : (m / step - 2 ^ k < 2 ^ k) ↔ (m / step < 2 ^ (k + 1)) := by
        rw [pow_succ]; omega
      by_cases hlt2 : m / step < 2 ^ (k + 1)
      · rw [decide_eq_true (heq_lt.mpr hlt2), decide_eq_true hlt2]
      · rw [decide_eq_false (fun hh => hlt2 (heq_lt.mp hh)), decide_eq_false hlt2]

private theorem testBit_iff_le_mod (r b : ℕ) :
    r.testBit b = decide (2 ^ b ≤ r % 2 ^ (b + 1)) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h2b : 0 < 2 ^ b := Nat.pow_pos (by decide)
  have hlt : r % 2 ^ (b + 1) < 2 ^ b * 2 := by
    rw [← pow_succ]; exact Nat.mod_lt r (Nat.pow_pos (by decide))
  have hlt2 : r % 2 ^ (b + 1) / 2 ^ b < 2 :=
    (Nat.div_lt_iff_lt_mul h2b).mpr (by rw [mul_comm]; exact hlt)
  have hdiv : r / 2 ^ b % 2 = r % 2 ^ (b + 1) / 2 ^ b := by
    have hq := Nat.div_add_mod r (2 ^ (b + 1))
    have hr : r = 2 ^ b * (2 * (r / 2 ^ (b + 1))) + r % 2 ^ (b + 1) := by
      calc r = 2 ^ (b + 1) * (r / 2 ^ (b + 1)) + r % 2 ^ (b + 1) := hq.symm
        _ = 2 ^ b * (2 * (r / 2 ^ (b + 1))) + r % 2 ^ (b + 1) := by rw [pow_succ]; ring
    have h1 : r / 2 ^ b = 2 * (r / 2 ^ (b + 1)) + r % 2 ^ (b + 1) / 2 ^ b := by
      conv_lhs => rw [hr]
      rw [Nat.mul_add_div h2b]
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
  rw [hdiv]
  by_cases hle : 2 ^ b ≤ r % 2 ^ (b + 1)
  · have hq1 : r % 2 ^ (b + 1) / 2 ^ b = 1 := by
      have hge1 : 1 ≤ r % 2 ^ (b + 1) / 2 ^ b :=
        (Nat.le_div_iff_mul_le h2b).mpr (by omega)
      omega
    rw [hq1, decide_eq_true rfl, decide_eq_true hle]
  · have hq0 : r % 2 ^ (b + 1) / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq0, decide_eq_false (by omega), decide_eq_false hle]

private theorem periodicMask_testBit (step C : ℕ) (hstep : 0 < step) (hC : C < 2 ^ step)
    (b : ℕ) (hb : b < 8) (m : ℕ) :
    (repPow2 (step <<< (b + 1)) (7 - b) (repPow2 step b C <<< (step <<< b))).testBit m =
      (decide (m / step < 256) && (m / step).testBit b && C.testBit (m % step)) := by
  have hpos_str : 0 < step <<< (b + 1) := by
    rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hstep (Nat.pow_pos (by decide))
  have hblk_lt : repPow2 step b C <<< (step <<< b) < 2 ^ (step <<< (b + 1)) := by
    apply Nat.lt_pow_two_of_testBit
    intro n hn
    rw [Nat.shiftLeft_eq] at hn
    rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
    by_cases hle : step * 2 ^ b ≤ n
    · rw [decide_eq_true hle, Bool.true_and, repPow2_testBit step hstep C hC b (n - step * 2 ^ b)]
      have hge : 2 ^ b ≤ (n - step * 2 ^ b) / step := by
        rw [Nat.le_div_iff_mul_le hstep]
        rw [pow_succ] at hn
        have : step * 2 ^ b + step * 2 ^ b = step * (2 ^ b * 2) := by ring
        rw [mul_comm]; omega
      rw [decide_eq_false (by omega), Bool.false_and]
    · rw [decide_eq_false hle, Bool.false_and]
  rw [repPow2_testBit _ hpos_str _ hblk_lt (7 - b) m]
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have hdiv_str : m / (step * 2 ^ (b + 1)) = (m / step) / 2 ^ (b + 1) :=
    (Nat.div_div_eq_div_mul m step (2 ^ (b + 1))).symm
  have hmod_str : m % (step * 2 ^ (b + 1)) = step * ((m / step) % 2 ^ (b + 1)) + m % step := by
    have h1 := Nat.div_add_mod m step
    have h2 := Nat.div_add_mod (m / step) (2 ^ (b + 1))
    have h3 : m = (step * 2 ^ (b + 1)) * ((m / step) / 2 ^ (b + 1)) +
        (step * ((m / step) % 2 ^ (b + 1)) + m % step) := by
      have : step * (m / step) = step * (2 ^ (b + 1) * ((m / step) / 2 ^ (b + 1)) +
          (m / step) % 2 ^ (b + 1)) := by rw [h2]
      linarith
    have hlt_mod : step * ((m / step) % 2 ^ (b + 1)) + m % step < step * 2 ^ (b + 1) := by
      have hm1 := Nat.mod_lt (m / step) (Nat.pow_pos (by decide : 0 < 2) (n := b + 1))
      have hm2 := Nat.mod_lt m hstep
      have hle : step * ((m / step) % 2 ^ (b + 1) + 1) ≤ step * 2 ^ (b + 1) :=
        Nat.mul_le_mul_left step hm1
      rw [mul_add, mul_one] at hle
      omega
    conv_lhs => rw [h3]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_mod]
  rw [hdiv_str, hmod_str]
  have hlt256 : ((m / step) / 2 ^ (b + 1) < 2 ^ (7 - b)) ↔ (m / step < 256) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2)), ← pow_add,
      show 7 - b + (b + 1) = 8 by omega]
    rfl
  rw [testBit_iff_le_mod (m / step) b]
  have hge_iff : (step * 2 ^ b ≤ step * ((m / step) % 2 ^ (b + 1)) + m % step) ↔
      (2 ^ b ≤ (m / step) % 2 ^ (b + 1)) := by
    constructor
    · intro hle
      by_contra hlt
      have h1 : step * ((m / step) % 2 ^ (b + 1) + 1) ≤ step * 2 ^ b :=
        Nat.mul_le_mul_left step (by omega)
      have h2 := Nat.mod_lt m hstep
      rw [mul_add, mul_one] at h1
      omega
    · intro hle
      have h1 := Nat.mul_le_mul_left step hle
      omega
  by_cases hbit : 2 ^ b ≤ (m / step) % 2 ^ (b + 1)
  · rw [decide_eq_true (hge_iff.mpr hbit), decide_eq_true hbit, Bool.true_and, Bool.and_true]
    rw [repPow2_testBit step hstep C hC b]
    have hsub : step * ((m / step) % 2 ^ (b + 1)) + m % step - step * 2 ^ b =
        step * ((m / step) % 2 ^ (b + 1) - 2 ^ b) + m % step := by
      rw [Nat.mul_sub]
      have := Nat.mul_le_mul_left step hbit
      omega
    rw [hsub, Nat.mul_add_div hstep, Nat.div_eq_of_lt (Nat.mod_lt m hstep), add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt m hstep)]
    have hlt_b : (m / step) % 2 ^ (b + 1) - 2 ^ b < 2 ^ b := by
      have hm := Nat.mod_lt (m / step) (Nat.pow_pos (by decide : 0 < 2) (n := b + 1))
      rw [pow_succ] at hm; omega
    rw [decide_eq_true hlt_b, Bool.true_and]
    by_cases h256 : m / step < 256
    · rw [decide_eq_true (hlt256.mpr h256), decide_eq_true h256]
    · rw [decide_eq_false (fun hh => h256 (hlt256.mp hh)), decide_eq_false h256]
  · rw [decide_eq_false (fun hh => hbit (hge_iff.mp hh)), decide_eq_false hbit,
      Bool.false_and, Bool.and_false, Bool.and_false, Bool.false_and]

private theorem rowTrunc_testBit (m : ℕ) : rowTrunc.testBit m = decide (m < B * R) := by
  unfold rowTrunc
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private theorem gridTrunc_testBit (m : ℕ) : gridTrunc.testBit m = decide (m < B * S * R) := by
  unfold gridTrunc
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private theorem and_rowTrunc_lt (A : ℕ) : A &&& rowTrunc < 2 ^ (B * S) := by
  apply Nat.lt_pow_two_of_testBit
  intro m hm
  rw [Nat.testBit_and, rowTrunc_testBit, decide_eq_false (by unfold B R S at *; omega), Bool.and_false]

private theorem valid_P_lt : P < 2 ^ B := by decide
private theorem valid_L13_lt : (1 <<< 13) - 1 < 2 ^ B := by decide

private theorem lane_tileRow (row : ℕ) (hrow : row < 2 ^ (B * S)) (idx : ℕ) :
    lane (repPow2 (B * S) 8 row &&& gridTrunc) idx =
      if idx / S < R then lane row (idx % S) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [lane_testBit]
  by_cases ht : t < B
  · rw [if_pos ht, Nat.testBit_and, repPow2_testBit (B * S) (by decide) row hrow 8 (B * idx + t),
      gridTrunc_testBit]
    have hdiv : (B * idx + t) / (B * S) = idx / S := by
      rw [← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide : 0 < B),
        Nat.div_eq_of_lt ht, add_zero]
    have hmod : (B * idx + t) % (B * S) = B * (idx % S) + t := by
      have h1 := Nat.div_add_mod idx S
      have h2 := Nat.mod_lt idx (by decide : 0 < S)
      have heq : B * idx + t = (B * S) * (idx / S) + (B * (idx % S) + t) := by
        have : B * idx = B * (S * (idx / S) + idx % S) := by rw [h1]
        linarith
      have hlt : B * (idx % S) + t < B * S := by
        have h3 : B * (idx % S + 1) ≤ B * S := Nat.mul_le_mul_left B h2
        rw [mul_add, mul_one] at h3
        omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hlt_iff : B * idx + t < B * S * R ↔ idx / S < R := by
      have h1 := Nat.div_add_mod idx S
      have h2 := Nat.mod_lt idx (by decide : 0 < S)
      have heq : B * idx + t = (B * S) * (idx / S) + (B * (idx % S) + t) := by
        have : B * idx = B * (S * (idx / S) + idx % S) := by rw [h1]
        linarith
      have hlt : B * (idx % S) + t < B * S := by
        have h3 : B * (idx % S + 1) ≤ B * S := Nat.mul_le_mul_left B h2
        rw [mul_add, mul_one] at h3
        omega
      constructor
      · intro hltG
        by_contra hge
        have hle : (B * S) * R ≤ (B * S) * (idx / S) := Nat.mul_le_mul_left (B * S) (by omega)
        omega
      · intro hr
        have hle : (B * S) * (idx / S + 1) ≤ (B * S) * R := Nat.mul_le_mul_left (B * S) hr
        rw [mul_add, mul_one] at hle
        omega
    rw [hdiv, hmod]
    by_cases hr : idx / S < R
    · rw [if_pos hr, decide_eq_true (hlt_iff.mpr hr), Bool.and_true,
        decide_eq_true (by unfold R at hr; omega : idx / S < 2 ^ 8), Bool.true_and,
        lane_testBit, if_pos ht]
    · rw [if_neg hr, decide_eq_false (fun hh => hr (hlt_iff.mp hh)), Bool.and_false, Nat.zero_testBit]
  · rw [if_neg ht]
    split_ifs
    · rw [lane_testBit, if_neg ht]
    · simp

private theorem lane_repRow (C : ℕ) (hC : C < 2 ^ B) (j : ℕ) :
    lane (repPow2 B 8 C &&& rowTrunc) j = if j < R then C else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [lane_testBit]
  by_cases ht : t < B
  · rw [if_pos ht, Nat.testBit_and, repPow2_testBit B (by decide) C hC 8 (B * j + t), rowTrunc_testBit]
    have hdiv : (B * j + t) / B = j := by
      rw [Nat.mul_add_div (by decide : 0 < B), Nat.div_eq_of_lt ht, add_zero]
    have hmod : (B * j + t) % B = t := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have hlt_iff : B * j + t < B * R ↔ j < R := by
      constructor
      · intro hlt
        by_contra hge
        have := Nat.mul_le_mul_left B (by omega : R ≤ j)
        omega
      · intro hj
        have h1 : B * (j + 1) ≤ B * R := Nat.mul_le_mul_left B hj
        rw [mul_add, mul_one] at h1
        omega
    rw [hdiv, hmod]
    by_cases hj : j < R
    · rw [if_pos hj, decide_eq_true (hlt_iff.mpr hj), Bool.and_true,
        decide_eq_true (by unfold R at hj; omega : j < 2 ^ 8), Bool.true_and]
    · rw [if_neg hj, decide_eq_false (fun hh => hj (hlt_iff.mp hh)), Bool.and_false, Nat.zero_testBit]
  · rw [if_neg ht]
    split_ifs
    · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hC (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    · simp

private theorem lane_pMask (idx : ℕ) :
    lane pMask idx = if idx / S < R ∧ idx % S < R then P else 0 := by
  unfold pMask
  rw [lane_tileRow rowP (and_rowTrunc_lt _) idx, rowP, lane_repRow P valid_P_lt (idx % S)]
  split_ifs <;> simp_all

private theorem lane_low13Mask (idx : ℕ) :
    lane low13Mask idx = if idx / S < R ∧ idx % S < R then (1 <<< 13) - 1 else 0 := by
  unfold low13Mask
  rw [lane_tileRow rowL13 (and_rowTrunc_lt _) idx, rowL13, lane_repRow _ valid_L13_lt (idx % S)]
  split_ifs <;> simp_all

private theorem lane_rBitMask (b : ℕ) (hb : b < 8) (idx : ℕ) :
    lane (rBitMask b) idx =
      if idx / S < R ∧ idx % S < R ∧ (idx / S).testBit b = true then P else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [lane_testBit]
  by_cases ht : t < B
  · rw [if_pos ht, rBitMask, Nat.testBit_and,
      periodicMask_testBit (B * S) rowP (by decide) (by unfold rowP; exact and_rowTrunc_lt _) b hb (B * idx + t),
      gridTrunc_testBit]
    have hdiv : (B * idx + t) / (B * S) = idx / S := by
      rw [← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide : 0 < B),
        Nat.div_eq_of_lt ht, add_zero]
    have hmod : (B * idx + t) % (B * S) = B * (idx % S) + t := by
      have h1 := Nat.div_add_mod idx S
      have h2 := Nat.mod_lt idx (by decide : 0 < S)
      have heq : B * idx + t = (B * S) * (idx / S) + (B * (idx % S) + t) := by
        have : B * idx = B * (S * (idx / S) + idx % S) := by rw [h1]
        linarith
      have hlt : B * (idx % S) + t < B * S := by
        have h3 : B * (idx % S + 1) ≤ B * S := Nat.mul_le_mul_left B h2
        rw [mul_add, mul_one] at h3
        omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hlt_iff : B * idx + t < B * S * R ↔ idx / S < R := by
      have h1 := Nat.div_add_mod idx S
      have h2 := Nat.mod_lt idx (by decide : 0 < S)
      have heq : B * idx + t = (B * S) * (idx / S) + (B * (idx % S) + t) := by
        have : B * idx = B * (S * (idx / S) + idx % S) := by rw [h1]
        linarith
      have hlt : B * (idx % S) + t < B * S := by
        have h3 : B * (idx % S + 1) ≤ B * S := Nat.mul_le_mul_left B h2
        rw [mul_add, mul_one] at h3
        omega
      constructor
      · intro hltG
        by_contra hge
        have hle : (B * S) * R ≤ (B * S) * (idx / S) := Nat.mul_le_mul_left (B * S) (by omega)
        omega
      · intro hr
        have hle : (B * S) * (idx / S + 1) ≤ (B * S) * R := Nat.mul_le_mul_left (B * S) hr
        rw [mul_add, mul_one] at hle
        omega
    have hrow_bit : rowP.testBit (B * (idx % S) + t) =
        (if idx % S < R then P else 0).testBit t := by
      have h1 : (lane rowP (idx % S)).testBit t = rowP.testBit (B * (idx % S) + t) := by
        rw [lane_testBit, if_pos ht]
      rw [← h1, rowP, lane_repRow P valid_P_lt (idx % S)]
    rw [hdiv, hmod, hrow_bit]
    by_cases hc : idx / S < R ∧ idx % S < R ∧ (idx / S).testBit b = true
    · rw [if_pos hc, if_pos hc.2.1, decide_eq_true (hlt_iff.mpr hc.1), Bool.and_true,
        decide_eq_true (by unfold R at hc; omega), hc.2.2]; simp
    · rw [if_neg hc, Nat.zero_testBit]
      by_cases hr : idx / S < R
      · by_cases hj : idx % S < R
        · have hbf : (idx / S).testBit b = false :=
            Bool.eq_false_iff.mpr (fun hh => hc ⟨hr, hj, hh⟩)
          rw [hbf]; simp
        · rw [if_neg hj, Nat.zero_testBit]; simp
      · rw [decide_eq_false (fun hh => hr (hlt_iff.mp hh)), Bool.and_false]
  · rw [if_neg ht]
    split_ifs
    · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le valid_P_lt
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    · simp

private theorem lane_jBitMask (b : ℕ) (hb : b < 8) (idx : ℕ) :
    lane (jBitMask b) idx =
      if idx / S < R ∧ idx % S < R ∧ (idx % S + 1).testBit b = true then P else 0 := by
  unfold jBitMask
  dsimp only
  rw [lane_tileRow _ (and_rowTrunc_lt _) idx]
  by_cases hr : idx / S < R
  · rw [if_pos hr]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [lane_testBit]
    by_cases ht : t < B
    · rw [if_pos ht, Nat.testBit_and, Nat.testBit_shiftRight, rowTrunc_testBit,
        periodicMask_testBit B P (by decide) valid_P_lt b hb]
      have heq : B + (B * (idx % S) + t) = B * (idx % S + 1) + t := by ring
      rw [heq, Nat.mul_add_div (by decide : 0 < B), Nat.div_eq_of_lt ht, add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      have hlt_iff : B * (idx % S) + t < B * R ↔ idx % S < R := by
        constructor
        · intro hlt
          by_contra hge
          have := Nat.mul_le_mul_left B (by omega : R ≤ idx % S)
          omega
        · intro hj
          have h1 : B * (idx % S + 1) ≤ B * R := Nat.mul_le_mul_left B hj
          rw [mul_add, mul_one] at h1
          omega
      by_cases hc : idx % S < R ∧ (idx % S + 1).testBit b = true
      · rw [if_pos ⟨hr, hc.1, hc.2⟩, decide_eq_true (hlt_iff.mpr hc.1), Bool.and_true,
          decide_eq_true (by unfold R at hc; omega), hc.2]; simp
      · rw [if_neg (fun hh => hc ⟨hh.2.1, hh.2.2⟩), Nat.zero_testBit]
        by_cases hj : idx % S < R
        · have hbf : (idx % S + 1).testBit b = false :=
            Bool.eq_false_iff.mpr (fun hh => hc ⟨hj, hh⟩)
          rw [hbf]; simp
        · rw [decide_eq_false (fun hh => hj (hlt_iff.mp hh)), Bool.and_false]
    · rw [if_neg ht]
      split_ifs
      · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le valid_P_lt
          (Nat.pow_le_pow_right (by decide) (by omega)))).symm
      · simp
  · rw [if_neg hr, if_neg (fun hh => hr hh.1)]

private theorem and_P_eq (v : ℕ) (hv : v ≤ P) : v &&& P = v := by
  have hlt : v < 2 ^ 31 := by unfold P at hv; omega
  have hP : P = 2 ^ 31 - 1 := by decide
  rw [hP, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

private theorem xor_two_pow_sub_one : ∀ k v, v < 2 ^ k → v ^^^ (2 ^ k - 1) = 2 ^ k - 1 - v
  | 0, v, hv => by
    have : v = 0 := by omega
    subst this; rfl
  | k + 1, v, hv => by
    have hlt : v / 2 < 2 ^ k := by rw [pow_succ'] at hv; omega
    have ih := xor_two_pow_sub_one k (v / 2) hlt
    have hodd : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ']; omega
    have hdiv_xor : ∀ a b, (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
      intro a b
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two]
    have hmod_xor : (v ^^^ (2 ^ (k + 1) - 1)) % 2 = 1 - v % 2 := by
      have h0 : (v ^^^ (2 ^ (k + 1) - 1)).testBit 0 = xor (v.testBit 0) ((2 ^ (k + 1) - 1).testBit 0) :=
        Nat.testBit_xor v (2 ^ (k + 1) - 1) 0
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
      have hm : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [hodd]; omega
      rw [hm] at h0
      have hv2 := Nat.mod_lt v (by decide : 0 < 2)
      have hx2 := Nat.mod_lt (v ^^^ (2 ^ (k + 1) - 1)) (by decide : 0 < 2)
      by_cases hvm : v % 2 = 1
      · by_cases hxm : (v ^^^ (2 ^ (k + 1) - 1)) % 2 = 1
        · rw [hvm, hxm] at h0; cases h0
        · omega
      · have hv0 : v % 2 = 0 := by omega
        by_cases hxm : (v ^^^ (2 ^ (k + 1) - 1)) % 2 = 1
        · omega
        · have hx0 : (v ^^^ (2 ^ (k + 1) - 1)) % 2 = 0 := by omega
          rw [hv0, hx0] at h0; cases h0
    have hdiv_lhs : (v ^^^ (2 ^ (k + 1) - 1)) / 2 = (v / 2) ^^^ (2 ^ k - 1) := by
      rw [hdiv_xor, hodd, show (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 by omega]
    have hdm := Nat.div_add_mod (v ^^^ (2 ^ (k + 1) - 1)) 2
    have hdmv := Nat.div_add_mod v 2
    omega

private theorem xor_P_eq (v : ℕ) (hv : v ≤ P) : v ^^^ P = P - v := by
  have hlt : v < 2 ^ 31 := by unfold P at hv; omega
  have hP : P = 2 ^ 31 - 1 := by decide
  rw [hP]
  exact xor_two_pow_sub_one 31 v hlt

private theorem sum_bits_8 (x : ℕ) (hx : x < 256) :
    (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 2 else 0) +
    (if x.testBit 2 then 4 else 0) + (if x.testBit 3 then 8 else 0) +
    (if x.testBit 4 then 16 else 0) + (if x.testBit 5 then 32 else 0) +
    (if x.testBit 6 then 64 else 0) + (if x.testBit 7 then 128 else 0) = x := by
  have hfin : ∀ y : Fin 256,
      (if y.val.testBit 0 then 1 else 0) + (if y.val.testBit 1 then 2 else 0) +
      (if y.val.testBit 2 then 4 else 0) + (if y.val.testBit 3 then 8 else 0) +
      (if y.val.testBit 4 then 16 else 0) + (if y.val.testBit 5 then 32 else 0) +
      (if y.val.testBit 6 then 64 else 0) + (if y.val.testBit 7 then 128 else 0) = y.val := by
    decide +kernel
  exact hfin ⟨x, hx⟩

private theorem lane_shiftRight_31_and_low13 (U idx : ℕ) :
    lane ((U >>> 31) &&& low13Mask) idx =
      if idx / S < R ∧ idx % S < R then lane U idx >>> 31 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [lane_and, lane_low13Mask, Nat.testBit_and]
  by_cases hvalid : idx / S < R ∧ idx % S < R
  · rw [if_pos hvalid, if_pos hvalid]
    by_cases ht : t < 13
    · have h13 : ((1 <<< 13) - 1).testBit t = true := by
        rw [show (1 <<< 13) - 1 = 2 ^ 13 - 1 by decide, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true ht
      rw [h13, Bool.and_true, lane_testBit, if_pos (by unfold B; omega), Nat.testBit_shiftRight,
        Nat.testBit_shiftRight, lane_testBit, if_pos (by unfold B; omega),
        show 31 + (B * idx + t) = B * idx + (31 + t) by omega]
    · have h13 : ((1 <<< 13) - 1).testBit t = false := by
        rw [show (1 <<< 13) - 1 = 2 ^ 13 - 1 by decide, Nat.testBit_two_pow_sub_one]
        exact decide_eq_false ht
      rw [h13, Bool.and_false, Nat.testBit_shiftRight, lane_testBit, if_neg (by unfold B; omega)]
  · rw [if_neg hvalid, if_neg hvalid, Nat.zero_testBit, Bool.and_false]

private theorem fold_step_mod (u : ℕ) :
    (((u &&& P) + (u >>> 31) : ℕ) : ℤ) ≡ (u : ℤ) [ZMOD (P : ℤ)] := by
  have hP : P = 2 ^ 31 - 1 := by decide
  have h1 : u &&& P = u % 2 ^ 31 := by rw [hP, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : u >>> 31 = u / 2 ^ 31 := Nat.shiftRight_eq_div_pow u 31
  rw [h1, h2]
  have hdiv : u = 2 ^ 31 * (u / 2 ^ 31) + u % 2 ^ 31 := (Nat.div_add_mod u (2 ^ 31)).symm
  have h2pow : ((2 ^ 31 : ℕ) : ℤ) = (P : ℤ) + 1 := by decide
  have hmod : ((2 ^ 31 : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (P : ℤ)] := by
    rw [h2pow, Int.ModEq, add_comm, Int.add_emod_right]
  have hcast : (u : ℤ) = ((2 ^ 31 : ℕ) : ℤ) * (u / 2 ^ 31 : ℤ) + (u % 2 ^ 31 : ℤ) := by
    exact_mod_cast hdiv
  rw [hcast, Nat.cast_add]
  have hm := (hmod.mul_right (u / 2 ^ 31 : ℤ)).add_right (u % 2 ^ 31 : ℤ)
  simpa [add_comm] using hm.symm

private theorem and_P_le (v : ℕ) : v &&& P ≤ P := by
  have hP : P = 2 ^ 31 - 1 := by decide
  rw [hP, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : v % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt v (by decide)
  omega

private theorem lane_foldM (U : ℕ) (hU : ∀ k, lane U k < 2 ^ 41) (idx : ℕ) :
    lane (foldM mkMasks U) idx ≤ P ∧
    (¬ (idx / S < R ∧ idx % S < R) → lane (foldM mkMasks U) idx = 0) ∧
    (idx / S < R ∧ idx % S < R →
      ((lane (foldM mkMasks U) idx : ℕ) : ℤ) ≡ (lane U idx : ℤ) [ZMOD (P : ℤ)]) := by
  unfold foldM mkMasks
  dsimp only
  have hu1_bound : ∀ k, lane (U &&& pMask) k + lane ((U >>> 31) &&& low13Mask) k < 2 ^ B := by
    intro k
    rw [lane_and, lane_pMask, lane_shiftRight_31_and_low13]
    split_ifs
    · have h1 := and_P_le (lane U k)
      have h2 : lane U k >>> 31 < 1024 := by
        rw [Nat.shiftRight_eq_div_pow]
        have := hU k
        omega
      unfold P B at *; omega
    · simp
  let u1 := (U &&& pMask) + ((U >>> 31) &&& low13Mask)
  have hlu1 : ∀ k, lane u1 k =
      if k / S < R ∧ k % S < R then (lane U k &&& P) + (lane U k >>> 31) else 0 := by
    intro k
    change lane ((U &&& pMask) + ((U >>> 31) &&& low13Mask)) k = _
    rw [lane_add k _ _ hu1_bound, lane_and, lane_pMask, lane_shiftRight_31_and_low13]
    split_ifs <;> simp
  have hlu1_le : ∀ k, lane u1 k ≤ P + 1023 := by
    intro k
    rw [hlu1 k]
    split_ifs
    · have h1 := and_P_le (lane U k)
      have h2 : lane U k >>> 31 ≤ 1023 := by
        rw [Nat.shiftRight_eq_div_pow]
        have := hU k
        omega
      omega
    · omega
  have hu2_bound : ∀ k, lane (u1 &&& pMask) k + lane ((u1 >>> 31) &&& low13Mask) k < 2 ^ B := by
    intro k
    rw [lane_and, lane_pMask, lane_shiftRight_31_and_low13]
    split_ifs
    · have h1 := and_P_le (lane u1 k)
      have h2 : lane u1 k >>> 31 ≤ 1 := by
        rw [Nat.shiftRight_eq_div_pow]
        have := hlu1_le k
        unfold P at *; omega
      unfold P B at *; omega
    · simp
  have hlu2 : lane ((u1 &&& pMask) + ((u1 >>> 31) &&& low13Mask)) idx =
      if idx / S < R ∧ idx % S < R then (lane u1 idx &&& P) + (lane u1 idx >>> 31) else 0 := by
    rw [lane_add idx _ _ hu2_bound, lane_and, lane_pMask, lane_shiftRight_31_and_low13]
    split_ifs <;> simp
  change lane ((u1 &&& pMask) + ((u1 >>> 31) &&& low13Mask)) idx ≤ P ∧ _
  rw [hlu2]
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    · have hle := hlu1_le idx
      have h1 : lane u1 idx &&& P = lane u1 idx % 2 ^ 31 := by
        rw [show P = 2 ^ 31 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      have h2 : lane u1 idx >>> 31 = lane u1 idx / 2 ^ 31 := Nat.shiftRight_eq_div_pow _ 31
      rw [h1, h2]
      unfold P at hle ⊢
      omega
    · omega
  · intro hbad
    rw [if_neg hbad]
  · intro hgood
    rw [if_pos hgood]
    have hm2 := fold_step_mod (lane u1 idx)
    have hm1 := fold_step_mod (lane U idx)
    rw [hlu1 idx, if_pos hgood] at hm2 ⊢
    exact hm2.trans hm1

private def ValidState (n X : ℕ) : Prop :=
  (∀ idx, lane X idx ≤ P) ∧
  (∀ idx, ¬ (idx / S < R ∧ idx % S < R) → lane X idx = 0) ∧
  (∀ r < R, ∀ j < R, ((lane X (S * r + j) : ℕ) : ℤ) ≡ c n (2 * (r : ℤ) - (n : ℤ)) j [ZMOD (P : ℤ)])

private theorem c_eq_zero_of_lt_neg (n : ℕ) :
    ∀ (i : ℤ) (j : ℕ), i < -(n : ℤ) → c n i j = 0 := by
  induction n with
  | zero =>
    intro i j hi
    simp only [c, Nat.cast_zero, neg_zero] at hi ⊢
    rw [if_neg (by omega)]
  | succ n ih =>
    intro i j hi
    simp only [c]
    have h1 := ih (i - 1) j (by omega)
    have h2 := ih (i + 1) j (by omega)
    have h3 := ih (i + 1) (j + 1) (by omega)
    have h4 := ih (i - 1) (j - 1) (by omega)
    rw [h1, h2, h3]
    split_ifs <;> simp [h4]

private theorem c_eq_zero_of_two_j_gt (n : ℕ) :
    ∀ (i : ℤ) (j : ℕ), (n : ℤ) + i < 2 * (j : ℤ) → c n i j = 0 := by
  induction n with
  | zero =>
    intro i j hij
    simp only [c, Nat.cast_zero, zero_add] at hij ⊢
    by_cases h0 : i = 0 ∧ j = 0
    · omega
    · rw [if_neg h0]
  | succ n ih =>
    intro i j hij
    simp only [c]
    have h1 := ih (i - 1) j (by omega)
    have h2 := ih (i + 1) j (by omega)
    have h3 := ih (i + 1) (j + 1) (by omega)
    rw [h1, h2, h3]
    split_ifs with hj0
    · simp
    · have h4' := ih (i - 1) (j - 1) (by omega)
      simp [h4']

private theorem valid_initial : ValidState 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro idx
    rw [lane_one]
    split_ifs <;> decide
  · intro idx hbad
    rw [lane_one]
    split_ifs with h0
    · subst h0
      exfalso
      apply hbad
      decide
    · rfl
  · intro r _ j _
    rw [lane_one]
    simp only [c, Nat.cast_zero, sub_zero]
    by_cases h0 : r = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h0
      simp
    · have hne : S * r + j ≠ 0 := by unfold S; omega
      have hne' : ¬ (2 * (r : ℤ) = 0 ∧ j = 0) := by omega
      rw [if_neg hne, if_neg hne']
      simp

private theorem lane_mul2r (X : ℕ) (hX : ∀ idx, lane X idx ≤ P) (idx : ℕ) :
    lane (mul2r mkMasks X) idx =
      if idx / S < R ∧ idx % S < R then 2 * (idx / S) * lane X idx else 0 := by
  have hbit : ∀ b < 8, ∀ k,
      lane ((X &&& rBitMask b) <<< (b + 1)) k =
        if k / S < R ∧ k % S < R ∧ (k / S).testBit b = true then
          2 ^ (b + 1) * lane X k
        else 0 := by
    intro b hb k
    have hbd : ∀ m, lane (X &&& rBitMask b) m < 2 ^ (B - (b + 1)) := by
      intro m
      rw [lane_and, lane_rBitMask b hb]
      split_ifs
      · rw [and_P_eq _ (hX m)]
        have := hX m
        have h31 : P < 2 ^ 31 := by decide
        have hpow : 2 ^ 31 ≤ 2 ^ (B - (b + 1)) := Nat.pow_le_pow_right (by decide) (by unfold B; omega)
        omega
      · simp
    rw [lane_shiftLeft_small _ (b + 1) (by unfold B; omega) hbd k, lane_and, lane_rBitMask b hb]
    split_ifs
    · rw [and_P_eq _ (hX k), Nat.shiftLeft_eq, mul_comm]
    · simp
  have hle_b : ∀ b < 8, ∀ k, lane ((X &&& rBitMask b) <<< (b + 1)) k ≤ 2 ^ (b + 1) * P := by
    intro b hb k
    rw [hbit b hb k]
    split_ifs
    · exact Nat.mul_le_mul_left _ (hX k)
    · exact Nat.zero_le _
  unfold mul2r mkMasks
  dsimp only
  have h2P : 512 * P < 2 ^ B := by decide
  rw [lane_add8]
  · rw [hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega),
      hbit 4 (by omega), hbit 5 (by omega), hbit 6 (by omega), hbit 7 (by omega)]
    by_cases hvalid : idx / S < R ∧ idx % S < R
    · rw [if_pos hvalid]
      have hr256 : idx / S < 256 := by unfold R at hvalid; omega
      have hsb := sum_bits_8 (idx / S) hr256
      have hterm : ∀ b, (if idx / S < R ∧ idx % S < R ∧ (idx / S).testBit b = true then
          2 ^ (b + 1) * lane X idx else 0) =
          2 * (if (idx / S).testBit b then 2 ^ b else 0) * lane X idx := by
        intro b
        by_cases ht : (idx / S).testBit b = true
        · rw [if_pos ⟨hvalid.1, hvalid.2, ht⟩, if_pos ht, pow_succ']
        · rw [if_neg (fun hh => ht hh.2.2), if_neg ht]; ring
      rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5, hterm 6, hterm 7]
      have hnum :
          2 * (if (idx / S).testBit 0 = true then 2 ^ 0 else 0) * lane X idx +
          2 * (if (idx / S).testBit 1 = true then 2 ^ 1 else 0) * lane X idx +
          2 * (if (idx / S).testBit 2 = true then 2 ^ 2 else 0) * lane X idx +
          2 * (if (idx / S).testBit 3 = true then 2 ^ 3 else 0) * lane X idx +
          2 * (if (idx / S).testBit 4 = true then 2 ^ 4 else 0) * lane X idx +
          2 * (if (idx / S).testBit 5 = true then 2 ^ 5 else 0) * lane X idx +
          2 * (if (idx / S).testBit 6 = true then 2 ^ 6 else 0) * lane X idx +
          2 * (if (idx / S).testBit 7 = true then 2 ^ 7 else 0) * lane X idx =
          2 * ((if (idx / S).testBit 0 = true then 1 else 0) +
              (if (idx / S).testBit 1 = true then 2 else 0) +
              (if (idx / S).testBit 2 = true then 4 else 0) +
              (if (idx / S).testBit 3 = true then 8 else 0) +
              (if (idx / S).testBit 4 = true then 16 else 0) +
              (if (idx / S).testBit 5 = true then 32 else 0) +
              (if (idx / S).testBit 6 = true then 64 else 0) +
              (if (idx / S).testBit 7 = true then 128 else 0)) * lane X idx := by
        simp only [pow_zero, pow_one, Nat.reducePow]; ring
      rw [hnum, hsb]
    · rw [if_neg hvalid]
      have h0 : ∀ b, (if idx / S < R ∧ idx % S < R ∧ (idx / S).testBit b = true then
          2 ^ (b + 1) * lane X idx else 0) = 0 := fun b => if_neg (fun hh => hvalid ⟨hh.1, hh.2.1⟩)
      simp only [h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, add_zero]
  · intro k
    have h0 := hle_b 0 (by omega) k; have h1 := hle_b 1 (by omega) k
    have h2 := hle_b 2 (by omega) k; have h3 := hle_b 3 (by omega) k
    have h4 := hle_b 4 (by omega) k; have h5 := hle_b 5 (by omega) k
    have h6 := hle_b 6 (by omega) k; have h7 := hle_b 7 (by omega) k
    simp only [Nat.reduceAdd, Nat.reducePow] at h0 h1 h2 h3 h4 h5 h6 h7
    omega

private theorem lane_mulJp1 (Y : ℕ) (hY : ∀ idx, lane Y idx ≤ P) (idx : ℕ) :
    lane (mulJp1 mkMasks Y) idx =
      if idx / S < R ∧ idx % S < R then (idx % S + 1) * lane Y idx else 0 := by
  have hbit : ∀ b < 8, ∀ k,
      lane ((Y &&& jBitMask b) <<< b) k =
        if k / S < R ∧ k % S < R ∧ (k % S + 1).testBit b = true then
          2 ^ b * lane Y k
        else 0 := by
    intro b hb k
    have hbd : ∀ m, lane (Y &&& jBitMask b) m < 2 ^ (B - b) := by
      intro m
      rw [lane_and, lane_jBitMask b hb]
      split_ifs
      · rw [and_P_eq _ (hY m)]
        have := hY m
        have h31 : P < 2 ^ 31 := by decide
        have hpow : 2 ^ 31 ≤ 2 ^ (B - b) := Nat.pow_le_pow_right (by decide) (by unfold B; omega)
        omega
      · simp
    rw [lane_shiftLeft_small _ b (by unfold B; omega) hbd k, lane_and, lane_jBitMask b hb]
    split_ifs
    · rw [and_P_eq _ (hY k), Nat.shiftLeft_eq, mul_comm]
    · simp
  have hbit0 : ∀ k, lane (Y &&& jBitMask 0) k =
      if k / S < R ∧ k % S < R ∧ (k % S + 1).testBit 0 = true then 1 * lane Y k else 0 := by
    intro k; simpa using hbit 0 (by omega) k
  have hle_b : ∀ b < 8, ∀ k, lane ((Y &&& jBitMask b) <<< b) k ≤ 2 ^ b * P := by
    intro b hb k
    rw [hbit b hb k]
    split_ifs
    · exact Nat.mul_le_mul_left _ (hY k)
    · exact Nat.zero_le _
  have hle_0 : ∀ k, lane (Y &&& jBitMask 0) k ≤ P := by
    intro k; simpa using hle_b 0 (by omega) k
  unfold mulJp1 mkMasks
  dsimp only
  have h2P : 256 * P < 2 ^ B := by decide
  rw [lane_add8]
  · rw [hbit0, hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega),
      hbit 4 (by omega), hbit 5 (by omega), hbit 6 (by omega), hbit 7 (by omega)]
    by_cases hvalid : idx / S < R ∧ idx % S < R
    · rw [if_pos hvalid]
      have hj256 : idx % S + 1 < 256 := by unfold R at hvalid; omega
      have hsb := sum_bits_8 (idx % S + 1) hj256
      have hterm : ∀ b, (if idx / S < R ∧ idx % S < R ∧ (idx % S + 1).testBit b = true then
          2 ^ b * lane Y idx else 0) =
          (if (idx % S + 1).testBit b then 2 ^ b else 0) * lane Y idx := by
        intro b
        by_cases ht : (idx % S + 1).testBit b = true
        · rw [if_pos ⟨hvalid.1, hvalid.2, ht⟩, if_pos ht]
        · rw [if_neg (fun hh => ht hh.2.2), if_neg ht]; ring
      have hterm0 : (if idx / S < R ∧ idx % S < R ∧ (idx % S + 1).testBit 0 = true then
          1 * lane Y idx else 0) =
          (if (idx % S + 1).testBit 0 then 1 else 0) * lane Y idx := by
        simpa using hterm 0
      rw [hterm0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5, hterm 6, hterm 7]
      have hnum :
          (if (idx % S + 1).testBit 0 = true then 1 else 0) * lane Y idx +
          (if (idx % S + 1).testBit 1 = true then 2 ^ 1 else 0) * lane Y idx +
          (if (idx % S + 1).testBit 2 = true then 2 ^ 2 else 0) * lane Y idx +
          (if (idx % S + 1).testBit 3 = true then 2 ^ 3 else 0) * lane Y idx +
          (if (idx % S + 1).testBit 4 = true then 2 ^ 4 else 0) * lane Y idx +
          (if (idx % S + 1).testBit 5 = true then 2 ^ 5 else 0) * lane Y idx +
          (if (idx % S + 1).testBit 6 = true then 2 ^ 6 else 0) * lane Y idx +
          (if (idx % S + 1).testBit 7 = true then 2 ^ 7 else 0) * lane Y idx =
          ((if (idx % S + 1).testBit 0 = true then 1 else 0) +
            (if (idx % S + 1).testBit 1 = true then 2 else 0) +
            (if (idx % S + 1).testBit 2 = true then 4 else 0) +
            (if (idx % S + 1).testBit 3 = true then 8 else 0) +
            (if (idx % S + 1).testBit 4 = true then 16 else 0) +
            (if (idx % S + 1).testBit 5 = true then 32 else 0) +
            (if (idx % S + 1).testBit 6 = true then 64 else 0) +
            (if (idx % S + 1).testBit 7 = true then 128 else 0)) * lane Y idx := by
        simp only [pow_one, Nat.reducePow]; ring
      rw [hnum, hsb]
    · rw [if_neg hvalid]
      have h0 : ∀ b, (if idx / S < R ∧ idx % S < R ∧ (idx % S + 1).testBit b = true then
          2 ^ b * lane Y idx else 0) = 0 := fun b => if_neg (fun hh => hvalid ⟨hh.1, hh.2.1⟩)
      have h0' : (if idx / S < R ∧ idx % S < R ∧ (idx % S + 1).testBit 0 = true then
          1 * lane Y idx else 0) = 0 := by simpa using h0 0
      simp only [h0', h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, add_zero]
  · intro k
    have h0 := hle_0 k; have h1 := hle_b 1 (by omega) k
    have h2 := hle_b 2 (by omega) k; have h3 := hle_b 3 (by omega) k
    have h4 := hle_b 4 (by omega) k; have h5 := hle_b 5 (by omega) k
    have h6 := hle_b 6 (by omega) k; have h7 := hle_b 7 (by omega) k
    simp only [pow_one, Nat.reducePow] at h1 h2 h3 h4 h5 h6 h7
    omega

private theorem stepSWAR_valid (n X : ℕ) (hn : n < 300) (hv : ValidState n X) :
    ValidState (n + 1) (stepSWAR mkMasks n X) := by
  obtain ⟨hX, hX0, hXc⟩ := hv
  let t1 := (X <<< (B * S)) &&& pMask
  let t2 := ((X <<< (B * (S + 1))) &&& pMask) <<< 1
  let Y := (X >>> B) &&& pMask
  let t3 := mulJp1 mkMasks Y
  let t4 := mul2r mkMasks X
  let t5 := n * (X ^^^ pMask)
  have ht1_lane : ∀ k, lane t1 k =
      if k / S < R ∧ k % S < R then (if S ≤ k then lane X (k - S) else 0) else 0 := by
    intro k
    simp only [t1, lane_and, lane_pMask, lane_shiftLeft_mul]
    split_ifs <;> simp [and_P_eq _ (hX _)]
  have ht1_le : ∀ k, lane t1 k ≤ P := by
    intro k; rw [ht1_lane k]; split_ifs; exact hX _; omega; omega
  have ht2_pre : ∀ k, lane ((X <<< (B * (S + 1))) &&& pMask) k =
      if k / S < R ∧ k % S < R then (if S + 1 ≤ k then lane X (k - (S + 1)) else 0) else 0 := by
    intro k
    rw [lane_and, lane_pMask, lane_shiftLeft_mul]
    split_ifs <;> simp [and_P_eq _ (hX _)]
  have ht2_lane : ∀ k, lane t2 k =
      2 * (if k / S < R ∧ k % S < R then (if S + 1 ≤ k then lane X (k - (S + 1)) else 0) else 0) := by
    intro k
    have hbd : ∀ m, lane ((X <<< (B * (S + 1))) &&& pMask) m < 2 ^ (B - 1) := by
      intro m
      rw [ht2_pre m]
      have hP43 : P < 2 ^ (B - 1) := by decide
      split_ifs
      · exact lt_of_le_of_lt (hX _) hP43
      · decide
      · decide
    dsimp only [t2]
    rw [lane_shiftLeft_small _ 1 (by decide) hbd k, ht2_pre k, Nat.shiftLeft_eq, pow_one, mul_comm]
  have ht2_le : ∀ k, lane t2 k ≤ 2 * P := by
    intro k; rw [ht2_lane k]; split_ifs; exact Nat.mul_le_mul_left 2 (hX _); omega; omega
  have hY_lane : ∀ k, lane Y k = if k / S < R ∧ k % S < R then lane X (k + 1) else 0 := by
    intro k
    simp only [Y, lane_and, lane_pMask, lane_shiftRight_B]
    split_ifs
    · exact and_P_eq _ (hX _)
    · simp
  have hY_le : ∀ k, lane Y k ≤ P := by
    intro k; rw [hY_lane k]; split_ifs; exact hX _; omega
  have ht3_lane : ∀ k, lane t3 k =
      if k / S < R ∧ k % S < R then (k % S + 1) * lane X (k + 1) else 0 := by
    intro k
    dsimp only [t3]
    rw [lane_mulJp1 Y hY_le k, hY_lane k]
    split_ifs <;> simp
  have ht3_le : ∀ k, lane t3 k ≤ 150 * P := by
    intro k
    rw [ht3_lane k]
    split_ifs with h
    · have : k % S + 1 ≤ 150 := by unfold R at h; omega
      exact Nat.mul_le_mul this (hX _)
    · omega
  have ht4_lane : ∀ k, lane t4 k =
      if k / S < R ∧ k % S < R then 2 * (k / S) * lane X k else 0 :=
    lane_mul2r X hX
  have ht4_le : ∀ k, lane t4 k ≤ 298 * P := by
    intro k
    rw [ht4_lane k]
    split_ifs with h
    · have : 2 * (k / S) ≤ 298 := by unfold R at h; omega
      exact Nat.mul_le_mul this (hX _)
    · omega
  have ht5_pre : ∀ k, lane (X ^^^ pMask) k =
      if k / S < R ∧ k % S < R then P - lane X k else 0 := by
    intro k
    rw [lane_xor, lane_pMask]
    split_ifs with h
    · exact xor_P_eq _ (hX k)
    · rw [hX0 k h]; simp
  have ht5_lane : ∀ k, lane t5 k =
      n * (if k / S < R ∧ k % S < R then P - lane X k else 0) := by
    intro k
    dsimp only [t5]
    rw [lane_mul n (X ^^^ pMask) (fun m => by
      rw [ht5_pre m]
      have h300P : 300 * P < 2 ^ B := by decide
      split_ifs
      · exact lt_of_le_of_lt (Nat.mul_le_mul (le_of_lt hn) (Nat.sub_le P _)) h300P
      · simp) k, ht5_pre k]
  have ht5_le : ∀ k, lane t5 k ≤ 299 * P := by
    intro k
    rw [ht5_lane k]
    split_ifs
    · exact Nat.mul_le_mul (by omega) (Nat.sub_le P _)
    · simp
  have h800P : 800 * P < 2 ^ 41 := by decide
  have h41B : 2 ^ 41 < 2 ^ B := by decide
  have hU_lane : ∀ k, lane (t1 + t2 + t3 + t4 + t5) k =
      lane t1 k + lane t2 k + lane t3 k + lane t4 k + lane t5 k := fun k =>
    lane_add5 t1 t2 t3 t4 t5 (fun m => by
      have := ht1_le m; have := ht2_le m; have := ht3_le m;
      have := ht4_le m; have := ht5_le m; omega) k
  have hU_bound : ∀ k, lane (t1 + t2 + t3 + t4 + t5) k < 2 ^ 41 := by
    intro k
    rw [hU_lane k]
    have := ht1_le k; have := ht2_le k; have := ht3_le k; have := ht4_le k; have := ht5_le k
    omega
  have hfold := fun idx => lane_foldM (t1 + t2 + t3 + t4 + t5) hU_bound idx
  change ValidState (n + 1) (foldM mkMasks (t1 + t2 + t3 + t4 + t5))
  refine ⟨fun idx => (hfold idx).1, fun idx hbad => (hfold idx).2.1 hbad, ?_⟩
  intro r hr j hj
  let idx := S * r + j
  have hdiv : idx / S = r := by
    dsimp only [idx]
    rw [Nat.mul_add_div (by decide : 0 < S), Nat.div_eq_of_lt (by unfold R S at *; omega), add_zero]
  have hmod : idx % S = j := by
    dsimp only [idx]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by unfold R S at *; omega)]
  have hvalid : idx / S < R ∧ idx % S < R := ⟨by omega, by omega⟩
  have hstep_mod := (hfold idx).2.2 hvalid
  apply hstep_mod.trans
  rw [hU_lane idx, ht1_lane idx, ht2_lane idx, ht3_lane idx, ht4_lane idx, ht5_lane idx,
    if_pos hvalid, if_pos hvalid, if_pos hvalid, if_pos hvalid, if_pos hvalid, hdiv, hmod]
  simp only [c]
  have hA : ((if S ≤ idx then lane X (idx - S) else 0 : ℕ) : ℤ) ≡
      c n (2 * (r : ℤ) - ((n + 1 : ℕ) : ℤ) - 1) j [ZMOD (P : ℤ)] := by
    cases r with
    | zero =>
      have hlt : ¬ S ≤ S * 0 + j := by unfold R S at *; omega
      rw [if_neg hlt]
      have hz : c n (2 * ((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) - 1) j = 0 :=
        c_eq_zero_of_lt_neg n _ j (by omega)
      rw [hz]; rfl
    | succ r' =>
      have hge : S ≤ S * (r' + 1) + j := by unfold S; omega
      rw [if_pos hge, show S * (r' + 1) + j - S = S * r' + j by unfold S; omega]
      have harg : 2 * ((r' + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) - 1 = 2 * (r' : ℤ) - (n : ℤ) := by
        push_cast; ring
      rw [harg]
      exact hXc r' (by omega) j hj
  have hB : ((2 * (if S + 1 ≤ idx then lane X (idx - (S + 1)) else 0) : ℕ) : ℤ) ≡
      (if j = 0 then 0 else 2 * c n (2 * (r : ℤ) - ((n + 1 : ℕ) : ℤ) - 1) (j - 1)) [ZMOD (P : ℤ)] := by
    cases j with
    | zero =>
      rw [if_pos rfl]
      by_cases hge : S + 1 ≤ S * r + 0
      · rw [if_pos hge]
        have hr2 : 2 ≤ r := by unfold S at hge; omega
        have hbad : ¬ ((S * r + 0 - (S + 1)) / S < R ∧ (S * r + 0 - (S + 1)) % S < R) := by
          have heq : S * r + 0 - (S + 1) = S * (r - 2) + (S - 1) := by unfold S; omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide : S - 1 < S)]
          unfold R S; omega
        rw [hX0 _ hbad]; rfl
      · rw [if_neg hge]; rfl
    | succ j' =>
      rw [if_neg (Nat.succ_ne_zero j'), Nat.add_sub_cancel]
      cases r with
      | zero =>
        have hlt : ¬ S + 1 ≤ S * 0 + (j' + 1) := by unfold R S at *; omega
        rw [if_neg hlt]
        have hz : c n (2 * ((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) - 1) j' = 0 :=
          c_eq_zero_of_lt_neg n _ j' (by omega)
        rw [hz]; simp
      | succ r' =>
        have hge : S + 1 ≤ S * (r' + 1) + (j' + 1) := by unfold S; omega
        rw [if_pos hge, show S * (r' + 1) + (j' + 1) - (S + 1) = S * r' + j' by unfold S; omega]
        have harg : 2 * ((r' + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) - 1 = 2 * (r' : ℤ) - (n : ℤ) := by
          push_cast; ring
        rw [harg, Nat.cast_mul, Nat.cast_ofNat]
        exact (hXc r' (by omega) j' (by omega)).mul_left 2
  have hC : (((j + 1) * lane X (idx + 1) : ℕ) : ℤ) ≡
      ((j : ℤ) + 1) * c n (2 * (r : ℤ) - ((n + 1 : ℕ) : ℤ) + 1) (j + 1) [ZMOD (P : ℤ)] := by
    have harg : 2 * (r : ℤ) - ((n + 1 : ℕ) : ℤ) + 1 = 2 * (r : ℤ) - (n : ℤ) := by push_cast; ring
    rw [harg]
    by_cases hj1 : j + 1 < R
    · rw [show idx + 1 = S * r + (j + 1) by dsimp only [idx]; omega, Nat.cast_mul]
      push_cast
      exact (hXc r hr (j + 1) hj1).mul_left ((j : ℤ) + 1)
    · have hj_eq : j = 149 := by unfold R at *; omega
      have hbad : ¬ ((idx + 1) / S < R ∧ (idx + 1) % S < R) := by
        dsimp only [idx]
        rw [hj_eq, show S * r + 149 + 1 = S * r + 150 by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by decide : 150 < S)]
        unfold R; omega
      rw [hX0 _ hbad, mul_zero]
      have hz : c n (2 * (r : ℤ) - (n : ℤ)) (j + 1) = 0 :=
        c_eq_zero_of_two_j_gt n _ _ (by unfold R at *; omega)
      rw [hz, mul_zero]; rfl
  have hD : ((2 * r * lane X idx + n * (P - lane X idx) : ℕ) : ℤ) ≡
      (2 * (r : ℤ) - ((n + 1 : ℕ) : ℤ) + 1) * c n (2 * (r : ℤ) - ((n + 1 : ℕ) : ℤ) + 1) j [ZMOD (P : ℤ)] := by
    have harg : 2 * (r : ℤ) - ((n + 1 : ℕ) : ℤ) + 1 = 2 * (r : ℤ) - (n : ℤ) := by push_cast; ring
    rw [harg]
    have hsub : ((P - lane X idx : ℕ) : ℤ) = (P : ℤ) - (lane X idx : ℤ) := Int.ofNat_sub (hX idx)
    have hcast : ((2 * r * lane X idx + n * (P - lane X idx) : ℕ) : ℤ) =
        (2 * (r : ℤ) - (n : ℤ)) * (lane X idx : ℤ) + (n : ℤ) * (P : ℤ) := by
      push_cast [hsub]; ring
    rw [hcast]
    have hdrop : (2 * (r : ℤ) - (n : ℤ)) * (lane X idx : ℤ) + (n : ℤ) * (P : ℤ) ≡
        (2 * (r : ℤ) - (n : ℤ)) * (lane X idx : ℤ) [ZMOD (P : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-(n : ℤ), by ring⟩
    exact hdrop.trans ((hXc r hr j hj).mul_left _)
  have hsum_cast :
      (((if S ≤ idx then lane X (idx - S) else 0) +
        2 * (if S + 1 ≤ idx then lane X (idx - (S + 1)) else 0) +
        (j + 1) * lane X (idx + 1) +
        2 * r * lane X idx + n * (P - lane X idx) : ℕ) : ℤ) =
      ((if S ≤ idx then lane X (idx - S) else 0 : ℕ) : ℤ) +
      ((2 * r * lane X idx + n * (P - lane X idx) : ℕ) : ℤ) +
      (((j + 1) * lane X (idx + 1) : ℕ) : ℤ) +
      ((2 * (if S + 1 ≤ idx then lane X (idx - (S + 1)) else 0) : ℕ) : ℤ) := by
    push_cast; ring
  rw [hsum_cast]
  exact ((hA.add hD).add hC).add hB

private def IsHole (m r k : ℕ) : Prop :=
  m % 2 = 1 ∧ 1 ≤ r ∧ 2 * r + 3 ≤ m ∧ m ≤ 4 * r + 1 ∧ r % 2 = 0 ∧ 2 * k = 4 * r + 1 - m

private def lastOdd (n : ℕ) : ℕ :=
  if n % 2 = 1 then n else n - 1

private theorem rowBit31_testBit (m : ℕ) :
    rowBit31.testBit m = (decide (m / B < 256) && decide (m % B = 31)) := by
  unfold rowBit31
  rw [repPow2_testBit B (by decide) (1 <<< 31) (by decide) 8 m,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : m % B = 31
  · rw [decide_eq_true h, decide_eq_true h.symm]; rfl
  · rw [decide_eq_false h, decide_eq_false (show ¬ 31 = m % B from fun hh => h hh.symm)]; rfl

private theorem runLoop_sound :
    ∀ (rem n X tri hole : ℕ),
      n + rem ≤ 300 →
      ValidState n X →
      (∀ bit, tri.testBit bit = true ↔
        ∃ r k, 1 ≤ r ∧ 2 * r + 2 ≤ n ∧ k < r ∧ bit = B * (S * r + k) + 31) →
      (∀ bit, hole.testBit bit = true →
        ∃ r k, IsHole (lastOdd n) r k ∧ bit = B * (S * r + k) + 31) →
      runLoop mkMasks rem n X tri hole = true →
      ∀ n', n < n' → n' ≤ n + rem →
        ∀ r k, 1 ≤ r → 2 * r + 2 ≤ n' → k < r →
          ¬ IsHole n' r k →
          c n' (2 * (r : ℤ) - (n' : ℤ)) k ≠ 0
  | 0, n, _, _, _, _, _, _, _, _, n', h1, h2, _, _, _, _, _, _ => by omega
  | rem + 1, n, X, tri, hole, hle, hv, htri, hhole, hrun, n', hgt, hn'le, r, k, hr1, h2r, hkr, hnohole => by
    simp only [runLoop, Bool.and_eq_true, decide_eq_true_eq] at hrun
    obtain ⟨hnz_eq, hrest⟩ := hrun
    have hv' : ValidState (n + 1) (stepSWAR mkMasks n X) := stepSWAR_valid n X (by omega) hv
    let tri' :=
      if 4 ≤ n + 1 ∧ (n + 1) % 2 = 0 then
        let rNew := (n + 1 - 2) / 2
        tri ||| ((rowBit31 &&& ((1 <<< (B * rNew)) - 1)) <<< (B * S * rNew))
      else
        tri
    have htri' : ∀ bit, tri'.testBit bit = true ↔
        ∃ r0 k0, 1 ≤ r0 ∧ 2 * r0 + 2 ≤ n + 1 ∧ k0 < r0 ∧ bit = B * (S * r0 + k0) + 31 := by
      intro bit
      dsimp only [tri']
      split_ifs with hcond
      · set rNew := (n + 1 - 2) / 2 with hrNew_def
        have hrNew_eq : 2 * rNew + 2 = n + 1 := by omega
        have hrNew_ge : 1 ≤ rNew := by omega
        have hrNew_lt : rNew < 256 := by omega
        rw [Nat.testBit_or, Bool.or_eq_true, htri bit]
        constructor
        · rintro (⟨r0, k0, h1, h2, h3, h4⟩ | hnew)
          · exact ⟨r0, k0, h1, by omega, h3, h4⟩
          · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hnew
            obtain ⟨hge, hsub⟩ := hnew
            rw [Nat.testBit_and, rowBit31_testBit, Nat.shiftLeft_eq, one_mul,
              Nat.testBit_two_pow_sub_one, Bool.and_eq_true, Bool.and_eq_true,
              decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hsub
            obtain ⟨⟨_, hmod31⟩, hlt_row⟩ := hsub
            set m := bit - B * S * rNew with hm_def
            have hk0_lt : m / B < rNew := by
              by_contra hge_k
              have := Nat.mul_le_mul_left B (by omega : rNew ≤ m / B)
              have hdm := Nat.div_add_mod m B
              omega
            have hbit_eq : bit = B * (S * rNew + m / B) + 31 := by
              have hdm := Nat.div_add_mod m B
              have hB : B * (S * rNew + m / B) = B * S * rNew + B * (m / B) := by ring
              omega
            exact ⟨rNew, m / B, hrNew_ge, by omega, hk0_lt, hbit_eq⟩
        · rintro ⟨r0, k0, h1, h2, h3, h4⟩
          by_cases hprev : 2 * r0 + 2 ≤ n
          · left; exact ⟨r0, k0, h1, hprev, h3, h4⟩
          · right
            have hr0_eq : r0 = rNew := by omega
            subst hr0_eq
            rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
            have hge : B * S * rNew ≤ bit := by
              rw [h4]
              have : B * (S * rNew + k0) = B * S * rNew + B * k0 := by ring
              omega
            refine ⟨hge, ?_⟩
            have hsub_eq : bit - B * S * rNew = B * k0 + 31 := by
              rw [h4]
              have : B * (S * rNew + k0) = B * S * rNew + B * k0 := by ring
              omega
            rw [hsub_eq, Nat.testBit_and, rowBit31_testBit, Nat.shiftLeft_eq, one_mul,
              Nat.testBit_two_pow_sub_one, Bool.and_eq_true, Bool.and_eq_true,
              decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
            have hdivB : (B * k0 + 31) / B = k0 := by
              rw [Nat.mul_add_div (by decide : 0 < B), Nat.div_eq_of_lt (by decide : 31 < B), add_zero]
            have hmodB : (B * k0 + 31) % B = 31 := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide : 31 < B)]
            have hlt_row : B * k0 + 31 < B * rNew := by
              have hB1 : B * (k0 + 1) ≤ B * rNew := Nat.mul_le_mul_left B h3
              rw [mul_add, mul_one] at hB1
              unfold B at *; omega
            exact ⟨⟨by rw [hdivB]; omega, hmodB⟩, hlt_row⟩
      · rw [htri bit]
        constructor
        · rintro ⟨r0, k0, h1, h2, h3, h4⟩
          exact ⟨r0, k0, h1, by omega, h3, h4⟩
        · rintro ⟨r0, k0, h1, h2, h3, h4⟩
          have hprev : 2 * r0 + 2 ≤ n := by omega
          exact ⟨r0, k0, h1, hprev, h3, h4⟩
    let hole' :=
      if (n + 1) % 2 = 1 then
        let h1 := (hole >>> B) &&& tri'
        if 7 ≤ n + 1 ∧ (n + 1) % 4 = 3 then
          let rH := (n + 1 - 3) / 2
          h1 ||| (1 <<< (B * (S * rH + (rH - 1)) + 31))
        else
          h1
      else
        hole
    have hhole' : ∀ bit, hole'.testBit bit = true →
        ∃ r0 k0, IsHole (lastOdd (n + 1)) r0 k0 ∧ bit = B * (S * r0 + k0) + 31 := by
      intro bit hb
      dsimp only [hole'] at hb
      split_ifs at hb with hodd hnew
      · have hlo : lastOdd (n + 1) = n + 1 := by unfold lastOdd; rw [if_pos hodd]
        rw [hlo]
        rw [Nat.testBit_or, Bool.or_eq_true] at hb
        rcases hb with hshift | hbit1
        · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hshift
          obtain ⟨hprev, htr⟩ := hshift
          obtain ⟨r0, k0, his, hbit_prev⟩ := hhole (B + bit) hprev
          obtain ⟨r1, k1, hr1', h2r1', hk1', hbit_tri⟩ := (htri' bit).mp htr
          have hlo_n : lastOdd n = n - 1 := by unfold lastOdd; rw [if_neg (by omega)]
          rw [hlo_n] at his
          have hn_ge2 : 2 ≤ n := by unfold IsHole at his; omega
          have hk0_pos : 1 ≤ k0 := by
            by_contra hk00
            have hk0_eq : k0 = 0 := by omega
            subst hk0_eq
            rw [add_zero] at hbit_prev
            have h1 : B * (S * r1 + k1) + B = B * (S * r0) := by omega
            have h2 : S * r1 + k1 + 1 = S * r0 := by unfold B at h1; omega
            have hmod := congrArg (· % S) h2
            rw [Nat.mul_mod_right, add_assoc, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by unfold S; omega : k1 + 1 < S)] at hmod
            omega
          refine ⟨r0, k0 - 1, ?_, ?_⟩
          · unfold IsHole at his ⊢
            omega
          · have : B * (S * r0 + k0) = B * (S * r0 + (k0 - 1)) + B := by
              have : S * r0 + k0 = S * r0 + (k0 - 1) + 1 := by omega
              rw [this, mul_add, mul_one]
            omega
        · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hbit1
          set rH := (n + 1 - 3) / 2
          refine ⟨rH, rH - 1, ?_, hbit1.symm⟩
          unfold IsHole
          omega
      · have hlo : lastOdd (n + 1) = n + 1 := by unfold lastOdd; rw [if_pos hodd]
        rw [hlo]
        rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hb
        obtain ⟨hprev, htr⟩ := hb
        obtain ⟨r0, k0, his, hbit_prev⟩ := hhole (B + bit) hprev
        obtain ⟨r1, k1, hr1', h2r1', hk1', hbit_tri⟩ := (htri' bit).mp htr
        have hlo_n : lastOdd n = n - 1 := by unfold lastOdd; rw [if_neg (by omega)]
        rw [hlo_n] at his
        have hn_ge2 : 2 ≤ n := by unfold IsHole at his; omega
        have hk0_pos : 1 ≤ k0 := by
          by_contra hk00
          have hk0_eq : k0 = 0 := by omega
          subst hk0_eq
          rw [add_zero] at hbit_prev
          have h1 : B * (S * r1 + k1) + B = B * (S * r0) := by omega
          have h2 : S * r1 + k1 + 1 = S * r0 := by unfold B at h1; omega
          have hmod := congrArg (· % S) h2
          rw [Nat.mul_mod_right, add_assoc, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by unfold S; omega : k1 + 1 < S)] at hmod
          omega
        refine ⟨r0, k0 - 1, ?_, ?_⟩
        · unfold IsHole at his ⊢
          omega
        · have : B * (S * r0 + k0) = B * (S * r0 + (k0 - 1)) + B := by
            have : S * r0 + k0 = S * r0 + (k0 - 1) + 1 := by omega
            rw [this, mul_add, mul_one]
          omega
      · have hlo : lastOdd (n + 1) = lastOdd n := by
          unfold lastOdd
          rw [if_neg hodd, if_pos (by omega), Nat.add_sub_cancel]
        rw [hlo]
        exact hhole bit hb
    by_cases heq : n' = n + 1
    · subst heq
      let idx := S * r + k
      let bit := B * idx + 31
      have htri_bit : tri'.testBit bit = true := (htri' bit).mpr ⟨r, k, hr1, h2r, hkr, rfl⟩
      have hchk_bit : (if (n + 1) % 2 = 1 then tri' ^^^ hole' else tri').testBit bit = true := by
        split_ifs with hodd
        · have hhole_false : hole'.testBit bit = false := by
            by_contra hht
            have hht' : hole'.testBit bit = true := Bool.eq_true_of_not_eq_false hht
            obtain ⟨r0, k0, his, hbit_eq⟩ := hhole' bit hht'
            have hlo : lastOdd (n + 1) = n + 1 := by unfold lastOdd; rw [if_pos hodd]
            rw [hlo] at his
            have hidx_eq : S * r + k = S * r0 + k0 := by
              dsimp only [bit, idx] at hbit_eq; unfold B at hbit_eq; omega
            have hk_lt_S : k < S := by unfold S; omega
            have hk0_lt_S : k0 < S := by unfold IsHole at his; unfold S; omega
            have hr_eq : r = r0 := by
              have h1 := congrArg (· / S) hidx_eq
              rw [Nat.mul_add_div (by decide : 0 < S), Nat.div_eq_of_lt hk_lt_S,
                Nat.mul_add_div (by decide : 0 < S), Nat.div_eq_of_lt hk0_lt_S] at h1
              omega
            have hk_eq : k = k0 := by subst hr_eq; omega
            subst hr_eq; subst hk_eq
            exact hnohole his
          rw [Nat.testBit_xor, htri_bit, hhole_false]; rfl
        · exact htri_bit
      have hnz_bit : (((stepSWAR mkMasks n X + pMask) &&&
          ((stepSWAR mkMasks n X ^^^ pMask) + pMask))).testBit bit = true := by
        have h1 := congrArg (fun z => z.testBit bit) hnz_eq
        change (((stepSWAR mkMasks n X + pMask) &&&
            ((stepSWAR mkMasks n X ^^^ pMask) + pMask)) &&&
            (if (n + 1) % 2 = 1 then tri' ^^^ hole' else tri')).testBit bit =
            (if (n + 1) % 2 = 1 then tri' ^^^ hole' else tri').testBit bit at h1
        rw [Nat.testBit_and, hchk_bit, Bool.and_true] at h1
        exact h1
      rw [Nat.testBit_and, Bool.and_eq_true] at hnz_bit
      obtain ⟨hb1, hb2⟩ := hnz_bit
      have hv_le : ∀ m, lane (stepSWAR mkMasks n X) m ≤ P := hv'.1
      have hv_0 : ∀ m, ¬ (m / S < R ∧ m % S < R) → lane (stepSWAR mkMasks n X) m = 0 := hv'.2.1
      have hadd1 : ∀ m, lane (stepSWAR mkMasks n X) m + lane pMask m < 2 ^ B := by
        intro m; rw [lane_pMask]; have := hv_le m; unfold P B at *; split_ifs <;> omega
      have hxor_le : ∀ m, lane (stepSWAR mkMasks n X ^^^ pMask) m ≤ P := by
        intro m; rw [lane_xor, lane_pMask]; split_ifs with hm
        · rw [xor_P_eq _ (hv_le m)]; exact Nat.sub_le P _
        · rw [hv_0 m hm]; simp
      have hadd2 : ∀ m, lane (stepSWAR mkMasks n X ^^^ pMask) m + lane pMask m < 2 ^ B := by
        intro m; rw [lane_pMask]; have := hxor_le m; unfold P B at *; split_ifs <;> omega
      have hr_ltR : r < R := by unfold R; omega
      have hk_ltR : k < R := by unfold R; omega
      have hdiv : idx / S = r := by
        dsimp only [idx]; rw [Nat.mul_add_div (by decide : 0 < S),
          Nat.div_eq_of_lt (by unfold R S at *; omega), add_zero]
      have hmod : idx % S = k := by
        dsimp only [idx]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by unfold R S at *; omega)]
      have hvalid : idx / S < R ∧ idx % S < R := ⟨by omega, by omega⟩
      have hl1 : (lane (stepSWAR mkMasks n X) idx + P).testBit 31 = true := by
        have hEq : (stepSWAR mkMasks n X + pMask).testBit bit =
            (lane (stepSWAR mkMasks n X + pMask) idx).testBit 31 := by
          rw [lane_testBit, if_pos (by decide : 31 < B)]
        rw [lane_add idx _ _ hadd1, lane_pMask, if_pos hvalid] at hEq
        rw [← hEq]; exact hb1
      have hl2 : ((P - lane (stepSWAR mkMasks n X) idx) + P).testBit 31 = true := by
        have hEq : ((stepSWAR mkMasks n X ^^^ pMask) + pMask).testBit bit =
            (lane ((stepSWAR mkMasks n X ^^^ pMask) + pMask) idx).testBit 31 := by
          rw [lane_testBit, if_pos (by decide : 31 < B)]
        rw [lane_add idx _ _ hadd2, lane_xor, lane_pMask, if_pos hvalid, xor_P_eq _ (hv_le idx)] at hEq
        rw [← hEq]; exact hb2
      have hpos : 0 < lane (stepSWAR mkMasks n X) idx := by
        by_contra h0
        have heq0 : lane (stepSWAR mkMasks n X) idx = 0 := by omega
        rw [heq0, zero_add] at hl1
        have hlt31 : P < 2 ^ 31 := by decide
        rw [Nat.testBit_lt_two_pow hlt31] at hl1
        cases hl1
      have hltP : lane (stepSWAR mkMasks n X) idx < P := by
        by_contra hge
        have heqP : lane (stepSWAR mkMasks n X) idx = P := le_antisymm (hv_le idx) (by omega)
        rw [heqP, Nat.sub_self, zero_add] at hl2
        have hlt31 : P < 2 ^ 31 := by decide
        rw [Nat.testBit_lt_two_pow hlt31] at hl2
        cases hl2
      have hmod_c := hv'.2.2 r hr_ltR k hk_ltR
      intro hc0
      rw [hc0] at hmod_c
      have hdvd : (P : ℤ) ∣ ((lane (stepSWAR mkMasks n X) idx : ℕ) : ℤ) := by
        simpa using hmod_c.symm.dvd
      have hleP : P ≤ lane (stepSWAR mkMasks n X) idx :=
        Nat.le_of_dvd hpos (Int.natCast_dvd_natCast.mp hdvd)
      omega
    · exact runLoop_sound rem (n + 1) (stepSWAR mkMasks n X) tri' hole' (by omega) hv' htri' hhole' hrest
        n' (by omega) (by omega) r k hr1 h2r hkr hnohole

private theorem H1_proof : OMA.R_oeis_a290268_R1_H1_R1.H1 := by
  intro n hn300 i k hi2 hev h2k hnohole
  have hn_pos : 0 < n := by omega
  have hsum_pos : 2 ≤ (n : ℤ) + i := by omega
  let r : ℕ := (((n : ℤ) + i) / 2).toNat
  have hr_eq : 2 * (r : ℤ) = (n : ℤ) + i := by
    have hdiv : 2 * (((n : ℤ) + i) / 2) = (n : ℤ) + i := by omega
    have hnn : 0 ≤ ((n : ℤ) + i) / 2 := by omega
    have hr_to : (r : ℤ) = ((n : ℤ) + i) / 2 := Int.toNat_of_nonneg hnn
    omega
  have hi_eq : i = 2 * (r : ℤ) - (n : ℤ) := by omega
  have hr1 : 1 ≤ r := by omega
  have h2r : 2 * r + 2 ≤ n := by omega
  have hkr : k < r := by omega
  have hnohole' : ¬ IsHole n r k := by
    intro hh
    unfold IsHole at hh
    apply hnohole
    refine ⟨by omega, ?_, by omega, by omega, by omega⟩
    omega
  rw [hi_eq]
  have htri0 : ∀ bit, (0 : ℕ).testBit bit = true ↔
      ∃ r0 k0, 1 ≤ r0 ∧ 2 * r0 + 2 ≤ 0 ∧ k0 < r0 ∧ bit = B * (S * r0 + k0) + 31 := by
    intro bit
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro r0 k0 _ h2; omega
  have hhole0 : ∀ bit, (0 : ℕ).testBit bit = true →
      ∃ r0 k0, IsHole (lastOdd 0) r0 k0 ∧ bit = B * (S * r0 + k0) + 31 := by
    intro bit h; simp at h
  exact runLoop_sound 300 0 1 0 0 (by omega) valid_initial htri0 hhole0
    runLoop_ok n hn_pos hn300 r k hr1 h2r hkr hnohole'

end OMA.P_oeis_a290268_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a290268_R1_H1_R1.H1 :=
  OMA.P_oeis_a290268_R1_H1_R1_H1.H1_proof

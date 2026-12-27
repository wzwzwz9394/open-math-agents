import OMAReductions.R_oeis_a284024_R2

-- Step oeis-a284024.R2.H2: hypothesis H2 of reduction oeis-a284024.R2
-- Credit: @dchaplinsky
-- H2 := ∀ n : ℕ, 37 ≤ n → n%2=1 → cell 782 n 1 0 = true →     cell 782 (n+8) 1 0 = true → cell 782 (n+4) 1 0 = true

/-!
The local implication here is the interpolation principle of @ipt01titus.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/303067
We prove it for every odd starting time from 27 on. After reflection
and pairing, only 54 local updates and 25 axis values are needed.
The updates begin four generations before the first firing.

The axis and symmetry lemmas below are from @NOELOO6's reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284024.R1.lean#L22-L527 (via LTS Wiki)
The moving band and invariant there credit @qu1r0ra and @thehalvo.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/39638
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/136697
-/
namespace Gap75
open OMA.S_oeis_a284024 (cell)
namespace Rule782
open OMA.S_oeis_a284024 (cell)

private def SafeAxis : Prop :=
  ∀ t : ℕ, 22 ≤ t → cell 782 t 0 0 = true ∧ cell 782 t 2 0 = false

section

private def rule782 (c e w n s : Bool) : Bool :=
  match e.toNat + w.toNat + n.toNat + s.toNat with
  | 0 => c
  | 1 => true
  | 4 => true
  | _ => false

lemma rule782_eq (c e w n s : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      rule782 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

lemma cell_succ (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = rule782 (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := by
  exact rule782_eq _ _ _ _ _

lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [cell_succ, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rfl

private def bit782 (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1

/-! ### The grid up to `t = 22`

`gridRow t y` has bit `x` set when the canonical cell `(x, y)`, `y ≤ x`, is ON after `t` steps. -/

private def gridRow : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 1, 0 => 3 | 2, 0 => 7 | 3, 0 => 13 | 3, 1 => 4
  | 4, 0 => 25 | 4, 1 => 4 | 5, 0 => 59 | 5, 1 => 20 | 6, 0 => 127
  | 6, 1 => 22 | 6, 2 => 16 | 7, 0 => 215 | 7, 1 => 66 | 7, 2 => 56
  | 7, 3 => 16 | 8, 0 => 407 | 8, 1 => 72 | 8, 2 => 40 | 8, 3 => 24
  | 9, 0 => 957 | 9, 1 => 328 | 9, 2 => 32 | 9, 3 => 24 | 10, 0 => 2029
  | 10, 1 => 328 | 10, 2 => 288 | 10, 3 => 16 | 11, 0 => 3429 | 11, 1 => 1112
  | 11, 2 => 936 | 11, 3 => 272 | 12, 0 => 6437 | 12, 1 => 1136 | 12, 2 => 696
  | 12, 3 => 280 | 12, 4 => 256 | 13, 0 => 15245 | 13, 1 => 5476 | 13, 2 => 656
  | 13, 3 => 264 | 13, 4 => 896 | 13, 5 => 256 | 14, 0 => 32665 | 14, 1 => 6116
  | 14, 2 => 5008 | 14, 3 => 264 | 14, 4 => 1984 | 14, 5 => 256 | 14, 6 => 256
  | 15, 0 => 55067 | 15, 1 => 17316 | 15, 2 => 14608 | 15, 3 => 5192 | 15, 4 => 3424
  | 15, 5 => 1088 | 15, 6 => 896 | 15, 7 => 256 | 16, 0 => 103967 | 16, 1 => 18854
  | 16, 2 => 10576 | 16, 3 => 7880 | 16, 4 => 2336 | 16, 5 => 1120 | 16, 6 => 704
  | 16, 7 => 384 | 17, 0 => 245271 | 17, 1 => 84130 | 17, 2 => 8656 | 17, 3 => 7048
  | 17, 4 => 2336 | 17, 5 => 1312 | 17, 6 => 576 | 17, 7 => 384 | 18, 0 => 518935
  | 18, 1 => 84640 | 18, 2 => 73936 | 18, 3 => 4904 | 18, 4 => 2144 | 18, 5 => 1408
  | 18, 6 => 576 | 18, 7 => 256 | 19, 0 => 876821 | 19, 1 => 285348 | 19, 2 => 239728
  | 19, 3 => 71464 | 19, 4 => 2624 | 19, 5 => 1408 | 19, 6 => 576 | 19, 7 => 256
  | 20, 0 => 1646865 | 20, 1 => 291500 | 20, 2 => 178544 | 20, 3 => 73128 | 20, 4 => 69184
  | 20, 5 => 1920 | 20, 6 => 576 | 20, 7 => 256 | 21, 0 => 3899667 | 21, 1 => 1402812
  | 21, 2 => 168432 | 21, 3 => 67816 | 21, 4 => 230464 | 21, 5 => 66176 | 21, 6 => 576
  | 21, 7 => 256 | 22, 0 => 8355843 | 22, 1 => 1568022 | 22, 2 => 1283232 | 22, 3 => 67656
  | 22, 4 => 508992 | 22, 5 => 66176 | 22, 6 => 67136 | 22, 7 => 256
  | _, _ => 0

private def gridVal (t i j : ℕ) : Bool :=
  if t < i + j then false else bit782 (gridRow t (min i j)) (max i j)

lemma gridVal_symm (t i j : ℕ) : gridVal t j i = gridVal t i j := by
  simp only [gridVal, Nat.add_comm j i, min_comm j i, max_comm j i]

private def stepGridVal (t i j : ℕ) : Bool :=
  rule782
    (gridVal t i j)
    (gridVal t (i + 1) j)
    (gridVal t (if i = 0 then 1 else i - 1) j)
    (gridVal t i (j + 1))
    (gridVal t i (if j = 0 then 1 else j - 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0 :
    ∀ t : Fin 8, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 1 → j.val ≤ i.val →
      stepGridVal (t.val) i.val j.val = gridVal (t.val + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep1 :
    ∀ t : Fin 7, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 8 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 8) i.val j.val = gridVal (t.val + 8 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep2 :
    ∀ t : Fin 4, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 15 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 15) i.val j.val = gridVal (t.val + 15 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep3 :
    ∀ t : Fin 3, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 19 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 19) i.val j.val = gridVal (t.val + 19 + 1) i.val j.val := by
  decide

lemma gridVal_step_ok (t i j : ℕ) (ht : t < 22) (hij : i + j ≤ t + 1) (hji : j ≤ i) :
    stepGridVal t i j = gridVal (t + 1) i j := by
  have hi : i < 23 := by omega
  have hj : j < 12 := by omega
  by_cases h0 : t < 8
  · exact gridStep0 ⟨t, h0⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h1 : t < 15
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 8 := ⟨t - 8, by omega⟩
    exact gridStep1 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h2 : t < 19
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 15 := ⟨t - 15, by omega⟩
    exact gridStep2 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 19 := ⟨t - 19, by omega⟩
  exact gridStep3 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji

lemma natAbs_sub_one (k : ℕ) :
    ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
  cases k with
  | zero => rfl
  | succ k => simp

lemma cell_eq_gridVal (t : ℕ) (ht : t ≤ 22) (i j : ℤ) :
    cell 782 t i j = gridVal t i.natAbs j.natAbs := by
  induction t generalizing i j with
  | zero =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases h : 0 < x + y
    · rw [cell_outside 0 (x : ℤ) (y : ℤ) (by simpa using h)]
      simp [gridVal, h]
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      rw [hx, hy]
      decide
  | succ t ih =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases hout : t + 1 < x + y
    · rw [cell_outside (t + 1) (x : ℤ) (y : ℤ) (by simpa using hout)]
      simp [gridVal, hout]
    · have hle : x + y ≤ t + 1 := by omega
      suffices step : ∀ u v : ℕ, u + v ≤ t + 1 → v ≤ u →
          cell 782 (t + 1) (u : ℤ) (v : ℤ) = gridVal (t + 1) u v by
        rcases le_total y x with hyx | hxy
        · exact step x y hle hyx
        · rw [← cell_swap, ← gridVal_symm]
          exact step y x (by omega) hxy
      intro u v huv hvu
      rw [cell_succ, ih (by omega), ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
      have hu1 : ((u : ℤ) + 1).natAbs = u + 1 := by omega
      have hv1 : ((v : ℤ) + 1).natAbs = v + 1 := by omega
      simp only [Int.natAbs_natCast, hu1, hv1, natAbs_sub_one]
      exact gridVal_step_ok t u v (by omega) huv hvu

/-! ### The edge band, for `t ≥ 22`

Bit `e` of `bandRow r y` is the cell `(t + 1 - e - y, y)` for any `t ≥ 22` with `t % 8 = r`
(`e + 2y ≤ 16`). `tv r y k` reads it at `k = e + 2`, and is OFF for `k < 2` (outside the
diamond). -/

private def bandRow : ℕ → ℕ → ℕ
  | 0, 0 => 422 | 0, 1 => 11044 | 0, 2 => 6804 | 0, 3 => 444 | 0, 4 => 292
  | 0, 5 => 68 | 0, 6 => 20 | 0, 7 => 4 | 1, 0 => 1006 | 1, 1 => 21578
  | 1, 2 => 5896 | 1, 3 => 472 | 1, 4 => 72 | 1, 5 => 40 | 1, 6 => 8
  | 2, 0 => 3454 | 2, 1 => 10900 | 2, 2 => 3090 | 2, 3 => 400 | 2, 4 => 16
  | 2, 5 => 80 | 2, 6 => 16 | 3, 0 => 4310 | 3, 1 => 21922 | 3, 2 => 4270
  | 3, 3 => 930 | 3, 4 => 160 | 3, 5 => 32 | 4, 0 => 8486 | 4, 1 => 10692
  | 4, 2 => 2516 | 4, 3 => 1476 | 4, 4 => 450 | 4, 5 => 64 | 5, 0 => 16622
  | 5, 1 => 31146 | 5, 2 => 4392 | 5, 3 => 264 | 5, 4 => 270 | 5, 5 => 2
  | 6, 0 => 510 | 6, 1 => 23540 | 6, 2 => 2674 | 6, 3 => 528 | 6, 4 => 62
  | 6, 5 => 4 | 6, 6 => 2 | 7, 0 => 470 | 7, 1 => 5570 | 7, 2 => 7246
  | 7, 3 => 1162 | 7, 4 => 214 | 7, 5 => 34 | 7, 6 => 14 | 7, 7 => 2
  | _, _ => 0

private def tv (r y k : ℕ) : Bool := if k < 2 then false else bit782 (bandRow r y) (k - 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert : ∀ r : Fin 8, ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
    rule782 (tv r.val y.val (e.val + 1)) (tv r.val y.val e.val) (tv r.val y.val (e.val + 2))
      (tv r.val (y.val + 1) e.val)
      (if y.val = 0 then tv r.val 1 e.val else tv r.val (y.val - 1) (e.val + 2)) =
    tv ((r.val + 1) % 8) y.val (e.val + 2) := by
  decide

lemma tvEdge : ∀ r : Fin 8, tv r.val 0 17 = false ∧ tv r.val 0 18 = false := by
  decide

/-- The band at time `t`, read in the frame moving with the front. -/
private def Inv (t : ℕ) : Prop :=
  ∀ (x j : ℤ) (y k : ℕ), j = y → x + y + k = t + 3 → k + 2 * y ≤ 18 →
    cell 782 t x j = tv (t % 8) y k

/-- The axis between the core and the band is OFF. -/
private def Mid (t : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

lemma inv_small (t : ℕ) (ht : 8 ≤ t) (x j : ℤ) (y k : ℕ) (hj : j = y)
    (hx : x + y + k = t + 3) (hb : k + 2 * y ≤ 18) (hk : k < 2) : cell 782 t x j = false :=
  cell_outside t x j (by subst hj; omega)

lemma inv_step (t : ℕ) (ht : 22 ≤ t) (ih : Inv t) : Inv (t + 1) := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small (t + 1) (by omega) x j y k hj (by omega) hb hk]
    simp [tv, hk]
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  subst hj
  rw [cell_succ]
  have h1 := ih x y y (e + 1) rfl (by omega) (by omega)
  have h2 := ih (x + 1) y y e rfl (by omega) (by omega)
  have h3 := ih (x - 1) y y (e + 2) rfl (by omega) (by omega)
  have h4 := ih x ((y : ℤ) + 1) (y + 1) e (by omega) (by omega) (by omega)
  have h5 : cell 782 t x ((y : ℤ) - 1) =
      (if y = 0 then tv (t % 8) 1 e else tv (t % 8) (y - 1) (e + 2)) := by
    split_ifs with hy0
    · subst hy0
      rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, cell_neg_j]
      exact ih x 1 1 e (by norm_num) (by omega) (by omega)
    · exact ih x ((y : ℤ) - 1) (y - 1) (e + 2) (by omega) (by omega) (by omega)
  rw [h1, h2, h3, h4, h5, show (t + 1) % 8 = (t % 8 + 1) % 8 by omega]
  exact bandCert ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨y, by omega⟩ ⟨e, by omega⟩ hb

lemma mid_step (t : ℕ) (hI : Inv t) (hM : Mid t) (h2 : cell 782 t 2 0 = false) :
    Mid (t + 1) := by
  intro x hx3 hxt
  rw [cell_succ]
  have hr := tvEdge ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩
  have c1 : cell 782 t (x : ℤ) 0 = false := by
    by_cases h : x + 17 ≤ t + 1
    · exact hM x hx3 h
    · rw [hI (x : ℤ) 0 0 18 (by simp) (by omega) (by omega)]
      exact hr.2
  have c2 : cell 782 t ((x : ℤ) + 1) 0 = false := by
    by_cases h : x + 1 + 17 ≤ t + 1
    · have := hM (x + 1) (by omega) h
      push_cast at this
      exact this
    · rcases (show t + 2 - x = 17 ∨ t + 2 - x = 18 by omega) with h' | h'
      · rw [hI ((x : ℤ) + 1) 0 0 17 (by simp) (by omega) (by omega)]
        exact hr.1
      · rw [hI ((x : ℤ) + 1) 0 0 18 (by simp) (by omega) (by omega)]
        exact hr.2
  have c3 : cell 782 t ((x : ℤ) - 1) 0 = false := by
    by_cases h : x = 3
    · subst h
      rw [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num]
      exact h2
    · have := hM (x - 1) (by omega) (by omega)
      rwa [show ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 by omega] at this
  rw [c1, c2, c3, show (0 : ℤ) - 1 = -(0 + 1) by norm_num, cell_neg_j]
  cases cell 782 t (x : ℤ) (0 + 1) <;> rfl

lemma inv_base_fin : ∀ y : Fin 9, ∀ k : Fin 19, 2 ≤ k.val → k.val + 2 * y.val ≤ 18 →
    gridVal 22 (25 - k.val - y.val) y.val = tv (22 % 8) y.val k.val := by
  decide

lemma inv_base : Inv 22 := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small 22 (by norm_num) x j y k hj hx hb hk]
    simp [tv, hk]
  · subst hj
    rw [cell_eq_gridVal 22 le_rfl, show x.natAbs = 25 - k - y by omega, Int.natAbs_natCast]
    exact inv_base_fin ⟨y, by omega⟩ ⟨k, by omega⟩ (show 2 ≤ k by omega) hb

lemma mid_base_fin : ∀ x : Fin 7, 3 ≤ x.val → gridVal 22 x.val 0 = false := by
  decide

lemma mid_base : Mid 22 := by
  intro x h3 h
  rw [cell_eq_gridVal 22 le_rfl, Int.natAbs_natCast, Int.natAbs_zero]
  exact mid_base_fin ⟨x, by omega⟩ h3

end
namespace Rule782Core

private def update (c e w n s : Bool) : Bool :=
  (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

theorem evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl

theorem idempotent (c e w n s : Bool) :
    update (update c e w n s) e w n s = update c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

theorem isolated (c : Bool) : update c false false false false = c := by
  cases c <;> rfl

theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

theorem origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := cell_neg_j t 0 1
    rw [evolve]
    change update (cell 782 t 0 0) (cell 782 t 1 0) (cell 782 t (-1) 0)
      (cell 782 t 0 1) (cell 782 t 0 (-1)) = true
    rw [ih, hw, hs, hn]
    cases cell 782 t 1 0 <;> rfl

/- Reflections leave eight cells to track in the square of radius three once the
origin and the third axis cell are known. The digits of a field name give its
coordinates. -/
private structure Patch where
  c10 : Bool
  c11 : Bool
  c20 : Bool
  c21 : Bool
  c22 : Bool
  c31 : Bool
  c32 : Bool
  c33 : Bool

private def readPatch (t : ℕ) : Patch :=
  ⟨cell 782 t 1 0, cell 782 t 1 1, cell 782 t 2 0, cell 782 t 2 1,
   cell 782 t 2 2, cell 782 t 3 1, cell 782 t 3 2, cell 782 t 3 3⟩

private def oddTime (t : ℕ) : Bool := decide (t % 2 = 1)

private def advance (odd : Bool) (p : Patch) (c41 c42 c43 : Bool) : Patch :=
  if odd then
    ⟨p.c10, update p.c11 p.c21 p.c10 p.c21 p.c10,
     update p.c20 false p.c10 p.c21 p.c21, p.c21,
     update p.c22 p.c32 p.c21 p.c32 p.c21,
     update p.c31 c41 p.c21 p.c32 false, p.c32,
     update p.c33 c43 p.c32 c43 p.c32⟩
  else
    ⟨update p.c10 p.c20 true p.c11 p.c11, p.c11, p.c20,
     update p.c21 p.c31 p.c11 p.c22 p.c20, p.c22, p.c31,
     update p.c32 c42 p.c22 p.c33 p.c31, p.c33⟩

theorem read_advance (t : ℕ) (h3 : cell 782 t 3 0 = false) :
    readPatch (t + 1) =
      advance (oddTime t) (readPatch t) (cell 782 t 4 1) (cell 782 t 4 2) (cell 782 t 4 3) := by
  have h01 := cell_swap t 1 0
  have h12 := cell_swap t 2 1
  have h23 := cell_swap t 3 2
  have h34 := cell_swap t 4 3
  have h1m := cell_neg_j t 1 1
  have h2m := cell_neg_j t 2 1
  by_cases h : t % 2 = 1
  · simp only [readPatch, advance, oddTime, h, decide_true, if_true]
    rw [paired t 1 0 (by omega), evolve t 1 1, evolve t 2 0, paired t 2 1 (by omega),
      evolve t 2 2, evolve t 3 1, paired t 3 2 (by omega), evolve t 3 3]
    norm_num only at *
    simp only [h01, h12, h23, h34, h2m, h3]
  · simp only [readPatch, advance, oddTime, h, decide_false, Bool.false_eq_true, if_false]
    rw [evolve t 1 0, paired t 1 1 (by omega), paired t 2 0 (by omega), evolve t 2 1,
      paired t 2 2 (by omega), paired t 3 1 (by omega), evolve t 3 2, paired t 3 3 (by omega)]
    norm_num only at *
    simp only [origin, h1m]

private def code (p : Patch) : ℕ :=
  p.c10.toNat + 2 * p.c11.toNat + 4 * p.c20.toNat + 8 * p.c21.toNat +
  16 * p.c22.toNat + 32 * p.c31.toNat + 64 * p.c32.toNat + 128 * p.c33.toNat

/- Each list contains the possible patches at one parity. The certificate
checks every exterior input and every transition, including the return from
odd to even time. -/
private def allowed (odd : Bool) (p : Patch) : Bool :=
  let codes : List ℕ := if odd then
    [9, 10, 18, 25, 34, 41, 50, 73, 74, 82, 89, 98, 105, 137, 138, 146, 153, 162,
     169, 178, 201, 202, 242]
    else
    [8, 11, 18, 34, 40, 43, 50, 66, 88, 91, 98, 136, 139, 146, 162, 168, 171, 178,
     194, 216, 219, 226]
  codes.contains (code p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem certificate :
    ∀ odd a b c d e f g h : Bool, allowed odd ⟨a,b,c,d,e,f,g,h⟩ = true →
      c = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd ⟨a,b,c,d,e,f,g,h⟩ x y z) = true := by
  decide

theorem certified (odd : Bool) (p : Patch) (hp : allowed odd p = true) :
    p.c20 = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd p x y z) = true := by
  cases p
  exact certificate _ _ _ _ _ _ _ _ _ hp

private def Middle (t : ℕ) : Prop :=
  ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

theorem middle_next (t : ℕ) (ht : 22 ≤ t) (hm : Middle t) (h2 : cell 782 t 2 0 = false) :
    Middle (t + 1) := by
  apply mid_step t _ hm h2
  clear hm h2
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

theorem initial : allowed (oddTime 22) (readPatch 22) = true := by
  unfold readPatch
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

theorem invariant (t : ℕ) (ht : 22 ≤ t) :
    allowed (oddTime t) (readPatch t) = true ∧ Middle t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨initial, mid_base⟩
  | succ t ht ih =>
    have hc := certified (oddTime t) (readPatch t) ih.1
    have flip : oddTime (t + 1) = !(oddTime t) := by
      by_cases h : t % 2 = 1
      · have hn : (t + 1) % 2 ≠ 1 := by omega
        simp [oddTime, h, hn]
      · have hn : (t + 1) % 2 = 1 := by omega
        simp [oddTime, h, hn]
    refine ⟨?_, middle_next t ht ih.2 hc.1⟩
    rw [flip, read_advance t (ih.2 3 (by decide) (by omega))]
    exact hc.2 _ _ _

end Rule782Core

theorem safeAxis : SafeAxis := by
  intro t ht
  exact ⟨Rule782Core.origin t,
    (Rule782Core.certified _ _ (Rule782Core.invariant t ht).1).1⟩


end Rule782

private def gate (c e w n s : Bool) : Bool :=
  (e && w && n && s) ||
    ((c || e || w || n || s) && !((e && w) || ((e || w) && (n || s)) || (n && s)))

private theorem propagate0 {u0 u1 u2 u3 u4 : Bool} : u0 = gate u1 u2 u3 u4 u4 → u0 = false → u2 = false → u3 = true → u4 = true := by
  revert u0 u1 u2 u3 u4
  decide +kernel
private theorem propagate1 {u0 u1 u2 u3 u4 : Bool} : u0 = gate u1 u2 u3 u4 u4 → u0 = true → u2 = false → u4 = false := by
  revert u0 u1 u2 u3 u4
  decide +kernel
private theorem propagate2 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u2 = true → u3 = true → u0 = true := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate3 {u0 u1 u2 u3 u4 : Bool} : u0 = gate u1 u2 u3 u4 u4 → u2 = false → u4 = true → u0 = false := by
  revert u0 u1 u2 u3 u4
  decide +kernel
private theorem propagate4 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u0 = false → u1 = true → u3 = false → u2 = true := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate5 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u3 = true → u5 = false → u2 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate6 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u3 = true → u5 = false → u4 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate7 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u1 = true → u2 = false → u3 = false → u0 = true := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate8 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u2 = false → u3 = false → u5 = false → u1 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate9 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u2 = false → u3 = false → u5 = false → u4 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate10 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u2 = false → u3 = true → u5 = false → u4 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate11 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u0 = false → u1 = true → u2 = false → u3 = false → False := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate12 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u2 = true → u3 = false → u5 = false → u4 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate13 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u0 = true → u3 = false → u1 = true := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate14 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u0 = true → u3 = false → u2 = false := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate15 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u3 = false → u4 = false → u5 = false → u1 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate16 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u3 = false → u4 = false → u5 = false → u2 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate17 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u1 = false → u3 = false → u4 = false → u5 = false → u2 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate18 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u0 = true → u3 = true → u2 = true := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate19 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u3 = false → u4 = true → u5 = false → u2 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate20 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u4 = true → u5 = false → u2 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate21 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u0 = true → u2 = false → u1 = true := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate22 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u3 = true → u4 = false → u5 = false → u2 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate23 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u1 = true → u3 = false → u5 = false → u2 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate24 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u1 = true → u3 = false → u5 = false → u4 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate25 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u3 = true → u5 = true → u2 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate26 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u3 = true → u4 = true → u5 = false → False := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate27 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u0 = false → u3 = true → u2 = false := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate28 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u2 = true → u5 = false → u4 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate29 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u3 = false → u5 = true → u2 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate30 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u2 = false → u3 = true → u4 = false → u5 = false → False := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate31 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u3 = true → u5 = true → u4 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate32 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u2 = true → u5 = true → u3 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate33 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u3 = true → u4 = true → u2 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate34 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u3 = true → u4 = true → u5 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate35 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u4 = false → u5 = true → u3 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate36 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u2 = false → u3 = true → u4 = false → u5 = false → u0 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate37 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u1 = true → u2 = false → u5 = false → u3 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate38 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u2 = true → u3 = false → u5 = true → False := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate39 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u2 = true → u4 = false → u5 = false → u3 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate40 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u3 = false → u5 = true → u4 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate41 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u0 = false → u2 = false → u3 = false → u1 = false := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate42 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u2 = false → u4 = false → u5 = false → u1 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate43 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u2 = false → u4 = false → u5 = false → u3 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate44 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u1 = true → u2 = false → u4 = false → u5 = false → False := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate45 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u2 = false → u3 = false → u4 = false → u5 = true → False := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate46 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u0 = false → u2 = true → u3 = false := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate47 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u2 = true → u3 = true → u5 = false → u0 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate48 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u1 = true → u2 = false → u3 = false → u5 = false → False := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate49 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u2 = false → u5 = true → u3 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate50 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u2 = false → u3 = false → u5 = true → u4 = true := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate51 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u0 = true → u2 = false → u3 = false := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate52 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u0 = true → u2 = true → u3 = true := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate53 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u3 = true → u4 = true → u5 = false → u0 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate54 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = false → u1 = true → u3 = false → u4 = false → u5 = false → False := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate55 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u2 = false → u4 = true → u3 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate56 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u2 = false → u4 = true → u5 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate57 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u4 = true → u5 = false → u3 = false := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate58 {u0 u1 u2 u3 u4 u5 : Bool} : u0 = gate u1 u2 u3 u4 u5 → u0 = true → u2 = true → u3 = true → u5 = false → False := by
  revert u0 u1 u2 u3 u4 u5
  decide +kernel
private theorem propagate59 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u2 = true → u3 = false → u0 = false := by
  revert u0 u1 u2 u3
  decide +kernel
private theorem propagate60 {u0 u1 u2 u3 u4 : Bool} : u0 = gate u1 u2 u3 u4 u4 → u2 = false → u3 = true → u4 = false → u0 = true := by
  revert u0 u1 u2 u3 u4
  decide +kernel
private theorem propagate61 {u0 u1 u2 u3 u4 : Bool} : u0 = gate u1 u2 u3 u4 u4 → u0 = false → u2 = false → u3 = true → u4 = false → False := by
  revert u0 u1 u2 u3 u4
  decide +kernel
private theorem propagate62 {u0 u1 u2 u3 u4 : Bool} : u0 = gate u1 u2 u3 u4 u4 → u0 = true → u1 = false → u2 = false → u3 = true := by
  revert u0 u1 u2 u3 u4
  decide +kernel
private theorem propagate63 {u0 u1 u2 u3 u4 : Bool} : u0 = gate u1 u2 u3 u4 u4 → u0 = true → u2 = true → u3 = true → u4 = true := by
  revert u0 u1 u2 u3 u4
  decide +kernel
private theorem propagate64 {u0 u1 u2 u3 : Bool} : u0 = gate u1 u2 u3 u2 u3 → u0 = true → u2 = false → u3 = true → False := by
  revert u0 u1 u2 u3
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem cone (c : ℕ → ℕ → ℕ → Bool)
    (step : ∀ t x y : ℕ, (t+x+y)%2 = 1 → y ≤ x → 1 ≤ x →
      c (t+2) x y = gate (c t x y) (c (t+1) (x+1) y)
        (c (t+1) (max (x-1) y) (min (x-1) y))
        (c (t+1) (max x (y+1)) (min x (y+1)))
        (c (t+1) x (if y=0 then 1 else y-1)))
    (org : ∀ t : ℕ, c t 0 0 = true)
    (axis : ∀ t x : ℕ, 1 ≤ t → 2 ≤ x → x ≤ t+5 → c t x 0 = false)
    (a : c 6 1 0 = true) (b : c 14 1 0 = true) : c 10 1 0 = true := by
  have r2_21 : c 2 2 1 = gate (c 0 2 1) (c 1 3 1) (c 1 1 1) (c 1 2 2) (c 1 2 0) :=
    step 0 2 1 (by decide) (by decide) (by decide)
  have r3_11 : c 3 1 1 = gate (c 1 1 1) (c 2 2 1) (c 2 1 0) (c 2 2 1) (c 2 1 0) :=
    step 1 1 1 (by decide) (by decide) (by decide)
  have r3_22 : c 3 2 2 = gate (c 1 2 2) (c 2 3 2) (c 2 2 1) (c 2 3 2) (c 2 2 1) :=
    step 1 2 2 (by decide) (by decide) (by decide)
  have r3_31 : c 3 3 1 = gate (c 1 3 1) (c 2 4 1) (c 2 2 1) (c 2 3 2) (c 2 3 0) :=
    step 1 3 1 (by decide) (by decide) (by decide)
  have r4_10 : c 4 1 0 = gate (c 2 1 0) (c 3 2 0) (c 3 0 0) (c 3 1 1) (c 3 1 1) :=
    step 2 1 0 (by decide) (by decide) (by decide)
  have r4_21 : c 4 2 1 = gate (c 2 2 1) (c 3 3 1) (c 3 1 1) (c 3 2 2) (c 3 2 0) :=
    step 2 2 1 (by decide) (by decide) (by decide)
  have r4_41 : c 4 4 1 = gate (c 2 4 1) (c 3 5 1) (c 3 3 1) (c 3 4 2) (c 3 4 0) :=
    step 2 4 1 (by decide) (by decide) (by decide)
  have r4_52 : c 4 5 2 = gate (c 2 5 2) (c 3 6 2) (c 3 4 2) (c 3 5 3) (c 3 5 1) :=
    step 2 5 2 (by decide) (by decide) (by decide)
  have r4_61 : c 4 6 1 = gate (c 2 6 1) (c 3 7 1) (c 3 5 1) (c 3 6 2) (c 3 6 0) :=
    step 2 6 1 (by decide) (by decide) (by decide)
  have r5_11 : c 5 1 1 = gate (c 3 1 1) (c 4 2 1) (c 4 1 0) (c 4 2 1) (c 4 1 0) :=
    step 3 1 1 (by decide) (by decide) (by decide)
  have r5_20 : c 5 2 0 = gate (c 3 2 0) (c 4 3 0) (c 4 1 0) (c 4 2 1) (c 4 2 1) :=
    step 3 2 0 (by decide) (by decide) (by decide)
  have r5_31 : c 5 3 1 = gate (c 3 3 1) (c 4 4 1) (c 4 2 1) (c 4 3 2) (c 4 3 0) :=
    step 3 3 1 (by decide) (by decide) (by decide)
  have r5_33 : c 5 3 3 = gate (c 3 3 3) (c 4 4 3) (c 4 3 2) (c 4 4 3) (c 4 3 2) :=
    step 3 3 3 (by decide) (by decide) (by decide)
  have r5_42 : c 5 4 2 = gate (c 3 4 2) (c 4 5 2) (c 4 3 2) (c 4 4 3) (c 4 4 1) :=
    step 3 4 2 (by decide) (by decide) (by decide)
  have r5_51 : c 5 5 1 = gate (c 3 5 1) (c 4 6 1) (c 4 4 1) (c 4 5 2) (c 4 5 0) :=
    step 3 5 1 (by decide) (by decide) (by decide)
  have r6_10 : c 6 1 0 = gate (c 4 1 0) (c 5 2 0) (c 5 0 0) (c 5 1 1) (c 5 1 1) :=
    step 4 1 0 (by decide) (by decide) (by decide)
  have r6_21 : c 6 2 1 = gate (c 4 2 1) (c 5 3 1) (c 5 1 1) (c 5 2 2) (c 5 2 0) :=
    step 4 2 1 (by decide) (by decide) (by decide)
  have r6_32 : c 6 3 2 = gate (c 4 3 2) (c 5 4 2) (c 5 2 2) (c 5 3 3) (c 5 3 1) :=
    step 4 3 2 (by decide) (by decide) (by decide)
  have r6_41 : c 6 4 1 = gate (c 4 4 1) (c 5 5 1) (c 5 3 1) (c 5 4 2) (c 5 4 0) :=
    step 4 4 1 (by decide) (by decide) (by decide)
  have r6_43 : c 6 4 3 = gate (c 4 4 3) (c 5 5 3) (c 5 3 3) (c 5 4 4) (c 5 4 2) :=
    step 4 4 3 (by decide) (by decide) (by decide)
  have r6_52 : c 6 5 2 = gate (c 4 5 2) (c 5 6 2) (c 5 4 2) (c 5 5 3) (c 5 5 1) :=
    step 4 5 2 (by decide) (by decide) (by decide)
  have r6_61 : c 6 6 1 = gate (c 4 6 1) (c 5 7 1) (c 5 5 1) (c 5 6 2) (c 5 6 0) :=
    step 4 6 1 (by decide) (by decide) (by decide)
  have r7_11 : c 7 1 1 = gate (c 5 1 1) (c 6 2 1) (c 6 1 0) (c 6 2 1) (c 6 1 0) :=
    step 5 1 1 (by decide) (by decide) (by decide)
  have r7_20 : c 7 2 0 = gate (c 5 2 0) (c 6 3 0) (c 6 1 0) (c 6 2 1) (c 6 2 1) :=
    step 5 2 0 (by decide) (by decide) (by decide)
  have r7_22 : c 7 2 2 = gate (c 5 2 2) (c 6 3 2) (c 6 2 1) (c 6 3 2) (c 6 2 1) :=
    step 5 2 2 (by decide) (by decide) (by decide)
  have r7_31 : c 7 3 1 = gate (c 5 3 1) (c 6 4 1) (c 6 2 1) (c 6 3 2) (c 6 3 0) :=
    step 5 3 1 (by decide) (by decide) (by decide)
  have r7_33 : c 7 3 3 = gate (c 5 3 3) (c 6 4 3) (c 6 3 2) (c 6 4 3) (c 6 3 2) :=
    step 5 3 3 (by decide) (by decide) (by decide)
  have r7_42 : c 7 4 2 = gate (c 5 4 2) (c 6 5 2) (c 6 3 2) (c 6 4 3) (c 6 4 1) :=
    step 5 4 2 (by decide) (by decide) (by decide)
  have r7_51 : c 7 5 1 = gate (c 5 5 1) (c 6 6 1) (c 6 4 1) (c 6 5 2) (c 6 5 0) :=
    step 5 5 1 (by decide) (by decide) (by decide)
  have r7_62 : c 7 6 2 = gate (c 5 6 2) (c 6 7 2) (c 6 5 2) (c 6 6 3) (c 6 6 1) :=
    step 5 6 2 (by decide) (by decide) (by decide)
  have r7_71 : c 7 7 1 = gate (c 5 7 1) (c 6 8 1) (c 6 6 1) (c 6 7 2) (c 6 7 0) :=
    step 5 7 1 (by decide) (by decide) (by decide)
  have r8_10 : c 8 1 0 = gate (c 6 1 0) (c 7 2 0) (c 7 0 0) (c 7 1 1) (c 7 1 1) :=
    step 6 1 0 (by decide) (by decide) (by decide)
  have r8_21 : c 8 2 1 = gate (c 6 2 1) (c 7 3 1) (c 7 1 1) (c 7 2 2) (c 7 2 0) :=
    step 6 2 1 (by decide) (by decide) (by decide)
  have r8_32 : c 8 3 2 = gate (c 6 3 2) (c 7 4 2) (c 7 2 2) (c 7 3 3) (c 7 3 1) :=
    step 6 3 2 (by decide) (by decide) (by decide)
  have r8_41 : c 8 4 1 = gate (c 6 4 1) (c 7 5 1) (c 7 3 1) (c 7 4 2) (c 7 4 0) :=
    step 6 4 1 (by decide) (by decide) (by decide)
  have r8_43 : c 8 4 3 = gate (c 6 4 3) (c 7 5 3) (c 7 3 3) (c 7 4 4) (c 7 4 2) :=
    step 6 4 3 (by decide) (by decide) (by decide)
  have r8_52 : c 8 5 2 = gate (c 6 5 2) (c 7 6 2) (c 7 4 2) (c 7 5 3) (c 7 5 1) :=
    step 6 5 2 (by decide) (by decide) (by decide)
  have r8_61 : c 8 6 1 = gate (c 6 6 1) (c 7 7 1) (c 7 5 1) (c 7 6 2) (c 7 6 0) :=
    step 6 6 1 (by decide) (by decide) (by decide)
  have r9_11 : c 9 1 1 = gate (c 7 1 1) (c 8 2 1) (c 8 1 0) (c 8 2 1) (c 8 1 0) :=
    step 7 1 1 (by decide) (by decide) (by decide)
  have r9_22 : c 9 2 2 = gate (c 7 2 2) (c 8 3 2) (c 8 2 1) (c 8 3 2) (c 8 2 1) :=
    step 7 2 2 (by decide) (by decide) (by decide)
  have r9_31 : c 9 3 1 = gate (c 7 3 1) (c 8 4 1) (c 8 2 1) (c 8 3 2) (c 8 3 0) :=
    step 7 3 1 (by decide) (by decide) (by decide)
  have r9_33 : c 9 3 3 = gate (c 7 3 3) (c 8 4 3) (c 8 3 2) (c 8 4 3) (c 8 3 2) :=
    step 7 3 3 (by decide) (by decide) (by decide)
  have r9_42 : c 9 4 2 = gate (c 7 4 2) (c 8 5 2) (c 8 3 2) (c 8 4 3) (c 8 4 1) :=
    step 7 4 2 (by decide) (by decide) (by decide)
  have r9_51 : c 9 5 1 = gate (c 7 5 1) (c 8 6 1) (c 8 4 1) (c 8 5 2) (c 8 5 0) :=
    step 7 5 1 (by decide) (by decide) (by decide)
  have r10_21 : c 10 2 1 = gate (c 8 2 1) (c 9 3 1) (c 9 1 1) (c 9 2 2) (c 9 2 0) :=
    step 8 2 1 (by decide) (by decide) (by decide)
  have r10_32 : c 10 3 2 = gate (c 8 3 2) (c 9 4 2) (c 9 2 2) (c 9 3 3) (c 9 3 1) :=
    step 8 3 2 (by decide) (by decide) (by decide)
  have r10_41 : c 10 4 1 = gate (c 8 4 1) (c 9 5 1) (c 9 3 1) (c 9 4 2) (c 9 4 0) :=
    step 8 4 1 (by decide) (by decide) (by decide)
  have r11_11 : c 11 1 1 = gate (c 9 1 1) (c 10 2 1) (c 10 1 0) (c 10 2 1) (c 10 1 0) :=
    step 9 1 1 (by decide) (by decide) (by decide)
  have r11_22 : c 11 2 2 = gate (c 9 2 2) (c 10 3 2) (c 10 2 1) (c 10 3 2) (c 10 2 1) :=
    step 9 2 2 (by decide) (by decide) (by decide)
  have r11_31 : c 11 3 1 = gate (c 9 3 1) (c 10 4 1) (c 10 2 1) (c 10 3 2) (c 10 3 0) :=
    step 9 3 1 (by decide) (by decide) (by decide)
  have r12_10 : c 12 1 0 = gate (c 10 1 0) (c 11 2 0) (c 11 0 0) (c 11 1 1) (c 11 1 1) :=
    step 10 1 0 (by decide) (by decide) (by decide)
  have r12_21 : c 12 2 1 = gate (c 10 2 1) (c 11 3 1) (c 11 1 1) (c 11 2 2) (c 11 2 0) :=
    step 10 2 1 (by decide) (by decide) (by decide)
  have r13_11 : c 13 1 1 = gate (c 11 1 1) (c 12 2 1) (c 12 1 0) (c 12 2 1) (c 12 1 0) :=
    step 11 1 1 (by decide) (by decide) (by decide)
  have r14_10 : c 14 1 0 = gate (c 12 1 0) (c 13 2 0) (c 13 0 0) (c 13 1 1) (c 13 1 1) :=
    step 12 1 0 (by decide) (by decide) (by decide)
  have hr1_20 := axis 1 2 (by decide) (by decide) (by decide)
  have hr2_30 := axis 2 3 (by decide) (by decide) (by decide)
  have hr3_20 := axis 3 2 (by decide) (by decide) (by decide)
  have hr3_40 := axis 3 4 (by decide) (by decide) (by decide)
  have hr3_60 := axis 3 6 (by decide) (by decide) (by decide)
  have hr3_00 := org 3
  have hr4_30 := axis 4 3 (by decide) (by decide) (by decide)
  have hr4_50 := axis 4 5 (by decide) (by decide) (by decide)
  have hr5_40 := axis 5 4 (by decide) (by decide) (by decide)
  have hr5_60 := axis 5 6 (by decide) (by decide) (by decide)
  have hr5_00 := org 5
  have hr6_30 := axis 6 3 (by decide) (by decide) (by decide)
  have hr6_50 := axis 6 5 (by decide) (by decide) (by decide)
  have hr6_70 := axis 6 7 (by decide) (by decide) (by decide)
  have hr7_20 := axis 7 2 (by decide) (by decide) (by decide)
  have hr7_40 := axis 7 4 (by decide) (by decide) (by decide)
  have hr7_60 := axis 7 6 (by decide) (by decide) (by decide)
  have hr8_30 := axis 8 3 (by decide) (by decide) (by decide)
  have hr8_50 := axis 8 5 (by decide) (by decide) (by decide)
  have hr9_20 := axis 9 2 (by decide) (by decide) (by decide)
  have hr9_40 := axis 9 4 (by decide) (by decide) (by decide)
  have hr10_30 := axis 10 3 (by decide) (by decide) (by decide)
  have hr11_20 := axis 11 2 (by decide) (by decide) (by decide)
  have hr11_00 := org 11
  have hr13_20 := axis 13 2 (by decide) (by decide) (by decide)
  clear step org axis
  cases hm : c 10 1 0 with
  | true => rfl
  | false =>
    exfalso
    have p1 := propagate0 r7_20 hr7_20 hr6_30 a
    have p2 := propagate1 r14_10 b hr13_20
    have p3 := propagate2 r7_11 p1 a
    have p4 := propagate3 r8_10 hr7_20 p3
    cases p5 : c 5 2 0 with
    | false =>
      have p6 := propagate1 r6_10 a p5
      cases p7 : c 4 1 0 with
      | false =>
        have p8 := propagate0 r4_10 p7 hr3_20 hr3_00
        have p9 := propagate4 r5_11 p6 p8 p7
        have p10 := propagate5 r4_21 p9 p8 hr3_20
        have p11 := propagate6 r4_21 p9 p8 hr3_20
        cases p12 : c 10 2 1 with
        | false =>
          cases p13 : c 8 2 1 with
          | false =>
            have p14 := propagate7 r9_11 p3 p13 p4
            have p15 := propagate7 r11_11 p14 p12 hm
            have p16 := propagate3 r12_10 hr11_20 p15
            have p17 := propagate4 r13_11 p2 p15 p16
            have p18 := propagate5 r12_21 p17 p15 hr11_20
            have p19 := propagate6 r12_21 p17 p15 hr11_20
            cases p20 : c 10 4 1 with
            | false =>
              have p21 := propagate8 r11_31 p18 p20 p12 hr10_30
              have p22 := propagate9 r11_31 p18 p20 p12 hr10_30
              have p23 := propagate10 r10_21 p12 p21 p14 hr9_20
              exact propagate11 r11_22 p19 p23 p22 p12
            | true =>
              have p24 := propagate12 r11_31 p18 p20 p12 hr10_30
              cases p25 : c 9 4 2 with
              | false =>
                cases p26 : c 9 3 3 with
                | false =>
                  cases p27 : c 9 3 1 with
                  | false =>
                    have p28 := propagate10 r10_21 p12 p27 p14 hr9_20
                    have p29 := propagate13 r9_22 p28 p13
                    have p30 := propagate14 r9_22 p28 p13
                    have p31 := propagate15 r9_31 p27 p13 p30 hr8_30
                    have p32 := propagate16 r9_31 p27 p13 p30 hr8_30
                    have p33 := propagate17 r10_41 p20 p32 p27 p25 hr9_40
                    have p34 := propagate18 r7_22 p29 p1
                    cases p35 : c 7 5 1 with
                    | false =>
                      have p36 := propagate8 r8_41 p32 p35 p31 hr7_40
                      have p37 := propagate9 r8_41 p32 p35 p31 hr7_40
                      have p38 := propagate10 r8_32 p30 p37 p29 p31
                      have p39 := propagate4 r9_33 p26 p38 p30
                      have p40 := propagate19 r9_42 p25 p30 p39 p32
                      have p41 := propagate20 r9_51 p33 p40 hr8_50
                      cases p42 : c 6 6 1 with
                      | false =>
                        have p43 := propagate8 r7_51 p35 p42 p36 hr6_50
                        cases p44 : c 5 3 1 with
                        | false =>
                          have p45 := propagate8 r6_41 p36 p43 p44 hr5_40
                          cases p46 : c 2 2 1 with
                          | false =>
                            have p47 := propagate21 r3_11 p8 p46
                            cases p48 : c 1 2 2 with
                            | false =>
                              have p49 := propagate22 r2_21 p46 p47 p48 hr1_20
                              have p50 := propagate23 r3_31 p10 p49 p46 hr2_30
                              have p51 := propagate23 r4_41 p45 p50 p10 hr3_40
                              have p52 := propagate24 r4_41 p45 p50 p10 hr3_40
                              have p53 := propagate23 r5_51 p43 p51 p45 hr4_50
                              have p54 := propagate24 r5_51 p43 p51 p45 hr4_50
                              have p55 := propagate25 r4_52 p54 p52 p51
                              exact propagate26 r4_61 p53 p51 p55 hr3_60
                            | true =>
                              have p56 := propagate4 r3_22 p11 p48 p46
                              have p57 := propagate19 r3_31 p10 p46 p56 hr2_30
                              have p58 := propagate23 r4_41 p45 p57 p10 hr3_40
                              have p59 := propagate24 r4_41 p45 p57 p10 hr3_40
                              have p60 := propagate23 r5_51 p43 p58 p45 hr4_50
                              have p61 := propagate24 r5_51 p43 p58 p45 hr4_50
                              have p62 := propagate25 r4_52 p61 p59 p58
                              exact propagate26 r4_61 p60 p58 p62 hr3_60
                          | true =>
                            have p63 := propagate27 r3_22 p11 p46
                            have p64 := propagate22 r3_31 p10 p46 p63 hr2_30
                            have p65 := propagate23 r4_41 p45 p64 p10 hr3_40
                            have p66 := propagate24 r4_41 p45 p64 p10 hr3_40
                            have p67 := propagate23 r5_51 p43 p65 p45 hr4_50
                            have p68 := propagate24 r5_51 p43 p65 p45 hr4_50
                            have p69 := propagate25 r4_52 p68 p66 p65
                            exact propagate26 r4_61 p67 p65 p69 hr3_60
                        | true =>
                          have p70 := propagate28 r6_21 p1 p44 p5
                          have p71 := propagate29 r6_32 p34 p70 p44
                          exact propagate30 r6_41 p36 p43 p44 p71 hr5_40
                      | true =>
                        have p72 := propagate12 r7_51 p35 p42 p36 hr6_50
                        have p73 := propagate23 r8_61 p41 p42 p35 hr7_60
                        have p74 := propagate24 r8_61 p41 p42 p35 hr7_60
                        have p75 := propagate25 r7_62 p74 p72 p42
                        exact propagate26 r7_71 p73 p42 p75 hr6_70
                    | true =>
                      have p76 := propagate12 r8_41 p32 p35 p31 hr7_40
                      have p77 := propagate23 r9_42 p25 p76 p30 p32
                      have p78 := propagate24 r9_42 p25 p76 p30 p32
                      have p79 := propagate31 r8_52 p77 p76 p35
                      have p80 := propagate32 r8_43 p78 p79 p76
                      have p81 := propagate18 r7_33 p80 p34
                      have p82 := propagate33 r7_42 p76 p34 p81
                      have p83 := propagate34 r7_42 p76 p34 p81
                      exact propagate26 r7_51 p35 p83 p82 hr6_50
                  | true =>
                    have p84 := propagate35 r10_32 p24 p26 p27
                    have p85 := propagate5 r10_41 p20 p27 hr9_40
                    cases p86 : c 6 4 1 with
                    | false =>
                      cases p87 : c 7 2 2 with
                      | false =>
                        have p88 := propagate27 r7_22 p87 p1
                        have p89 := propagate36 r7_31 p86 p1 p88 hr6_30
                        cases p90 : c 8 4 1 with
                        | false =>
                          cases p91 : c 8 6 1 with
                          | false =>
                            have p92 := propagate8 r9_51 p85 p91 p90 hr8_50
                            have p93 := propagate9 r9_51 p85 p91 p90 hr8_50
                            have p94 := propagate10 r8_41 p90 p92 p89 hr7_40
                            have p95 := propagate37 r9_42 p25 p94 p93 p90
                            exact propagate38 r8_32 p95 p94 p87 p89
                          | true =>
                            have p96 := propagate12 r9_51 p85 p91 p90 hr8_50
                            cases p97 : c 7 6 2 with
                            | false =>
                              cases p98 : c 7 5 3 with
                              | false =>
                                cases p99 : c 8 4 3 with
                                | false =>
                                  have p100 := propagate39 r9_42 p25 p96 p99 p90
                                  have p101 := propagate29 r8_32 p100 p87 p89
                                  have p102 := propagate40 r8_32 p100 p87 p89
                                  have p103 := propagate8 r8_43 p99 p98 p102 p101
                                  have p104 := propagate41 r7_33 p102 p103 p88
                                  have p105 := propagate15 r7_42 p101 p88 p103 p86
                                  cases p106 : c 5 5 1 with
                                  | false =>
                                    have p107 := propagate42 r6_41 p86 p106 p105 hr5_40
                                    have p108 := propagate43 r6_41 p86 p106 p105 hr5_40
                                    have p109 := propagate10 r5_31 p108 p107 p9 hr4_30
                                    exact propagate44 r6_32 p88 p109 p105 p104 p108
                                  | true =>
                                    have p110 := propagate39 r6_41 p86 p106 p105 hr5_40
                                    have p111 := propagate28 r6_21 p1 p110 p5
                                    exact propagate45 r6_32 p88 p105 p111 p104 p110
                                | true =>
                                  have p112 := propagate46 r9_33 p26 p99
                                  cases p113 : c 7 4 4 with
                                  | false =>
                                    cases p114 : c 7 5 1 with
                                    | false =>
                                      have p115 := propagate10 r8_41 p90 p114 p89 hr7_40
                                      have p116 := propagate35 r8_43 p99 p113 p115
                                      cases p117 : c 5 5 1 with
                                      | false =>
                                        cases p118 : c 4 4 1 with
                                        | false =>
                                          cases p119 : c 2 1 0 with
                                          | false =>
                                            have p120 := propagate13 r3_11 p8 p119
                                            have p121 := propagate14 r3_11 p8 p119
                                            cases p122 : c 1 2 2 with
                                            | false =>
                                              have p123 := propagate22 r2_21 p121 p120 p122 hr1_20
                                              have p124 := propagate23 r3_31 p10 p123 p121 hr2_30
                                              have p125 := propagate23 r4_41 p118 p124 p10 hr3_40
                                              have p126 := propagate24 r4_41 p118 p124 p10 hr3_40
                                              have p127 := propagate23 r5_51 p117 p125 p118 hr4_50
                                              have p128 := propagate24 r5_51 p117 p125 p118 hr4_50
                                              have p129 := propagate25 r4_52 p128 p126 p125
                                              exact propagate26 r4_61 p127 p125 p129 hr3_60
                                            | true =>
                                              have p130 := propagate4 r3_22 p11 p122 p121
                                              have p131 := propagate19 r3_31 p10 p121 p130 hr2_30
                                              have p132 := propagate23 r4_41 p118 p131 p10 hr3_40
                                              have p133 := propagate24 r4_41 p118 p131 p10 hr3_40
                                              have p134 := propagate23 r5_51 p117 p132 p118 hr4_50
                                              have p135 := propagate24 r5_51 p117 p132 p118 hr4_50
                                              have p136 := propagate25 r4_52 p135 p133 p132
                                              exact propagate26 r4_61 p134 p132 p136 hr3_60
                                          | true =>
                                            have p137 := propagate18 r3_11 p8 p119
                                            have p138 := propagate27 r3_22 p11 p137
                                            have p139 := propagate22 r3_31 p10 p137 p138 hr2_30
                                            have p140 := propagate23 r4_41 p118 p139 p10 hr3_40
                                            have p141 := propagate24 r4_41 p118 p139 p10 hr3_40
                                            have p142 := propagate23 r5_51 p117 p140 p118 hr4_50
                                            have p143 := propagate24 r5_51 p117 p140 p118 hr4_50
                                            have p144 := propagate25 r4_52 p143 p141 p140
                                            exact propagate26 r4_61 p142 p140 p144 hr3_60
                                        | true =>
                                          have p145 := propagate47 r5_31 p118 p9 hr4_30
                                          exact propagate48 r6_41 p86 p118 p117 p145 hr5_40
                                      | true =>
                                        have p146 := propagate23 r7_51 p114 p117 p86 hr6_50
                                        have p147 := propagate24 r7_51 p114 p117 p86 hr6_50
                                        have p148 := propagate6 r6_61 p146 p117 hr5_60
                                        have p149 := propagate28 r7_42 p115 p147 p86
                                        have p150 := propagate49 r6_52 p147 p148 p117
                                        have p151 := propagate41 r7_33 p116 p149 p88
                                        have p152 := propagate39 r6_41 p86 p117 p150 hr5_40
                                        have p153 := propagate28 r6_21 p1 p152 p5
                                        exact propagate45 r6_32 p88 p150 p153 p151 p152
                                    | true =>
                                      have p154 := propagate35 r8_52 p96 p98 p114
                                      have p155 := propagate50 r8_32 p112 p154 p87 p89
                                      have p156 := propagate13 r7_33 p155 p88
                                      have p157 := propagate14 r7_33 p155 p88
                                      have p158 := propagate15 r7_42 p154 p88 p157 p86
                                      cases p159 : c 4 4 1 with
                                      | false =>
                                        cases p160 : c 4 4 3 with
                                        | false =>
                                          have p161 := propagate51 r5_33 p156 p160
                                          have p162 := propagate15 r5_42 p158 p161 p160 p159
                                          have p163 := propagate15 r4_41 p159 p10 p162 hr3_40
                                          cases p164 : c 2 2 1 with
                                          | false =>
                                            have p165 := propagate21 r3_11 p8 p164
                                            have p166 := propagate8 r3_31 p10 p163 p164 hr2_30
                                            have p167 := propagate9 r3_31 p10 p163 p164 hr2_30
                                            have p168 := propagate10 r2_21 p164 p166 p165 hr1_20
                                            exact propagate11 r3_22 p11 p168 p167 p164
                                          | true =>
                                            have p169 := propagate27 r3_22 p11 p164
                                            exact propagate30 r3_31 p10 p163 p164 p169 hr2_30
                                        | true =>
                                          have p170 := propagate52 r5_33 p156 p160
                                          have p171 := propagate53 r5_31 p9 p170 hr4_30
                                          have p172 := propagate16 r6_41 p86 p171 p158 hr5_40
                                          cases p173 : c 2 2 1 with
                                          | false =>
                                            have p174 := propagate21 r3_11 p8 p173
                                            cases p175 : c 1 3 1 with
                                            | false =>
                                              have p176 := propagate10 r2_21 p173 p175 p174 hr1_20
                                              have p177 := propagate4 r3_22 p11 p176 p173
                                              have p178 := propagate19 r3_31 p10 p173 p177 hr2_30
                                              have p179 := propagate23 r4_41 p159 p178 p10 hr3_40
                                              have p180 := propagate24 r4_41 p159 p178 p10 hr3_40
                                              have p181 := propagate23 r5_51 p172 p179 p159 hr4_50
                                              have p182 := propagate24 r5_51 p172 p179 p159 hr4_50
                                              have p183 := propagate25 r4_52 p182 p180 p179
                                              exact propagate26 r4_61 p181 p179 p183 hr3_60
                                            | true =>
                                              have p184 := propagate23 r3_31 p10 p175 p173 hr2_30
                                              have p185 := propagate23 r4_41 p159 p184 p10 hr3_40
                                              have p186 := propagate24 r4_41 p159 p184 p10 hr3_40
                                              have p187 := propagate23 r5_51 p172 p185 p159 hr4_50
                                              have p188 := propagate24 r5_51 p172 p185 p159 hr4_50
                                              have p189 := propagate25 r4_52 p188 p186 p185
                                              exact propagate26 r4_61 p187 p185 p189 hr3_60
                                          | true =>
                                            have p190 := propagate27 r3_22 p11 p173
                                            have p191 := propagate22 r3_31 p10 p173 p190 hr2_30
                                            have p192 := propagate23 r4_41 p159 p191 p10 hr3_40
                                            have p193 := propagate24 r4_41 p159 p191 p10 hr3_40
                                            have p194 := propagate23 r5_51 p172 p192 p159 hr4_50
                                            have p195 := propagate24 r5_51 p172 p192 p159 hr4_50
                                            have p196 := propagate25 r4_52 p195 p193 p192
                                            exact propagate26 r4_61 p194 p192 p196 hr3_60
                                      | true =>
                                        have p197 := propagate47 r5_31 p159 p9 hr4_30
                                        exact propagate54 r6_41 p86 p159 p197 p158 hr5_40
                                  | true =>
                                    have p198 := propagate55 r8_43 p99 p98 p113
                                    have p199 := propagate56 r8_43 p99 p98 p113
                                    exact propagate45 r8_32 p112 p199 p87 p198 p89
                              | true =>
                                have p200 := propagate55 r8_52 p96 p97 p98
                                have p201 := propagate56 r8_52 p96 p97 p98
                                exact propagate30 r8_41 p90 p201 p89 p200 hr7_40
                            | true =>
                              have p202 := propagate57 r8_61 p91 p97 hr7_60
                              have p203 := propagate10 r8_41 p90 p202 p89 hr7_40
                              exact propagate58 r8_52 p96 p97 p203 p202
                        | true =>
                          have p204 := propagate5 r8_41 p90 p89 hr7_40
                          have p205 := propagate6 r8_41 p90 p89 hr7_40
                          have p206 := propagate28 r9_31 p27 p90 hr8_30
                          have p207 := propagate50 r8_32 p206 p205 p87 p89
                          have p208 := propagate14 r7_33 p207 p88
                          have p209 := propagate15 r7_42 p205 p88 p208 p86
                          have p210 := propagate16 r7_42 p205 p88 p208 p86
                          have p211 := propagate15 r7_51 p204 p86 p210 hr6_50
                          have p212 := propagate42 r6_41 p86 p211 p209 hr5_40
                          cases p213 : c 2 1 0 with
                          | false =>
                            have p214 := propagate13 r3_11 p8 p213
                            have p215 := propagate14 r3_11 p8 p213
                            cases p216 : c 1 3 1 with
                            | false =>
                              have p217 := propagate10 r2_21 p215 p216 p214 hr1_20
                              have p218 := propagate4 r3_22 p11 p217 p215
                              have p219 := propagate19 r3_31 p10 p215 p218 hr2_30
                              have p220 := propagate23 r4_41 p212 p219 p10 hr3_40
                              have p221 := propagate24 r4_41 p212 p219 p10 hr3_40
                              have p222 := propagate23 r5_51 p211 p220 p212 hr4_50
                              have p223 := propagate24 r5_51 p211 p220 p212 hr4_50
                              have p224 := propagate25 r4_52 p223 p221 p220
                              exact propagate26 r4_61 p222 p220 p224 hr3_60
                            | true =>
                              have p225 := propagate23 r3_31 p10 p216 p215 hr2_30
                              have p226 := propagate23 r4_41 p212 p225 p10 hr3_40
                              have p227 := propagate24 r4_41 p212 p225 p10 hr3_40
                              have p228 := propagate23 r5_51 p211 p226 p212 hr4_50
                              have p229 := propagate24 r5_51 p211 p226 p212 hr4_50
                              have p230 := propagate25 r4_52 p229 p227 p226
                              exact propagate26 r4_61 p228 p226 p230 hr3_60
                          | true =>
                            have p231 := propagate18 r3_11 p8 p213
                            have p232 := propagate27 r3_22 p11 p231
                            have p233 := propagate22 r3_31 p10 p231 p232 hr2_30
                            have p234 := propagate23 r4_41 p212 p233 p10 hr3_40
                            have p235 := propagate24 r4_41 p212 p233 p10 hr3_40
                            have p236 := propagate23 r5_51 p211 p234 p212 hr4_50
                            have p237 := propagate24 r5_51 p211 p234 p212 hr4_50
                            have p238 := propagate25 r4_52 p237 p235 p234
                            exact propagate26 r4_61 p236 p234 p238 hr3_60
                      | true =>
                        have p239 := propagate18 r7_22 p87 p1
                        have p240 := propagate53 r7_31 p1 p239 hr6_30
                        have p241 := propagate4 r9_22 p84 p87 p13
                        have p242 := propagate20 r9_31 p27 p241 hr8_30
                        have p243 := propagate5 r8_32 p241 p87 p240
                        have p244 := propagate6 r8_32 p241 p87 p240
                        have p245 := propagate16 r8_41 p242 p240 p243 hr7_40
                        have p246 := propagate27 r7_33 p244 p239
                        have p247 := propagate22 r7_42 p243 p239 p246 p86
                        have p248 := propagate19 r7_51 p245 p86 p247 hr6_50
                        cases p249 : c 4 4 1 with
                        | false =>
                          cases p250 : c 4 3 2 with
                          | false =>
                            have p251 := propagate36 r5_31 p249 p9 p250 hr4_30
                            have p252 := propagate28 r6_21 p1 p251 p5
                            have p253 := propagate29 r6_32 p239 p252 p251
                            have p254 := propagate40 r6_32 p239 p252 p251
                            have p255 := propagate22 r6_41 p86 p251 p253 hr5_40
                            have p256 := propagate40 r6_52 p247 p253 p255
                            have p257 := propagate8 r6_43 p246 p256 p254 p253
                            have p258 := propagate15 r5_42 p253 p250 p257 p249
                            have p259 := propagate15 r4_41 p249 p10 p258 hr3_40
                            cases p260 : c 2 1 0 with
                            | false =>
                              have p261 := propagate13 r3_11 p8 p260
                              have p262 := propagate14 r3_11 p8 p260
                              have p263 := propagate8 r3_31 p10 p259 p262 hr2_30
                              have p264 := propagate9 r3_31 p10 p259 p262 hr2_30
                              have p265 := propagate10 r2_21 p262 p263 p261 hr1_20
                              exact propagate11 r3_22 p11 p265 p264 p262
                            | true =>
                              have p266 := propagate18 r3_11 p8 p260
                              have p267 := propagate27 r3_22 p11 p266
                              exact propagate30 r3_31 p10 p259 p266 p267 hr2_30
                          | true =>
                            have p268 := propagate53 r5_31 p9 p250 hr4_30
                            cases p269 : c 5 4 2 with
                            | false =>
                              have p270 := propagate16 r6_41 p86 p268 p269 hr5_40
                              cases p271 : c 2 2 1 with
                              | false =>
                                have p272 := propagate21 r3_11 p8 p271
                                cases p273 : c 1 3 1 with
                                | false =>
                                  have p274 := propagate10 r2_21 p271 p273 p272 hr1_20
                                  have p275 := propagate4 r3_22 p11 p274 p271
                                  have p276 := propagate19 r3_31 p10 p271 p275 hr2_30
                                  have p277 := propagate23 r4_41 p249 p276 p10 hr3_40
                                  have p278 := propagate24 r4_41 p249 p276 p10 hr3_40
                                  have p279 := propagate23 r5_51 p270 p277 p249 hr4_50
                                  have p280 := propagate24 r5_51 p270 p277 p249 hr4_50
                                  have p281 := propagate25 r4_52 p280 p278 p277
                                  exact propagate26 r4_61 p279 p277 p281 hr3_60
                                | true =>
                                  have p282 := propagate23 r3_31 p10 p273 p271 hr2_30
                                  have p283 := propagate23 r4_41 p249 p282 p10 hr3_40
                                  have p284 := propagate24 r4_41 p249 p282 p10 hr3_40
                                  have p285 := propagate23 r5_51 p270 p283 p249 hr4_50
                                  have p286 := propagate24 r5_51 p270 p283 p249 hr4_50
                                  have p287 := propagate25 r4_52 p286 p284 p283
                                  exact propagate26 r4_61 p285 p283 p287 hr3_60
                              | true =>
                                have p288 := propagate27 r3_22 p11 p271
                                have p289 := propagate22 r3_31 p10 p271 p288 hr2_30
                                have p290 := propagate23 r4_41 p249 p289 p10 hr3_40
                                have p291 := propagate24 r4_41 p249 p289 p10 hr3_40
                                have p292 := propagate23 r5_51 p270 p290 p249 hr4_50
                                have p293 := propagate24 r5_51 p270 p290 p249 hr4_50
                                have p294 := propagate25 r4_52 p293 p291 p290
                                exact propagate26 r4_61 p292 p290 p294 hr3_60
                            | true =>
                              have p295 := propagate19 r6_41 p86 p268 p269 hr5_40
                              have p296 := propagate25 r6_52 p247 p269 p295
                              exact propagate26 r6_61 p248 p295 p296 hr5_60
                        | true =>
                          have p297 := propagate47 r5_31 p249 p9 hr4_30
                          have p298 := propagate23 r6_41 p86 p249 p297 hr5_40
                          have p299 := propagate24 r6_41 p86 p249 p297 hr5_40
                          have p300 := propagate25 r6_52 p247 p299 p298
                          exact propagate26 r6_61 p248 p298 p300 hr5_60
                    | true =>
                      have p301 := propagate47 r7_31 p86 p1 hr6_30
                      have p302 := propagate10 r8_21 p13 p301 p3 hr7_20
                      have p303 := propagate4 r9_22 p84 p302 p13
                      have p304 := propagate20 r9_31 p27 p303 hr8_30
                      have p305 := propagate5 r8_32 p303 p302 p301
                      exact propagate54 r8_41 p304 p86 p301 p305 hr7_40
                | true =>
                  have p306 := propagate55 r10_32 p24 p25 p26
                  have p307 := propagate56 r10_32 p24 p25 p26
                  exact propagate30 r10_21 p12 p307 p14 p306 hr9_20
              | true =>
                have p308 := propagate57 r10_41 p20 p25 hr9_40
                have p309 := propagate10 r10_21 p12 p308 p14 hr9_20
                exact propagate58 r10_32 p24 p25 p309 p308
          | true =>
            have p310 := propagate59 r9_11 p13 p4
            have p311 := propagate23 r10_21 p12 p13 p310 hr9_20
            have p312 := propagate24 r10_21 p12 p13 p310 hr9_20
            have p313 := propagate18 r9_22 p312 p13
            exact propagate26 r9_31 p311 p13 p313 hr8_30
        | true =>
          have p314 := propagate59 r11_11 p12 hm
          have p315 := propagate60 r12_10 hr11_20 hr11_00 p314
          have p316 := propagate27 r13_11 p2 p315
          have p317 := propagate23 r12_21 p316 p12 p314 hr11_20
          have p318 := propagate24 r12_21 p316 p12 p314 hr11_20
          have p319 := propagate18 r11_22 p318 p12
          exact propagate26 r11_31 p317 p12 p319 hr10_30
      | true =>
        have p320 := propagate27 r5_11 p6 p7
        exact propagate61 r5_20 p5 hr4_30 p7 p320
    | true =>
      have p321 := propagate62 r5_20 p5 hr3_20 hr4_30
      have p322 := propagate1 r5_20 p5 hr4_30
      have p323 := propagate63 r6_10 a p5 hr5_00
      exact propagate64 r5_11 p323 p322 p321

private theorem gstep (c e w n s : Bool) :
    (782:ℕ).testBit (c.toNat + 2 * (e.toNat+w.toNat+n.toNat+s.toNat)) = gate c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

open Rule782 Rule782.Rule782Core

private theorem flip (t i j : ℕ) :
    cell 782 t i j = cell 782 t (max i j : ℕ) (min i j : ℕ) := by
  rcases le_total j i with h|h
  · rw [max_eq_left h,min_eq_right h]
  · rw [max_eq_right h,min_eq_left h,cell_swap]

private theorem advance (m : ℕ) (hm : m%2=1) (t x y : ℕ)
    (ht : (t+x+y)%2=1) (_ : y ≤ x) (hx : 1 ≤ x) :
    let c (s i j : ℕ) := cell 782 (m+s) i j
    c (t+2) x y = gate (c t x y) (c (t+1) (x+1) y)
        (c (t+1) (max (x-1) y) (min (x-1) y))
        (c (t+1) (max x (y+1)) (min x (y+1)))
        (c (t+1) x (if y=0 then 1 else y-1)) := by
  dsimp only
  have south : cell 782 (m+t+1) x ((y:ℤ)-1) =
      cell 782 (m+t+1) x ((if y=0 then 1 else y-1 : ℕ) : ℤ) := by
    by_cases h : y = 0
    · subst y
      exact cell_neg_j _ _ 1
    · rw [if_neg h,Nat.cast_sub (by omega : 1 ≤ y),Nat.cast_one]
  rw [← Nat.add_assoc,← Nat.add_assoc m t 1, evolve (m+t+1), paired (m+t) x y (by omega)]
  rw [← flip _ (x-1) y, ← flip _ x (y+1), Nat.cast_sub hx, Nat.cast_add, Nat.cast_add,
    Nat.cast_one, ← south]
  exact gstep _ _ _ _ _

/-- All the axis inputs used by the cone follow from the moving band and
the invariant around the origin. -/
private theorem quiet (m : ℕ) (hm : 21 ≤ m) (t x : ℕ) (ht : 1 ≤ t)
    (hx : 2 ≤ x) (hx' : x ≤ t+5) : cell 782 (m+t) x 0 = false := by
  have start : 22 ≤ m+t := by omega
  by_cases h : x=2
  · subst x
    exact (safeAxis (m+t) start).2
  exact (invariant (m+t) start).2 x (by omega) (by omega)

theorem interpolate {n : ℕ} (hn : 27 ≤ n) (ho : n%2=1)
    (a : cell 782 n 1 0 = true) (b : cell 782 (n+8) 1 0 = true) :
    cell 782 (n+4) 1 0 = true := by
  let m := n-6
  have core := cone (fun t x y => cell 782 (m+t) x y) (advance m (by unfold m;omega))
    (fun t => origin (m+t)) (quiet m (by unfold m;omega))
  rw [show m+6=n by unfold m;omega,show m+14=n+8 by unfold m;omega,
      show m+10=n+4 by unfold m;omega] at core
  exact core a b
end Gap75

theorem OMA.solution : OMA.R_oeis_a284024_R2.H2 := by
  intro n hn ho
  exact Gap75.interpolate (by omega) ho

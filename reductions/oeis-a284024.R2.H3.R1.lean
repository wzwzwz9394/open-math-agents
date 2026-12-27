import OMAReductions.R_oeis_a284024_R2

-- Reduction oeis-a284024.R2.H3.R1 of step oeis-a284024.R2.H3
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a284024_R2_H3_R1

/-!
## A clock driven by three sites on the eleventh diagonal

Write ij for the site (i,j). Two sites are required to be dark on odd
generations. The third, 74, can follow an arbitrary binary sequence as
long as its values occur in pairs. In particular we need no fixed period
for 74, 73 or 64. On a pair of odd generations with input x at 74, the
intervening 73 and 64 both read !x and the values at 54 are true, x.

The local six-site argument below is related to the five-input test for
the sister sequence by @AvPrince26. We retain 61 in the inner state.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284027.R2.H2.R1.H2.R2.lean#L12-L94 (via LTS Wiki)
The phase and axis arguments use @NOELOO6's and @drdedge's certificates,
with their respective attributions below. The sampled target is due to
@ipt01titus.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/303067
-/
open OMA.S_oeis_a284024 (cell)

def H1 : Prop := ∀ t : ℕ, 29 ≤ t → t%2=1 → cell 782 t 8 3 = false

def H2 : Prop := ∀ t : ℕ, 29 ≤ t → t%2=1 → cell 782 t 6 5 = false

def H3 : Prop := ∀ t : ℕ, 29 ≤ t → t%4=1 → cell 782 (t+2) 7 4 = cell 782 t 7 4



-- The reflection and transposition lemmas are from @NOELOO6's reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284024.R1.lean#L50-L78 (via LTS Wiki)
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

private lemma gate (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = (782 : ℕ).testBit ((cell 782 t i j).toNat + 2 *
      ((cell 782 t (i + 1) j).toNat + (cell 782 t (i - 1) j).toNat +
      (cell 782 t i (j + 1)).toNat + (cell 782 t i (j - 1)).toNat)) := rfl

/- At odd times the six indicated sites suffice to drive the clock for two
steps. A simultaneous firing of all four exterior sites is the only possible
obstruction to restoring the six sites at the end of those steps. -/
set_option maxHeartbeats 1000000 in
lemma stable
    (dark : ∀ t x : ℕ, 29 ≤ t → 2 ≤ x → x ≤ 8 → cell 782 t x 0 = false)
    (origin : ∀ t, cell 782 t 0 0 = true)
    (paired : ∀ (t : ℕ) (i j : ℤ), ((t : ℤ) - i - j) % 2 = 0 →
      cell 782 (t + 1) i j = cell 782 t i j)
    (t : ℕ) (ht : 29 ≤ t) (ho : t % 2 = 1)
    (I : cell 782 t 2 1 = true ∧ cell 782 t 4 1 = true ∧
      cell 782 t 5 2 = true ∧ cell 782 t 6 1 = true ∧
      cell 782 t 3 2 = false ∧ cell 782 t 3 3 = false)
    (avoid : ¬ (cell 782 t 4 3 = true ∧ cell 782 t 5 4 = true ∧
      cell 782 t 6 3 = true ∧ cell 782 t 7 2 = true)) :
    (cell 782 (t + 2) 2 1 = true ∧ cell 782 (t + 2) 4 1 = true ∧
      cell 782 (t + 2) 5 2 = true ∧ cell 782 (t + 2) 6 1 = true ∧
      cell 782 (t + 2) 3 2 = false ∧ cell 782 (t + 2) 3 3 = false) ∧
    cell 782 (t + 2) 1 0 = !(cell 782 t 1 0) := by
  obtain ⟨a21, a41, a52, a61, a32, a33⟩ := I
  have a30 : cell 782 t 3 0 = false := dark t 3 ht (by decide) (by decide)
  have a50 : cell 782 t 5 0 = false := dark t 5 ht (by decide) (by decide)
  have a70 : cell 782 t 7 0 = false := dark t 7 ht (by decide) (by decide)
  have b20 : cell 782 (t + 1) 2 0 = false := dark _ 2 (by omega) (by decide) (by decide)
  have b40 : cell 782 (t + 1) 4 0 = false := dark _ 4 (by omega) (by decide) (by decide)
  have b60 : cell 782 (t + 1) 6 0 = false := dark _ 6 (by omega) (by decide) (by decide)
  -- First half of the update. The diagonal next to the origin copies the clock.
  have b11 : cell 782 (t + 1) 1 1 = cell 782 t 1 0 := by
    rw [gate]
    norm_num only
    rw [cell_swap t 1 0, cell_swap t 2 1, a21]
    cases cell 782 t 1 1 <;> cases cell 782 t 1 0 <;> rfl
  have b22 : cell 782 (t + 1) 2 2 = false := by
    rw [gate]
    norm_num only
    rw [cell_swap t 2 1, cell_swap t 3 2, a21, a32]
    cases cell 782 t 2 2 <;> rfl
  have b31 : cell 782 (t + 1) 3 1 = false := by
    rw [gate]
    norm_num only
    rw [a41, a21, a32, a30]
    cases cell 782 t 3 1 <;> rfl
  have b33 : cell 782 (t + 1) 3 3 = false := by
    rw [gate]
    norm_num only
    rw [cell_swap t 3 2, cell_swap t 4 3, a32, a33]
    cases cell 782 t 4 3 <;> rfl
  have b42 : cell 782 (t + 1) 4 2 = false := by
    rw [gate]
    norm_num only
    rw [a52, a32, a41]
    cases cell 782 t 4 2 <;> cases cell 782 t 4 3 <;> rfl
  have b51 : cell 782 (t + 1) 5 1 = false := by
    rw [gate]
    norm_num only
    rw [a61, a41, a52, a50]
    cases cell 782 t 5 1 <;> rfl
  -- With two known live neighbours, (6,2) can only fire with both other
  -- neighbours live. This in turn forces (7,1) and (5,3) to be dark.
  have b62 : cell 782 (t + 1) 6 2 = true →
      cell 782 t 7 2 = true ∧ cell 782 t 6 3 = true := by
    rw [gate]
    norm_num only
    rw [a52, a61]
    cases cell 782 t 6 2 <;> cases cell 782 t 7 2 <;> cases cell 782 t 6 3 <;> decide
  have b71 (h : cell 782 (t + 1) 6 2 = true) : cell 782 (t + 1) 7 1 = false := by
    rw [gate]
    norm_num only
    rw [a61, (b62 h).1, a70]
    cases cell 782 t 7 1 <;> cases cell 782 t 8 1 <;> rfl
  have b53 (h : cell 782 (t + 1) 6 2 = true) : cell 782 (t + 1) 5 3 = false := by
    obtain ⟨a72, a63⟩ := b62 h
    have both : ¬ (cell 782 t 4 3 = true ∧ cell 782 t 5 4 = true) :=
      fun h' => avoid ⟨h'.1, h'.2, a63, a72⟩
    rw [gate]
    norm_num only
    rw [a63, a52]
    revert both
    cases cell 782 t 5 3 <;> cases cell 782 t 4 3 <;> cases cell 782 t 5 4 <;> decide
  -- Second half. Each of (5,2) and (6,1) now has at most one live neighbour.
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [gate (t + 1)]
    norm_num only
    rw [paired t 2 1 (by omega), a21, b31, b22, b20]
    cases cell 782 (t + 1) 1 1 <;> rfl
  · rw [gate (t + 1)]
    norm_num only
    rw [paired t 4 1 (by omega), a41, b51, b31, b42, b40]
    rfl
  · rw [gate (t + 1)]
    norm_num only
    rw [paired t 5 2 (by omega), a52, b42, b51]
    cases h : cell 782 (t + 1) 6 2 with
    | false => cases cell 782 (t + 1) 5 3 <;> rfl
    | true =>
        rw [b53 h]
        rfl
  · rw [gate (t + 1)]
    norm_num only
    rw [paired t 6 1 (by omega), a61, b51, b60]
    cases h : cell 782 (t + 1) 6 2 with
    | false => cases cell 782 (t + 1) 7 1 <;> rfl
    | true =>
        rw [b71 h]
        rfl
  · rw [gate (t + 1)]
    norm_num only
    rw [paired t 3 2 (by omega), a32, b42, b22, b33, b31]
    rfl
  · rw [paired (t + 1) 3 3 (by omega), b33]
  · rw [gate (t + 1)]
    norm_num only
    rw [cell_neg_j (t + 1) 1 1, b20, origin, b11, paired t 1 0 (by omega)]
    cases cell 782 t 1 0 <;> rfl


-- The exterior band and axis symmetry calculations adapt the work of @NOELOO6,
-- @qu1r0ra, @thehalvo, @Rakushiroii and @drdedge, in the form given in R3.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284027.R3.lean (via LTS Wiki)
private theorem cell_succ (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j =
      (fun (c e w n s : Bool) => if e.toNat + w.toNat + n.toNat + s.toNat = 0 then c
       else decide (e.toNat + w.toNat + n.toNat + s.toNat = 1 ∨ e.toNat + w.toNat + n.toNat + s.toNat = 4))
      (cell 782 t i j) (cell 782 t (i + 1) j) (cell 782 t (i - 1) j)
      (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := by
  simp only [cell]
  generalize cell 782 t i j = c
  generalize cell 782 t (i+1) j = e
  generalize cell 782 t (i-1) j = w
  generalize cell 782 t i (j+1) = n
  generalize cell 782 t i (j-1) = s
  revert c e w n s
  decide +kernel

private lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

private lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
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

lemma paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  let u (a b c d e : Bool) := (782 : ℕ).testBit
    (a.toNat + 2 * (b.toNat + c.toNat + d.toNat + e.toNat))
  have step (n : ℕ) (x y : ℤ) :
      cell 782 (n + 1) x y = u (cell 782 n x y) (cell 782 n (x+1) y)
        (cell 782 n (x-1) y) (cell 782 n x (y+1)) (cell 782 n x (y-1)) := rfl
  have fixed (a b c d e : Bool) : u (u a b c d e) b c d e = u a b c d e := by
    unfold u
    revert a b c d e
    decide +kernel
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [step, dead (i+1) j (by omega), dead (i-1) j (by omega),
      dead i (j+1) (by omega), dead i (j-1) (by omega)]
    unfold u
    cases cell 782 0 i j <;> rfl
  | succ t ih =>
    rw [step (t+1), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega), step t i j, fixed]

-- Origin symmetry from @NOELOO6, PR #142943
lemma origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := cell_neg_j t 0 1
    rw [cell_succ]
    norm_num only
    rw [ih,hw,hs,hn]
    cases cell 782 t 1 0 <;> rfl

-- @NOELOO6's moving border and the finite patch invariant adapted from @thehalvo.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284024.R1.lean#L243-L525 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/136697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
lemma dark : ∀ t x : ℕ, 29 ≤ t → 2 ≤ x → x ≤ 8 → cell 782 t x 0 = false := by
  let rule782 (c e w n s : Bool) := if e.toNat + w.toNat + n.toNat + s.toNat = 0 then c
       else decide (e.toNat + w.toNat + n.toNat + s.toNat = 1 ∨ e.toNat + w.toNat + n.toNat + s.toNat = 4)
  let bit782 (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1

  let gridRow : ℕ → ℕ → ℕ := fun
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

  let gridVal (t i j : ℕ) : Bool :=
    if t < i + j then false else bit782 (gridRow t (min i j)) (max i j)

  have gridVal_symm (t i j : ℕ) : gridVal t j i = gridVal t i j := by
    simp only [gridVal, Nat.add_comm j i, min_comm j i, max_comm j i]

  let stepGridVal (t i j : ℕ) : Bool :=
    rule782
      (gridVal t i j)
      (gridVal t (i + 1) j)
      (gridVal t (if i = 0 then 1 else i - 1) j)
      (gridVal t i (j + 1))
      (gridVal t i (if j = 0 then 1 else j - 1))

  have gridStep0 :
      ∀ t : Fin 8, ∀ i : Fin 23, ∀ j : Fin 12,
        i.val + j.val ≤ t.val + 1 → j.val ≤ i.val →
        stepGridVal (t.val) i.val j.val = gridVal (t.val + 1) i.val j.val := by
    decide +kernel

  have gridStep1 :
      ∀ t : Fin 7, ∀ i : Fin 23, ∀ j : Fin 12,
        i.val + j.val ≤ t.val + 8 + 1 → j.val ≤ i.val →
        stepGridVal (t.val + 8) i.val j.val = gridVal (t.val + 8 + 1) i.val j.val := by
    decide +kernel

  have gridStep2 :
      ∀ t : Fin 4, ∀ i : Fin 23, ∀ j : Fin 12,
        i.val + j.val ≤ t.val + 15 + 1 → j.val ≤ i.val →
        stepGridVal (t.val + 15) i.val j.val = gridVal (t.val + 15 + 1) i.val j.val := by
    decide +kernel

  have gridStep3 :
      ∀ t : Fin 3, ∀ i : Fin 23, ∀ j : Fin 12,
        i.val + j.val ≤ t.val + 19 + 1 → j.val ≤ i.val →
        stepGridVal (t.val + 19) i.val j.val = gridVal (t.val + 19 + 1) i.val j.val := by
    decide +kernel

  have gridVal_step_ok (t i j : ℕ) (ht : t < 22) (hij : i + j ≤ t + 1) (hji : j ≤ i) :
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

  have natAbs_sub_one (k : ℕ) :
      ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
    cases k with
    | zero => rfl
    | succ k => simp

  have cell_eq_gridVal (t : ℕ) (ht : t ≤ 22) (i j : ℤ) :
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
        decide +kernel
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

  let bandRow : ℕ → ℕ → ℕ := fun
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

  let tv (r y k : ℕ) : Bool := if k < 2 then false else bit782 (bandRow r y) (k - 2)

  have bandCert : ∀ r : Fin 8, ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
      rule782 (tv r.val y.val (e.val + 1)) (tv r.val y.val e.val) (tv r.val y.val (e.val + 2))
        (tv r.val (y.val + 1) e.val)
        (if y.val = 0 then tv r.val 1 e.val else tv r.val (y.val - 1) (e.val + 2)) =
      tv ((r.val + 1) % 8) y.val (e.val + 2) := by
    decide +kernel

  have tvEdge : ∀ r : Fin 8, tv r.val 0 17 = false ∧ tv r.val 0 18 = false := by
    decide +kernel

  let Inv (t : ℕ) : Prop :=
    ∀ (x j : ℤ) (y k : ℕ), j = y → x + y + k = t + 3 → k + 2 * y ≤ 18 →
      cell 782 t x j = tv (t % 8) y k

  let Mid (t : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

  have inv_small (t : ℕ) (ht : 8 ≤ t) (x j : ℤ) (y k : ℕ) (hj : j = y)
      (hx : x + y + k = t + 3) (hb : k + 2 * y ≤ 18) (hk : k < 2) : cell 782 t x j = false :=
    cell_outside t x j (by subst hj; omega)

  have inv_step (t : ℕ) (ht : 22 ≤ t) (ih : Inv t) : Inv (t + 1) := by
    intro x j y k hj hx hb
    by_cases hk : k < 2
    · rw [inv_small (t + 1) (by omega) x j y k hj (by omega) hb hk]
      simp only [tv, if_pos hk]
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

  have mid_step (t : ℕ) (hI : Inv t) (hM : Mid t) (h2 : cell 782 t 2 0 = false) :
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

  have inv_base_fin : ∀ y : Fin 9, ∀ k : Fin 19, 2 ≤ k.val → k.val + 2 * y.val ≤ 18 →
      gridVal 22 (25 - k.val - y.val) y.val = tv (22 % 8) y.val k.val := by
    decide +kernel

  have inv_base : Inv 22 := by
    intro x j y k hj hx hb
    by_cases hk : k < 2
    · rw [inv_small 22 (by norm_num) x j y k hj hx hb hk]
      simp only [tv, if_pos hk]
    · subst hj
      rw [cell_eq_gridVal 22 le_rfl, show x.natAbs = 25 - k - y by omega, Int.natAbs_natCast]
      exact inv_base_fin ⟨y, by omega⟩ ⟨k, by omega⟩ (show 2 ≤ k by omega) hb

  have mid_base_fin : ∀ x : Fin 7, 3 ≤ x.val → gridVal 22 x.val 0 = false := by
    decide +kernel

  have mid_base : Mid 22 := by
    intro x h3 h
    rw [cell_eq_gridVal 22 le_rfl, Int.natAbs_natCast, Int.natAbs_zero]
    exact mid_base_fin ⟨x, by omega⟩ h3

  let update (c e w n s : Bool) : Bool :=
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

  have evolve (t : ℕ) (i j : ℤ) :
      cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
        (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl

  -- Eight cells, ordered by row, suffice. The three boundary inputs at x = 4
  -- can vary freely because the certificate checks all their assignments.
  let Patch := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool
  let readPatch (t : ℕ) : Patch :=
    ⟨cell 782 t 1 0, cell 782 t 1 1, cell 782 t 2 0, cell 782 t 2 1,
     cell 782 t 2 2, cell 782 t 3 1, cell 782 t 3 2, cell 782 t 3 3⟩

  let oddTime (t : ℕ) : Bool := decide (t % 2 = 1)

  let advance (odd : Bool) (p : Patch) (c41 c42 c43 : Bool) : Patch :=
    if odd then
      ⟨p.1, update p.2.1 p.2.2.2.1 p.1 p.2.2.2.1 p.1,
       update p.2.2.1 false p.1 p.2.2.2.1 p.2.2.2.1, p.2.2.2.1,
       update p.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.1,
       update p.2.2.2.2.2.1 c41 p.2.2.2.1 p.2.2.2.2.2.2.1 false, p.2.2.2.2.2.2.1,
       update p.2.2.2.2.2.2.2 c43 p.2.2.2.2.2.2.1 c43 p.2.2.2.2.2.2.1⟩
    else
      ⟨update p.1 p.2.2.1 true p.2.1 p.2.1, p.2.1, p.2.2.1,
       update p.2.2.2.1 p.2.2.2.2.2.1 p.2.1 p.2.2.2.2.1 p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
       update p.2.2.2.2.2.2.1 c42 p.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩

  have read_advance (t : ℕ) (h3 : cell 782 t 3 0 = false) :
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
      norm_num only
      simp only [h01, h12, h23, h34, h2m, h3]
    · simp only [readPatch, advance, oddTime, h, decide_false, Bool.false_eq_true, if_false]
      rw [evolve t 1 0, paired t 1 1 (by omega), paired t 2 0 (by omega), evolve t 2 1,
        paired t 2 2 (by omega), paired t 3 1 (by omega), evolve t 3 2, paired t 3 3 (by omega)]
      norm_num only
      simp only [origin, h1m]

  let code (p : Patch) : ℕ :=
    p.1.toNat + 2 * p.2.1.toNat + 4 * p.2.2.1.toNat + 8 * p.2.2.2.1.toNat +
    16 * p.2.2.2.2.1.toNat + 32 * p.2.2.2.2.2.1.toNat + 64 * p.2.2.2.2.2.2.1.toNat + 128 * p.2.2.2.2.2.2.2.toNat

  /- Each list contains the possible patches at one parity. The certificate
  checks every exterior input and every transition, including the return from
  odd to even time. -/
  let allowed (odd : Bool) (p : Patch) : Bool :=
    let codes : List ℕ := if odd then
      [9, 10, 18, 25, 34, 41, 50, 73, 74, 82, 89, 98, 105, 137, 138, 146, 153, 162,
       169, 178, 201, 202, 242]
      else
      [8, 11, 18, 34, 40, 43, 50, 66, 88, 91, 98, 136, 139, 146, 162, 168, 171, 178,
       194, 216, 219, 226]
    codes.contains (code p)

  have certificate :
      ∀ odd a b c d e f g h : Bool, allowed odd ⟨a,b,c,d,e,f,g,h⟩ = true →
        c = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd ⟨a,b,c,d,e,f,g,h⟩ x y z) = true := by
    decide +kernel

  have certified (odd : Bool) (p : Patch) (hp : allowed odd p = true) :
      p.2.2.1 = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd p x y z) = true := by
    exact certificate _ _ _ _ _ _ _ _ _ hp

  let Middle (t : ℕ) : Prop :=
    ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

  have middle_next (t : ℕ) (ht : 22 ≤ t) (hm : Middle t) (h2 : cell 782 t 2 0 = false) :
      Middle (t + 1) := by
    apply mid_step t _ hm h2
    clear hm h2
    induction t, ht using Nat.le_induction with
    | base => exact inv_base
    | succ t ht ih => exact inv_step t ht ih

  have initial : allowed (oddTime 22) (readPatch 22) = true := by
    unfold readPatch
    simp only [cell_eq_gridVal 22 le_rfl]
    decide +kernel

  have invariant (t : ℕ) (ht : 22 ≤ t) :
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

  intro t x ht hx h
  have I := invariant t (by omega)
  by_cases h2 : x = 2
  · subst x
    exact (certified _ _ I.1).1
  · exact I.2 x (by omega) (by omega)


-- Packed grid certificate adapted from @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284027.R3.lean#L86-L227 (via LTS Wiki)
set_option maxHeartbeats 25000000 in
lemma seed29 :
    cell 782 29 1 0 = true ∧
    (cell 782 29 2 1 = true ∧ cell 782 29 4 1 = true ∧
      cell 782 29 5 2 = true ∧ cell 782 29 6 1 = true ∧
      cell 782 29 3 2 = false ∧ cell 782 29 3 3 = false) ∧
    cell 782 29 8 1 = true ∧ cell 782 29 7 2 = true ∧
    cell 782 29 5 5 = false ∧ cell 782 29 4 3 = true ∧ cell 782 29 6 3 = false ∧
    cell 782 29 5 4 = true := by
  let gate (x a b c d : ℕ) : ℕ :=
    let any := a ||| b ||| c ||| d
    let many := (a &&& b) ||| (c &&& d) ||| ((a ||| b) &&& (c ||| d))
    (any ^^^ many) ||| (x ^^^ (x &&& any)) ||| (a &&& b &&& c &&& d)
  have bit_gate (x a b c d k : ℕ) :
      (gate x a b c d).testBit k = (782 : ℕ).testBit
        ((x.testBit k).toNat + 2*((a.testBit k).toNat + (b.testBit k).toNat +
         (c.testBit k).toNat + (d.testBit k).toNat)) := by
    simp only [gate, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    generalize x.testBit k = p
    generalize a.testBit k = q
    generalize b.testBit k = r
    generalize c.testBit k = s
    generalize d.testBit k = t
    revert p q r s t
    decide +kernel

  let idx (n : ℕ) (i j : ℤ) := (n+i).toNat + (n+j).toNat * (2*n+1)
  let grid (n : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ)
    (1 <<< idx n 0 0) (fun _ x => gate x (x >>> 1) (x <<< 1) (x >>> (2*n+1)) (x <<< (2*n+1)))
  have gz (n : ℕ) : grid n 0 = 1 <<< idx n 0 0 := rfl
  have gs (n t : ℕ) : grid n (t+1) = gate (grid n t) (grid n t >>> 1) (grid n t <<< 1)
      (grid n t >>> (2*n+1)) (grid n t <<< (2*n+1)) := rfl
  have exact_grid (n t : ℕ) (i j : ℤ)
      (hi : - (n : ℤ) + t ≤ i ∧ i + t ≤ n)
      (hj : - (n : ℤ) + t ≤ j ∧ j + t ≤ n) :
      (grid n t).testBit (idx n i j) = cell 782 t i j := by
    induction t generalizing i j with
    | zero =>
      rw [gz, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, cell]
      congr 1
      apply propext
      unfold idx
      have h : (n+i).toNat ≤ 2*n := by omega
      constructor
      · intro e
        have eq : (n+j).toNat = (n+(0:ℤ)).toNat := by
          rcases lt_trichotomy (n+j).toNat (n+(0:ℤ)).toNat with l|l|l
          · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
          · exact l
          · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
        rw [eq] at e
        omega
      · rintro ⟨rfl,rfl⟩
        rfl
    | succ t ih =>
      have v : (n+j).toNat = (n+(j-1)).toNat + 1 := by omega
      have w : (n+(j+1)).toNat = (n+j).toNat + 1 := by omega
      have e : idx n i j = idx n i (j-1) + (2*n+1) := by
        unfold idx
        rw [v, Nat.add_mul, one_mul, add_assoc]
      have f : 2*n+1 + idx n i j = idx n i (j+1) := by
        unfold idx
        rw [w, Nat.add_mul, one_mul]
        omega
      have g : 1 + idx n i j = idx n (i+1) j := by unfold idx; omega
      have h : idx n i j = idx n (i-1) j + 1 := by unfold idx; omega
      rw [gs]
      rw [bit_gate, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, g, f,
        decide_eq_true (show idx n i j ≥ 1 by omega),
        decide_eq_true (show idx n i j ≥ 2*n+1 by omega),
        show idx n i j - 1 = idx n (i-1) j by omega,
        show idx n i j - (2*n+1) = idx n i (j-1) by omega,
        Bool.true_and, Bool.true_and, ih i j (by omega) (by omega),
        ih (i+1) j (by omega) (by omega), ih (i-1) j (by omega) (by omega),
        ih i (j+1) (by omega) (by omega), ih i (j-1) (by omega) (by omega), cell]
  all_goals
    repeat' apply And.intro
  all_goals
    rw [← exact_grid 44 29 _ _ (by omega) (by omega)]
    decide +kernel

lemma driver (t : ℕ) (odd : t % 2 = 1)
    (a83 : cell 782 t 8 3 = false) (a65 : cell 782 t 6 5 = false)
    (a72 : cell 782 t 7 2 = true) (a63 : cell 782 t 6 3 = false)
    (a43 : cell 782 t 4 3 = true) (b53 : cell 782 (t + 1) 5 3 = false)
    (b55 : cell 782 (t + 1) 5 5 = false)
    (initial : cell 782 t 5 4 = true ∨
      (cell 782 t 5 4 = cell 782 t 7 4 ∧ cell 782 t 6 4 = !(cell 782 t 7 4))) :
    cell 782 (t + 1) 7 3 = !(cell 782 t 7 4) ∧
    cell 782 (t + 1) 6 4 = !(cell 782 t 7 4) ∧
    cell 782 (t + 2) 5 4 = (if cell 782 t 5 4 then cell 782 t 7 4 else true) := by
  have b44 : cell 782 (t + 1) 4 4 = cell 782 t 5 4 := by
    rw [gate]
    norm_num only
    rw [cell_swap t 5 4, cell_swap t 4 3, a43]
    cases cell 782 t 4 4 <;> cases cell 782 t 5 4 <;> rfl
  have b64 : cell 782 (t + 1) 6 4 = !(cell 782 t 7 4) := by
    rw [gate]
    norm_num only
    rw [a65, a63]
    revert initial
    cases cell 782 t 5 4 <;> cases cell 782 t 6 4 <;> cases cell 782 t 7 4 <;> decide
  refine ⟨?_, b64, ?_⟩
  · rw [gate]
    norm_num only
    rw [a83, a63, a72]
    cases cell 782 t 7 3 <;> cases cell 782 t 7 4 <;> rfl
  · rw [gate (t + 1)]
    norm_num only
    rw [paired t 5 4 (by omega), b64, b44, b55, b53]
    revert initial
    cases cell 782 t 5 4 <;> cases cell 782 t 6 4 <;> cases cell 782 t 7 4 <;> decide


/- The extra sites allow 73 and 64 to switch off together without
affecting the inner clock. -/
set_option maxHeartbeats 2600000 in
theorem clock (u : H1) (v : H2) (w : H3) (n : ℕ) (hn : 29 ≤ n) (ho : n%2=1) :
    cell 782 n 1 0 = decide (n%4=1) := by
  let I (t : ℕ) : Prop :=
    cell 782 t 1 0 = decide (t%4=1) ∧
    (cell 782 t 2 1 = true ∧ cell 782 t 4 1 = true ∧
      cell 782 t 5 2 = true ∧ cell 782 t 6 1 = true ∧
      cell 782 t 3 2 = false ∧ cell 782 t 3 3 = false) ∧
    cell 782 t 8 1 = true ∧ cell 782 t 7 2 = true ∧
    cell 782 t 5 5 = false ∧ cell 782 t 4 3 = true ∧ cell 782 t 6 3 = false ∧
    (t%4=1 → cell 782 t 5 4 = true) ∧
    (t%4=3 → cell 782 t 5 4 = cell 782 t 7 4 ∧ cell 782 t 6 4 = !(cell 782 t 7 4))
  have start : I 29 := by
    obtain ⟨f,r,a,b,c,d,e,g⟩ := seed29
    exact ⟨f,r,a,b,c,d,e,fun _ => g,by omega⟩
  have step (t : ℕ) (ht : 29 ≤ t) (odd : t%2=1) (h : I t) : I (t+2) := by
    obtain ⟨fire,core,a81,a72,a55,a43,a63,p,q⟩ := h
    have a83 := u t ht odd
    have a65 := v t ht odd
    obtain ⟨later,neg⟩ := stable dark origin paired t ht odd core
      (fun h => by simp [a63] at h)
    obtain ⟨_, a41, a52, a61, a32, a33⟩ := core
    have b42 : cell 782 (t+1) 4 2 = false := by
      rw [gate]
      norm_num only
      rw [a52,a32,a43,a41]
      cases cell 782 t 4 2 <;> rfl
    have b33 : cell 782 (t+1) 3 3 = false := by
      rw [gate]
      norm_num only
      rw [cell_swap t 3 2,cell_swap t 4 3,a32,a33,a43]
      rfl
    have b53 : cell 782 (t+1) 5 3 = false := by
      rw [gate]
      norm_num only
      rw [a43,a52,a63]
      cases cell 782 t 5 3 <;> cases cell 782 t 5 4 <;> rfl
    have b62 : cell 782 (t+1) 6 2 = false := by
      rw [gate]
      norm_num only
      rw [a52,a61,a63,a72]
      cases cell 782 t 6 2 <;> rfl
    have b55 : cell 782 (t+1) 5 5 = false := by
      rw [gate]
      norm_num only
      rw [cell_swap t 6 5,cell_swap t 5 4,a65,a55]
      cases cell 782 t 5 4 <;> rfl
    have b71 : cell 782 (t+1) 7 1 = false := by
      have a70 : cell 782 t 7 0 = false := dark t 7 ht (by decide) (by decide)
      rw [gate]
      norm_num only
      rw [a61,a81,a72,a70]
      cases cell 782 t 7 1 <;> rfl
    have b82 : cell 782 (t+1) 8 2 = false := by
      rw [gate]
      norm_num only
      rw [a72,a81,a83]
      cases cell 782 t 8 2 <;> cases cell 782 t 9 2 <;> rfl
    have b80 : cell 782 (t+1) 8 0 = false := dark _ 8 (by omega) (by decide) (by decide)
    obtain ⟨b73,b64,c54⟩ := driver t odd a83 a65 a72 a63 a43 b53 b55
      (if h : t%4=1 then Or.inl (p h) else Or.inr (q (by omega)))
    refine ⟨?_,later,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [neg,fire]
      by_cases h : t%4=1
      · rw [decide_eq_true h,decide_eq_false (by omega : ¬ (t+2)%4=1)]
        rfl
      · rw [decide_eq_false h,decide_eq_true (by omega : (t+2)%4=1)]
        rfl
    · rw [gate (t+1)]
      norm_num only
      rw [paired t 8 1 (by omega),a81,b71,b82,b80]
      cases cell 782 (t+1) 9 1 <;> rfl
    · rw [gate (t+1)]
      norm_num only
      rw [paired t 7 2 (by omega),a72,b82,b62,b71]
      cases cell 782 (t+1) 7 3 <;> rfl
    · rw [paired (t+1) 5 5 (by omega),b55]
    · rw [gate (t+1)]
      norm_num only
      rw [paired t 4 3 (by omega),a43,b53,b33,b42]
      cases cell 782 (t+1) 4 4 <;> rfl
    · rw [gate (t+1)]
      norm_num only
      rw [paired t 6 3 (by omega),a63,b73,b53,b64,b62]
      cases cell 782 t 7 4 <;> rfl
    · intro h
      rw [c54,(q (by omega)).1]
      cases cell 782 t 7 4 <;> rfl
    · intro h
      have hp : t%4=1 := by omega
      rw [paired (t+1) 6 4 (by omega),b64,w t ht hp,c54,p hp]
      exact ⟨rfl,rfl⟩
  have all (t : ℕ) (ht : 29 ≤ t) (odd : t%2=1) : I t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases e : t=29
      · exact e.symm ▸ start
      have next := step (t-2) (by omega) (by omega) (ih (t-2) (by omega) (by omega) (by omega))
      rwa [show t-2+2=t by omega] at next
  exact (all n hn ho).1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284024_R2.H3 := by
  intro u v w k
  rw [clock u v w _ (by omega) (by omega), decide_eq_true_eq]
  omega

end OMA.R_oeis_a284024_R2_H3_R1

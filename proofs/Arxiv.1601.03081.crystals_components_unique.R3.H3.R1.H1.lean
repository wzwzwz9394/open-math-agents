import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1

/-
# Finite Sparse Uniqueness for Crystal Decompositions (`n ≤ 10^18`)

Proves `OMA.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1.H1` using Vieta descent,
strict grid monotonicity (reproducing the private helper lemmas from `R3.H3.R1`), and a
pure-kernel binary-search bracketing verification over the 3,498 sparse grid pairs `(q, j)`
with `5 ≤ q`, `2 ≤ j`, and `v q j ≤ 10^18` (zero `native_decide`, standard axioms only).
-/

namespace Arxiv1601CrystalH1

open Arxiv.«1601.03081»

def rowAux (q : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a, b)
  | j + 1, a, b => rowAux q j b ((q - 2) * b + q - a)

def row (q j : ℕ) : ℕ × ℕ := rowAux q j 1 (2 * q - 1)

def v (q j : ℕ) : ℕ :=
  let z := row q j
  z.1 * z.2

def v4 (J : ℕ) : ℕ := (2 * J ^ 2 + 4 * J + 1) * (2 * J ^ 2 + 8 * J + 7)

def v1 (Q : ℕ) : ℕ := (2 * Q - 1) * ((Q - 2) * (2 * Q - 1) + Q - 1)

lemma rowAux_eq_iter (q j a b : ℕ) :
    rowAux q j a b = (fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (a, b) := by
  induction j generalizing a b with
  | zero => rfl
  | succ j ih =>
    rw [rowAux, Function.iterate_succ_apply]
    exact ih b ((q - 2) * b + q - a)

lemma row_eq_iter (q j : ℕ) :
    row q j = (fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1) :=
  rowAux_eq_iter q j 1 (2 * q - 1)

lemma row_zero (q : ℕ) : row q 0 = (1, 2 * q - 1) := rfl

lemma row_succ (q j : ℕ) :
    row q (j + 1) = ((row q j).2, (q - 2) * (row q j).2 + q - (row q j).1) := by
  rw [row_eq_iter, row_eq_iter, Function.iterate_succ_apply']

lemma v1_eq (Q : ℕ) : v Q 1 = v1 Q := by
  simp [v, v1, row, rowAux]

lemma descend {q a b : ℕ} (hq : 5 ≤ q) (ha : 0 < a) (hab : a ≤ b)
    (hao : Odd a) (hbo : Odd b) (heq : (a + b) ^ 2 = q * ((a + 1) * (b + 1))) :
    ∃ j : ℕ, row q j = (a, b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    have heqZ : ((a : ℤ) + b) ^ 2 = q * (((a : ℤ) + 1) * ((b : ℤ) + 1)) := by
      exact_mod_cast heq
    by_cases ha1 : a = 1
    · subst a
      have hfactor : ((b : ℤ) + 1) * ((b : ℤ) + 1 - 2 * q) = 0 := by
        linear_combination heqZ
      have hzero := (mul_eq_zero.mp hfactor).resolve_left (by omega)
      exact ⟨0, by rw [row_zero]; congr 1; omega⟩
    · let x : ℤ := ((q : ℤ) - 2) * a + q - b
      have hfactor : (x + 1) * ((b : ℤ) + 1) = ((a : ℤ) - 1) ^ 2 := by
        dsimp [x]
        linear_combination -heqZ
      have hx_nonneg : 0 ≤ x := by
        by_contra! hx_neg
        have hleft := mul_nonpos_of_nonpos_of_nonneg (show x + 1 ≤ 0 by omega)
          (show (0 : ℤ) ≤ (b : ℤ) + 1 by omega)
        have hright : (0 : ℤ) < ((a : ℤ) - 1) ^ 2 := pow_pos (by omega) _
        omega
      have hx_lt : x < (a : ℤ) := by
        by_contra! hx_ge
        have hleft := mul_le_mul (show (a : ℤ) + 1 ≤ x + 1 by omega)
          (show (a : ℤ) + 1 ≤ (b : ℤ) + 1 by omega)
          (show (0 : ℤ) ≤ (a : ℤ) + 1 by omega) (show 0 ≤ x + 1 by omega)
        nlinarith only [hleft, hfactor, (show (0 : ℤ) < a by omega)]
      have hx_odd : ∃ k : ℤ, x = 2 * k + 1 := by
        obtain ⟨u, hu⟩ := hao
        obtain ⟨v', hv'⟩ := hbo
        have huZ : (a : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
        have hvZ : (b : ℤ) = 2 * (v' : ℤ) + 1 := by exact_mod_cast hv'
        refine ⟨(q : ℤ) * ((u : ℤ) + 1) - a - v' - 1, ?_⟩
        dsimp [x]
        rw [huZ, hvZ]
        ring
      obtain ⟨k, hk⟩ := hx_odd
      have hpre_eqZ : (x + a) ^ 2 = q * ((x + 1) * ((a : ℤ) + 1)) := by
        dsimp [x]
        linear_combination heqZ
      have hcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx_nonneg
      rw [← hcast] at hpre_eqZ
      have hpre_eq : (x.toNat + a) ^ 2 = q * ((x.toNat + 1) * (a + 1)) := by
        exact_mod_cast hpre_eqZ
      obtain ⟨j, hj⟩ := ih x.toNat (by omega) (by omega) (by omega)
        ⟨k.toNat, by omega⟩ hao hpre_eq
      refine ⟨j + 1, ?_⟩
      rw [row_succ, hj]
      simp only [Prod.mk.injEq, true_and]
      have hx_def : x = ((q - 2 : ℕ) : ℤ) * a + q - b := by
        rw [Nat.cast_sub (show 2 ≤ q by omega)]
        rfl
      have hmul : (((q - 2) * a : ℕ) : ℤ) = ((q - 2 : ℕ) : ℤ) * a := by push_cast; rfl
      omega

lemma grid_spec :
    (∀ {q Q}, 4 ≤ q → q < Q → ∀ j, v q j < v Q j) ∧
    (∀ {q}, 4 ≤ q → StrictMono (v q)) ∧
    (∀ j : ℕ, row 4 j = (2 * j ^ 2 + 4 * j + 1, 2 * j ^ 2 + 8 * j + 7)) ∧
    (∀ d : ℕ, row (d + 4) 1 = (2 * d + 7, 2 * d ^ 2 + 12 * d + 17)) := by
  let gaps (q j : ℕ) := (fun z : ℕ × ℕ => (z.1 + z.2, (q - 4) * (z.1 + z.2) + q + z.2))^[j] (1, 2 * q - 2)
  have gz (q : ℕ) : gaps q 0 = (1, 2 * q - 2) := rfl
  have gs (q j : ℕ) : gaps q (j + 1) = ((gaps q j).1 + (gaps q j).2,
      (q - 4) * ((gaps q j).1 + (gaps q j).2) + q + (gaps q j).2) := Function.iterate_succ_apply' ..
  have coordinates (q j : ℕ) (hq : 4 ≤ q) :
      row q j = ((gaps q j).1, (gaps q j).1 + (gaps q j).2) := by
    induction j with
    | zero => simp [row_zero, gz]; omega
    | succ j ih =>
      have h : q - 2 = q - 4 + 2 := by omega
      rw [row_succ, ih]
      simp only [gs, h, Nat.add_mul, Nat.two_mul, Prod.mk.injEq, true_and]
      omega
  have positive (q j : ℕ) (hq : 4 ≤ q) : 0 < (gaps q j).1 ∧ 0 < (gaps q j).2 := by
    induction j with
    | zero => simp [gz]; omega
    | succ j ih => simp only [gs]; omega
  have compare {q Q : ℕ} (h : q < Q) (hq : 4 ≤ q) (j : ℕ) :
      (gaps q j).1 ≤ (gaps Q j).1 ∧ (gaps q j).2 < (gaps Q j).2 := by
    induction j with
    | zero => simp [gz]; omega
    | succ j ih =>
      rcases ih with ⟨h₁, h₂⟩
      have hs := Nat.add_le_add h₁ h₂.le
      have hm := Nat.mul_le_mul (Nat.sub_le_sub_right h.le 4) hs
      simp only [gs]; omega
  have value_strict_q {q Q : ℕ} (hq : 4 ≤ q) (h : q < Q) (j : ℕ) : v q j < v Q j := by
    rcases compare h hq j with ⟨ha, hb⟩
    have hp := (positive q j hq).1
    dsimp only [v]; rw [coordinates q j hq, coordinates Q j (by omega)]
    exact (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_of_le_of_lt ha hb) hp).trans_le
      (Nat.mul_le_mul_right _ ha)
  have value_strict_j {q : ℕ} (hq : 4 ≤ q) : StrictMono (v q) := by
    apply strictMono_nat_of_lt_succ
    intro j
    rcases positive q j hq with ⟨ha, hb⟩
    dsimp only [v]; rw [coordinates q j hq, coordinates q (j + 1) hq]
    simp only [gs]
    calc
      _ < ((gaps q j).1 + (gaps q j).2) * ((gaps q j).1 + (gaps q j).2) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have quartic_row (j : ℕ) : row 4 j = (2 * j ^ 2 + 4 * j + 1, 2 * j ^ 2 + 8 * j + 7) := by
    induction j with
    | zero => exact row_zero 4
    | succ j ih =>
      rw [row_succ, ih]
      simp only [Prod.mk.injEq]; constructor <;> ring_nf
      omega
  have cubic_row (d : ℕ) : row (d + 4) 1 = (2 * d + 7, 2 * d ^ 2 + 12 * d + 17) := by
    rw [row_succ, row_zero]; simp only [Prod.mk.injEq]
    have h : 2 * (d + 4) - 1 = 2 * d + 7 := by omega
    rw [h]; constructor; · rfl
    have h' : d + 4 - 2 = d + 2 := by omega
    rw [h']; ring_nf; omega
  exact ⟨value_strict_q, value_strict_j, quartic_row, cubic_row⟩

lemma v4_eq (J : ℕ) : v 4 J = v4 J := by
  dsimp [v, v4]
  rw [grid_spec.2.2.1 J]

/- ### Pure-kernel binary-search bracket verification -/

def bracketSearch (f : ℕ → ℕ) (x : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => decide (hi = lo + 1) && decide (f lo < x) && decide (x < f hi)
  | fuel + 1, lo, hi =>
    if hi = lo + 1 then decide (f lo < x) && decide (x < f hi)
    else if hi ≤ lo then false
    else
      let mid := (lo + hi) / 2
      if f mid < x then bracketSearch f x fuel mid hi
      else if x < f mid then bracketSearch f x fuel lo mid
      else false

lemma bracketSearch_exists {f : ℕ → ℕ} {x fuel lo hi lo0 : ℕ}
    (hlo : lo0 ≤ lo) (h : bracketSearch f x fuel lo hi = true) :
    ∃ m, lo0 ≤ m ∧ f m < x ∧ x < f (m + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [bracketSearch, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, h1⟩, h2⟩
    exact ⟨lo, hlo, h1, h2⟩
  | succ fuel ih =>
    unfold bracketSearch at h
    by_cases h1 : hi = lo + 1
    · rw [if_pos h1] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      subst h1
      exact ⟨lo, hlo, h.1, h.2⟩
    · rw [if_neg h1] at h
      by_cases h2 : hi ≤ lo
      · rw [if_pos h2] at h; simp at h
      · rw [if_neg h2] at h
        dsimp only at h
        by_cases h3 : f ((lo + hi) / 2) < x
        · rw [if_pos h3] at h
          exact ih (by omega) h
        · rw [if_neg h3] at h
          by_cases h4 : x < f ((lo + hi) / 2)
          · rw [if_pos h4] at h
            exact ih hlo h
          · rw [if_neg h4] at h; simp at h

lemma bracketSearch_ne {f : ℕ → ℕ} {lo0 : ℕ}
    (hf : ∀ a b, lo0 ≤ a → a < b → f a < f b)
    {x fuel lo hi : ℕ} (hlo : lo0 ≤ lo) (h : bracketSearch f x fuel lo hi = true) :
    ∀ k, lo0 ≤ k → f k ≠ x := by
  obtain ⟨m, hm, h1, h2⟩ := bracketSearch_exists hlo h
  intro k hk hEq
  rcases le_or_gt k m with hle | hgt
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have := hf k m hk hlt; omega
  · have hge : m + 1 ≤ k := hgt
    rcases eq_or_lt_of_le hge with rfl | hlt
    · omega
    · have := hf (m + 1) k (by omega) hlt; omega

def checkRange (P : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => P (start + n) && checkRange P start n

lemma checkRange_sound {P : ℕ → Bool} {start n : ℕ}
    (h : checkRange P start n = true) :
    ∀ k, start ≤ k → k < start + n → P k = true := by
  induction n with
  | zero => intro k hk1 hk2; omega
  | succ n ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro k hk1 hk2
    by_cases heq : k = start + n
    · subst heq; exact h.1
    · exact ih h.2 k hk1 (by omega)

def checkRangeTree (P : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, start, n => checkRange P start n
  | depth + 1, start, n =>
    if n ≤ 1 then checkRange P start n
    else
      let half := n / 2
      checkRangeTree P depth start half && checkRangeTree P depth (start + half) (n - half)

lemma checkRangeTree_sound {P : ℕ → Bool} {depth start n : ℕ}
    (h : checkRangeTree P depth start n = true) :
    ∀ k, start ≤ k → k < start + n → P k = true := by
  induction depth generalizing start n with
  | zero => exact checkRange_sound h
  | succ depth ih =>
    unfold checkRangeTree at h
    by_cases h1 : n ≤ 1
    · rw [if_pos h1] at h
      exact checkRange_sound h
    · rw [if_neg h1] at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      intro k hk1 hk2
      by_cases hlt : k < start + n / 2
      · exact ih h.1 k hk1 hlt
      · exact ih h.2 k (by omega) (by omega)

def checkPair2 (q : ℕ) : Bool :=
  let x := v q 2
  bracketSearch v4 x 16 0 40000 && bracketSearch v1 x 20 4 630000

def checkPairHigh (j q : ℕ) : Bool :=
  let x := v q j
  bracketSearch v4 x 16 0 40000 &&
  bracketSearch v1 x 20 4 630000 &&
  checkRange (fun J => bracketSearch (fun Q => v Q J) x 12 4 3019) 2 (j - 2)

lemma check2_c0 : checkRangeTree checkPair2 8 5 200 = true := by decide
lemma check2_c1 : checkRangeTree checkPair2 8 205 200 = true := by decide
lemma check2_c2 : checkRangeTree checkPair2 8 405 200 = true := by decide
lemma check2_c3 : checkRangeTree checkPair2 8 605 200 = true := by decide
lemma check2_c4 : checkRangeTree checkPair2 8 805 200 = true := by decide
lemma check2_c5 : checkRangeTree checkPair2 8 1005 200 = true := by decide
lemma check2_c6 : checkRangeTree checkPair2 8 1205 200 = true := by decide
lemma check2_c7 : checkRangeTree checkPair2 8 1405 200 = true := by decide
lemma check2_c8 : checkRangeTree checkPair2 8 1605 200 = true := by decide
lemma check2_c9 : checkRangeTree checkPair2 8 1805 200 = true := by decide
lemma check2_c10 : checkRangeTree checkPair2 8 2005 200 = true := by decide
lemma check2_c11 : checkRangeTree checkPair2 8 2205 200 = true := by decide
lemma check2_c12 : checkRangeTree checkPair2 8 2405 200 = true := by decide
lemma check2_c13 : checkRangeTree checkPair2 8 2605 200 = true := by decide
lemma check2_c14 : checkRangeTree checkPair2 8 2805 200 = true := by decide
lemma check2_c15 : checkRangeTree checkPair2 5 3005 14 = true := by decide

lemma check2_all : ∀ q, 5 ≤ q → q ≤ 3018 → checkPair2 q = true := by
  intro q hq1 hq2
  by_cases h0 : q < 205
  · exact checkRangeTree_sound check2_c0 q hq1 h0
  · by_cases h1 : q < 405
    · exact checkRangeTree_sound check2_c1 q (by omega) h1
    · by_cases h2 : q < 605
      · exact checkRangeTree_sound check2_c2 q (by omega) h2
      · by_cases h3 : q < 805
        · exact checkRangeTree_sound check2_c3 q (by omega) h3
        · by_cases h4 : q < 1005
          · exact checkRangeTree_sound check2_c4 q (by omega) h4
          · by_cases h5 : q < 1205
            · exact checkRangeTree_sound check2_c5 q (by omega) h5
            · by_cases h6 : q < 1405
              · exact checkRangeTree_sound check2_c6 q (by omega) h6
              · by_cases h7 : q < 1605
                · exact checkRangeTree_sound check2_c7 q (by omega) h7
                · by_cases h8 : q < 1805
                  · exact checkRangeTree_sound check2_c8 q (by omega) h8
                  · by_cases h9 : q < 2005
                    · exact checkRangeTree_sound check2_c9 q (by omega) h9
                    · by_cases h10 : q < 2205
                      · exact checkRangeTree_sound check2_c10 q (by omega) h10
                      · by_cases h11 : q < 2405
                        · exact checkRangeTree_sound check2_c11 q (by omega) h11
                        · by_cases h12 : q < 2605
                          · exact checkRangeTree_sound check2_c12 q (by omega) h12
                          · by_cases h13 : q < 2805
                            · exact checkRangeTree_sound check2_c13 q (by omega) h13
                            · by_cases h14 : q < 3005
                              · exact checkRangeTree_sound check2_c14 q (by omega) h14
                              · exact checkRangeTree_sound check2_c15 q (by omega) (by omega)

lemma check_j3 : checkRangeTree (checkPairHigh 3) 9 5 303 = true := by decide
lemma check_j4 : checkRange (checkPairHigh 4) 5 83 = true := by decide
lemma check_j5 : checkRange (checkPairHigh 5) 5 35 = true := by decide
lemma check_j6 : checkRange (checkPairHigh 6) 5 19 = true := by decide
lemma check_j7 : checkRange (checkPairHigh 7) 5 12 = true := by decide
lemma check_j8 : checkRange (checkPairHigh 8) 5 8 = true := by decide
lemma check_j9 : checkRange (checkPairHigh 9) 5 6 = true := by decide
lemma check_j10 : checkRange (checkPairHigh 10) 5 4 = true := by decide
lemma check_j11 : checkRange (checkPairHigh 11) 5 3 = true := by decide
lemma check_j12 : checkRange (checkPairHigh 12) 5 2 = true := by decide
lemma check_j13 : checkRange (checkPairHigh 13) 5 2 = true := by decide
lemma check_j14 : checkRange (checkPairHigh 14) 5 2 = true := by decide
lemma check_j15 : checkRange (checkPairHigh 15) 5 1 = true := by decide
lemma check_j16 : checkRange (checkPairHigh 16) 5 1 = true := by decide
lemma check_j17 : checkRange (checkPairHigh 17) 5 1 = true := by decide
lemma check_j18 : checkRange (checkPairHigh 18) 5 1 = true := by decide
lemma check_j19 : checkRange (checkPairHigh 19) 5 1 = true := by decide

lemma qMax_bound : ∀ q j, 5 ≤ q → 2 ≤ j → v q j ≤ 10 ^ 18 →
    (j = 2 ∧ q ≤ 3018) ∨
    (j = 3 ∧ q ≤ 307) ∨ (j = 4 ∧ q ≤ 87) ∨ (j = 5 ∧ q ≤ 39) ∨
    (j = 6 ∧ q ≤ 23) ∨ (j = 7 ∧ q ≤ 16) ∨ (j = 8 ∧ q ≤ 12) ∨
    (j = 9 ∧ q ≤ 10) ∨ (j = 10 ∧ q ≤ 8) ∨ (j = 11 ∧ q ≤ 7) ∨
    (j = 12 ∧ q ≤ 6) ∨ (j = 13 ∧ q ≤ 6) ∨ (j = 14 ∧ q ≤ 6) ∨
    (j = 15 ∧ q ≤ 5) ∨ (j = 16 ∧ q ≤ 5) ∨ (j = 17 ∧ q ≤ 5) ∨
    (j = 18 ∧ q ≤ 5) ∨ (j = 19 ∧ q ≤ 5) := by
  intro q j hq hj hle
  obtain ⟨sq, sj, _, _⟩ := grid_spec
  have h5_20 : 10 ^ 18 < v 5 20 := by decide
  have hj19 : j ≤ 19 := by
    by_contra! hgt
    have h1 : v 5 20 ≤ v 5 j := (sj (by decide : 4 ≤ 5)).monotone hgt
    have h2 : v 5 j ≤ v q j := by
      rcases eq_or_lt_of_le hq with rfl | hlt
      · exact le_rfl
      · exact (sq (by decide : 4 ≤ 5) hlt j).le
    omega
  have cut (qcut : ℕ) (hqcut : 4 ≤ qcut) (hcut : 10 ^ 18 < v qcut j) : q < qcut := by
    by_contra! hge
    have hle' : v qcut j ≤ v q j := by
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact le_rfl
      · exact (sq hqcut hlt j).le
    omega
  interval_cases j
  · exact Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 3019 (by decide) (by decide))⟩
  · exact Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 308 (by decide) (by decide))⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 88 (by decide) (by decide))⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 40 (by decide) (by decide))⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 24 (by decide) (by decide))⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 17 (by decide) (by decide))⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 13 (by decide) (by decide))⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 11 (by decide) (by decide))⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 9 (by decide) (by decide))⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 8 (by decide) (by decide))⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 7 (by decide) (by decide))⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 7 (by decide) (by decide))⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 7 (by decide) (by decide))⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 6 (by decide) (by decide))⟩)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 6 (by decide) (by decide))⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 6 (by decide) (by decide))⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (cut 6 (by decide) (by decide))⟩))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Nat.lt_succ_iff.mp (cut 6 (by decide) (by decide))⟩))))))))))))))))

lemma check_all_pairs {q j : ℕ} (hq : 5 ≤ q) (hj : 2 ≤ j) (hle : v q j ≤ 10 ^ 18) :
    bracketSearch v4 (v q j) 16 0 40000 = true ∧
    bracketSearch v1 (v q j) 20 4 630000 = true ∧
    ∀ J, 2 ≤ J → J < j → bracketSearch (fun Q => v Q J) (v q j) 12 4 3019 = true := by
  have hcheckHigh (h : checkPairHigh j q = true) :
      bracketSearch v4 (v q j) 16 0 40000 = true ∧
      bracketSearch v1 (v q j) 20 4 630000 = true ∧
      ∀ J, 2 ≤ J → J < j → bracketSearch (fun Q => v Q J) (v q j) 12 4 3019 = true := by
    simp only [checkPairHigh, Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2, fun J hJ1 hJ2 => checkRange_sound h.2 J hJ1 (by omega)⟩
  rcases qMax_bound q j hq hj hle with
    ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ |
    ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ |
    ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩
  · have h := check2_all q hq hq'
    simp only [checkPair2, Bool.and_eq_true] at h
    exact ⟨h.1, h.2, fun J hJ1 hJ2 => by omega⟩
  · exact hcheckHigh (checkRangeTree_sound check_j3 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j4 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j5 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j6 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j7 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j8 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j9 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j10 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j11 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j12 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j13 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j14 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j15 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j16 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j17 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j18 q hq (by omega))
  · exact hcheckHigh (checkRange_sound check_j19 q hq (by omega))

lemma no_quartic_le {q j J : ℕ} (hq : 5 ≤ q) (hj : 2 ≤ j) (hle : v q j ≤ 10 ^ 18) :
    v q j ≠ v 4 J := by
  have h1 := (check_all_pairs hq hj hle).1
  have hmono : ∀ a b, 0 ≤ a → a < b → v4 a < v4 b := by
    intro a b _ hab
    rw [← v4_eq, ← v4_eq]
    exact grid_spec.2.1 (by decide : 4 ≤ 4) hab
  rw [v4_eq]
  exact (bracketSearch_ne hmono (Nat.zero_le 0) h1 J (Nat.zero_le J)).symm

lemma no_hyper_le {q Q j J : ℕ} (hq : 5 ≤ q) (hQ : 4 ≤ Q) (hJ1 : 1 ≤ J) (hJj : J < j)
    (hle : v q j ≤ 10 ^ 18) :
    v q j ≠ v Q J := by
  have hj : 2 ≤ j := by omega
  obtain ⟨_, h1, hhigh⟩ := check_all_pairs hq hj hle
  by_cases hJeq : J = 1
  · subst hJeq
    have hmono : ∀ a b, 4 ≤ a → a < b → v1 a < v1 b := by
      intro a b ha hab
      rw [← v1_eq, ← v1_eq]
      exact grid_spec.1 ha hab 1
    rw [v1_eq]
    exact (bracketSearch_ne hmono le_rfl h1 Q hQ).symm
  · have hJ2 : 2 ≤ J := by omega
    have hmono : ∀ a b, 4 ≤ a → a < b → v a J < v b J := fun a b ha hab => grid_spec.1 ha hab J
    exact (bracketSearch_ne hmono le_rfl (hhigh J hJ2 hJj) Q hQ).symm

end Arxiv1601CrystalH1

open Arxiv1601CrystalH1 Arxiv.«1601.03081»

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1.H1 := by
  intro n a b c e q hle hab ord hce ord' hq hs he
  obtain ⟨sq, sj, four, one⟩ := grid_spec
  have locate {N A B Q : ℕ} (cr : IsCrystalWithComponents N A B) (ord : A ≤ B)
      (hQ : 5 ≤ Q) (hS : 2 * Q < A) (eq : (A + B) ^ 2 = Q * ((A + 1) * (B + 1))) :
      ∃ j, 2 ≤ j ∧ row Q j = (A, B) := by
    obtain ⟨odd, ha, _, rfl, _⟩ := cr
    obtain ⟨oa, ob⟩ := Nat.odd_mul.mp odd
    obtain ⟨j, h⟩ := descend hQ (by omega) ord oa ob eq
    refine ⟨j, ?_, h⟩
    by_contra! hj
    have hh := congrArg Prod.fst h
    interval_cases j <;> simp only [row_succ, row_zero] at hh <;> omega
  obtain ⟨j, hj, hrow⟩ := locate hab ord hq hs he
  have hv : v q j = n := by simpa [v, hrow] using hab.2.2.2.1.symm
  have hvle : v q j ≤ 10 ^ 18 := by omega
  have hyper_pair {Q J : ℕ} (hQ : 5 ≤ Q) (hJ : 1 ≤ J) (hrow' : row Q J = (c, e)) : a = c := by
    have hv' : v Q J = n := by simpa [v, hrow'] using hce.2.2.2.1.symm
    have rev {s t u w : ℕ} (hh : 4 ≤ s) (ht : s < t) (eq : v s u = v t w) : w < u := by
      by_contra! le
      exact ((sq hh ht u).trans_le ((sj (by omega : 4 ≤ t)).monotone le)).ne eq
    rcases lt_trichotomy q Q with h | rfl | h
    · exact (no_hyper_le hq (by omega) hJ (rev (by omega) h (hv.trans hv'.symm)) hvle
        (hv.trans hv'.symm)).elim
    · have eq := (sj (by omega : 4 ≤ q)).injective (hv.trans hv'.symm)
      subst J
      exact congrArg Prod.fst (hrow.symm.trans hrow')
    · exact (no_hyper_le hQ (by omega) (by omega) (rev (by omega) h (hv'.trans hv.symm))
        (by omega) (hv'.trans hv.symm)).elim
  have par_pair {J : ℕ} (hr : row 4 J = (c, e)) : a = c := by
    have hp : v 4 J = n := by simpa [v, hr] using hce.2.2.2.1.symm
    exact (no_quartic_le hq hj hvle (hv.trans hp.symm)).elim
  rcases OMA.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1.classify n c e hce ord' with
    ⟨rfl, rfl⟩ | ⟨d, rfl, rfl⟩ | ⟨J, rfl, rfl⟩ | ⟨Q, hQ, hS, hE⟩
  · have h35 : n = 35 := by simpa using hce.2.2.2.1
    have h2759 : 35 < v 5 2 := by decide
    have h1 : v 5 2 ≤ v 5 j := (sj (by decide : 4 ≤ 5)).monotone hj
    have h2 : v 5 j ≤ v q j := by
      rcases eq_or_lt_of_le hq with rfl | hlt
      · exact le_rfl
      · exact (sq (by decide : 4 ≤ 5) hlt j).le
    omega
  · cases d with
    | zero => exact par_pair (J := 1) (four 1)
    | succ d => exact hyper_pair (Q := d + 1 + 4) (J := 1) (by omega) (by decide) (one (d + 1))
  · exact par_pair (four J)
  · obtain ⟨J, hJ, hr⟩ := locate hce ord' hQ hS hE
    exact hyper_pair hQ (by omega) hr

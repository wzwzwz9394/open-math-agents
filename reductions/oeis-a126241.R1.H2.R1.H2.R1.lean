import OMAReductions.R_oeis_a126241_R1_H2_R1

-- Reduction oeis-a126241.R1.H2.R1.H2.R1 of step oeis-a126241.R1.H2.R1.H2
-- Credit: @sbkoth
-- Raises the verified coefficient-stopping-time depth threshold from 26 to 1538
-- (covering every start ≤ 99729, including the convergent d = 485, u = 306 of log_3(2))
-- using a kernel-checked pruned 2-adic parity-tree sieve, and splits the remaining
-- tail depth > 1538 into moderate-gap (non-convergent, start = O(depth^2)) vs
-- convergent depths (2 * depth * (2^depth - 3^odds) < 3^odds).

namespace OMA.R_oeis_a126241_R1_H2_R1_H2_R1

open OMA.S_oeis_a126241
open OMA.R_oeis_a126241_R1_H2_R1

/-- Moderate-gap regime for depth > 1538: here 3^odds ≤ 2*depth*(2^depth - 3^odds),
so start ≤ 2 * odds * depth / 3 (polynomial in depth). -/
def H1 : Prop := ∀ start depth : ℕ, 2 ≤ start → 1538 < depth → IsCoefTime start depth →
    let odds := oddSteps start depth
    odds < start → 3 * 2 ^ depth < 4 * 3 ^ odds →
    3 ^ odds ≤ 2 * depth * (2 ^ depth - 3 ^ odds) →
    start ≤ odds * 3 ^ odds / (3 * (2 ^ depth - 3 ^ odds)) → T^[depth] start < start

/-- Convergent regime for depth > 1538: here 2*depth*(2^depth - 3^odds) < 3^odds,
so odds / depth is a close rational approximation to log_3(2) (a continued-fraction
convergent by Legendre's theorem). -/
def H2 : Prop := ∀ start depth : ℕ, 2 ≤ start → 1538 < depth → IsCoefTime start depth →
    let odds := oddSteps start depth
    odds < start → 2 * depth * (2 ^ depth - 3 ^ odds) < 3 ^ odds →
    start ≤ odds * 3 ^ odds / (3 * (2 ^ depth - 3 ^ odds)) → T^[depth] start < start

section

private def checkLeaf (r x p2 p3 fuel : ℕ) : Bool :=
  if Nat.blt p3 p2 then
    Nat.blt x r
  else
    match fuel with
    | 0 => false
    | f + 1 =>
      if x % 2 == 0 then
        checkLeaf r (x / 2) (2 * p2) p3 f
      else
        checkLeaf r ((3 * x + 1) / 2) (2 * p2) (3 * p3) f

private lemma T_even {x : ℕ} (h : x % 2 = 0) : T x = x / 2 := by
  simp [T, h]

private lemma T_odd {x : ℕ} (h : x % 2 ≠ 0) : T x = (3 * x + 1) / 2 := by
  simp [T, h]

private lemma checkLeaf_sound {r d : ℕ} (hct : IsCoefTime r d) :
    ∀ fuel j x p2 p3,
      x = T^[j] r →
      p2 = 2 ^ j →
      p3 = 3 ^ oddSteps r j →
      (∀ e < j, 2 ^ e ≤ 3 ^ oddSteps r e) →
      checkLeaf r x p2 p3 fuel = true →
      T^[d] r < r := by
  intro fuel
  induction fuel with
  | zero =>
    intro j x p2 p3 hx hp2 hp3 hprev hchk
    simp only [checkLeaf] at hchk
    split at hchk
    · rename_i hlt
      have hlt' : p3 < p2 := Nat.blt_eq.mp hlt
      have hd_le : d ≤ j := by
        by_contra! hj_lt
        have := hct.2 j hj_lt
        omega
      have hd_ge : j ≤ d := by
        by_contra! hd_lt
        have := hprev d hd_lt
        have := hct.1
        omega
      have hdj : d = j := le_antisymm hd_le hd_ge
      rw [hdj, ← hx]
      exact Nat.blt_eq.mp hchk
    · simp at hchk
  | succ f ih =>
    intro j x p2 p3 hx hp2 hp3 hprev hchk
    simp only [checkLeaf] at hchk
    split at hchk
    · rename_i hlt
      have hlt' : p3 < p2 := Nat.blt_eq.mp hlt
      have hd_le : d ≤ j := by
        by_contra! hj_lt
        have := hct.2 j hj_lt
        omega
      have hd_ge : j ≤ d := by
        by_contra! hd_lt
        have := hprev d hd_lt
        have := hct.1
        omega
      have hdj : d = j := le_antisymm hd_le hd_ge
      rw [hdj, ← hx]
      exact Nat.blt_eq.mp hchk
    · rename_i hge
      have hge' : 2 ^ j ≤ 3 ^ oddSteps r j := by
        have := mt Nat.blt_eq.mpr hge; omega
      have hprev' : ∀ e < j + 1, 2 ^ e ≤ 3 ^ oddSteps r e := by
        intro e he
        by_cases hej : e < j
        · exact hprev e hej
        · have : e = j := by omega
          subst this; exact hge'
      split at hchk
      · rename_i heven
        have heven' : x % 2 = 0 := by simpa using heven
        have hpar : T^[j] r % 2 ≠ 1 := by omega
        have hx' : x / 2 = T^[j + 1] r := by
          rw [Function.iterate_succ_apply', ← hx, T_even heven']
        have hp2' : 2 * p2 = 2 ^ (j + 1) := by rw [hp2, pow_succ]; ring
        have hp3' : p3 = 3 ^ oddSteps r (j + 1) := by
          rw [count_succ, if_neg hpar, Nat.add_zero, hp3]
        exact ih (j + 1) (x / 2) (2 * p2) p3 hx' hp2' hp3' hprev' hchk
      · rename_i hodd
        have hodd' : x % 2 ≠ 0 := by simpa using hodd
        have hpar : T^[j] r % 2 = 1 := by omega
        have hx' : (3 * x + 1) / 2 = T^[j + 1] r := by
          rw [Function.iterate_succ_apply', ← hx, T_odd hodd']
        have hp2' : 2 * p2 = 2 ^ (j + 1) := by rw [hp2, pow_succ]; ring
        have hp3' : 3 * p3 = 3 ^ oddSteps r (j + 1) := by
          rw [count_succ, if_pos hpar, pow_succ, hp3]; ring
        exact ih (j + 1) ((3 * x + 1) / 2) (2 * p2) (3 * p3) hx' hp2' hp3' hprev' hchk

private def checkTree (limit fuel r x p2 p3 : ℕ) : Bool :=
  if Nat.blt p3 p2 then true
  else if Nat.ble limit r then true
  else if Nat.ble limit p2 then
    if Nat.blt r 2 then true else checkLeaf r x p2 p3 125
  else
    match fuel with
    | 0 => false
    | f + 1 =>
      let b0 := if x % 2 == 0 then checkTree limit f r (x / 2) (2 * p2) p3
                else checkTree limit f r ((3 * x + 1) / 2) (2 * p2) (3 * p3)
      let r1 := r + p2
      let x1 := x + p3
      let b1 := if x1 % 2 == 0 then checkTree limit f r1 (x1 / 2) (2 * p2) p3
                else checkTree limit f r1 ((3 * x1 + 1) / 2) (2 * p2) (3 * p3)
      b0 && b1

private lemma checkTree_sound {limit : ℕ} (hlim25 : limit ≤ 2 ^ 25) :
    ∀ fuel j r x p2 p3,
      p2 = 2 ^ j →
      j ≤ 26 →
      checkTree limit fuel r x p2 p3 = true →
      ∀ n q d,
        n = r + p2 * q →
        2 ≤ n →
        n < limit →
        26 < d →
        IsCoefTime n d →
        T^[j] n = x + p3 * q →
        p3 = 3 ^ oddSteps n j →
        (∀ e < j, 2 ^ e ≤ 3 ^ oddSteps n e) →
        T^[d] n < n := by
  intro fuel
  induction fuel with
  | zero =>
    intro j r x p2 p3 hp2 hj hchk n q d hn hn2 hnlt hd hct hxn hp3 hprev
    simp only [checkTree] at hchk
    split at hchk
    · rename_i hlt
      have hlt' : p3 < p2 := Nat.blt_eq.mp hlt
      have := hct.2 j (by omega)
      omega
    · split at hchk
      · rename_i hlim
        have : limit ≤ r := Nat.ble_eq.mp hlim
        omega
      · split at hchk
        · rename_i hp2lim
          have hp2lim' : limit ≤ p2 := Nat.ble_eq.mp hp2lim
          have hq0 : q = 0 := by
            by_contra hq
            have : 1 ≤ q := Nat.pos_of_ne_zero hq
            have : p2 ≤ p2 * q := Nat.le_mul_of_pos_right p2 (by omega)
            omega
          subst hq0
          simp only [mul_zero, add_zero] at hn hxn
          subst hn
          split at hchk
          · rename_i hr2; have := Nat.blt_eq.mp hr2; omega
          · exact checkLeaf_sound hct 125 j x p2 p3 hxn.symm hp2 hp3 hprev hchk
        · simp at hchk
  | succ f ih =>
    intro j r x p2 p3 hp2 hj hchk n q d hn hn2 hnlt hd hct hxn hp3 hprev
    simp only [checkTree] at hchk
    split at hchk
    · rename_i hlt
      have hlt' : p3 < p2 := Nat.blt_eq.mp hlt
      have := hct.2 j (by omega)
      omega
    · split at hchk
      · rename_i hlim
        have : limit ≤ r := Nat.ble_eq.mp hlim
        omega
      · split at hchk
        · rename_i hp2lim
          have hp2lim' : limit ≤ p2 := Nat.ble_eq.mp hp2lim
          have hq0 : q = 0 := by
            by_contra hq
            have : 1 ≤ q := Nat.pos_of_ne_zero hq
            have : p2 ≤ p2 * q := Nat.le_mul_of_pos_right p2 (by omega)
            omega
          subst hq0
          simp only [mul_zero, add_zero] at hn hxn
          subst hn
          split at hchk
          · rename_i hr2; have := Nat.blt_eq.mp hr2; omega
          · exact checkLeaf_sound hct 125 j x p2 p3 hxn.symm hp2 hp3 hprev hchk
        · rename_i hnotlt hnotlim hnotp2
          have hchk2 := Bool.and_eq_true _ _ |>.mp hchk
          have hp2_lt : p2 < limit := by
            have := mt Nat.ble_eq.mpr hnotp2; omega
          have hp2' : 2 * p2 = 2 ^ (j + 1) := by rw [hp2, pow_succ]; ring
          have hj' : j + 1 ≤ 26 := by
            have : 2 ^ j < 2 ^ 25 := by omega
            have : j < 25 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
            omega
          have hge' : 2 ^ j ≤ 3 ^ oddSteps n j := by
            have := mt Nat.blt_eq.mpr hnotlt; omega
          have hprev' : ∀ e < j + 1, 2 ^ e ≤ 3 ^ oddSteps n e := by
            intro e he
            by_cases hej : e < j
            · exact hprev e hej
            · have : e = j := by omega
              subst this; exact hge'
          have hqsplit : q % 2 = 0 ∨ q % 2 = 1 := by omega
          rcases hqsplit with hq0 | hq1
          · set q' := q / 2
            have hqq : q = 2 * q' := by omega
            have hn' : n = r + (2 * p2) * q' := by rw [hn, hqq]; ring
            have hxn' : T^[j] n = x + 2 * (p3 * q') := by rw [hxn, hqq]; ring
            have hb0 := hchk2.1
            by_cases heven : x % 2 = 0
            · have hbeq : (x % 2 == 0) = true := by simp [heven]
              rw [if_pos hbeq] at hb0
              have htn : T^[j + 1] n = x / 2 + p3 * q' := by
                rw [Function.iterate_succ_apply', T_even (by omega), hxn']; omega
              have hpar : T^[j] n % 2 ≠ 1 := by omega
              have hp3' : p3 = 3 ^ oddSteps n (j + 1) := by
                rw [count_succ, if_neg hpar, Nat.add_zero, hp3]
              exact ih (j + 1) r (x / 2) (2 * p2) p3 hp2' hj' hb0 n q' d hn' hn2 hnlt hd hct htn hp3' hprev'
            · have hbeq : (x % 2 == 0) ≠ true := by simp [heven]
              rw [if_neg hbeq] at hb0
              have htn : T^[j + 1] n = (3 * x + 1) / 2 + (3 * p3) * q' := by
                have h3 : 3 * T^[j] n + 1 = (3 * x + 1) + 2 * ((3 * p3) * q') := by
                  rw [hxn']; ring
                rw [Function.iterate_succ_apply', T_odd (by omega), h3]
                have : x % 2 = 1 := by omega
                omega
              have hpar : T^[j] n % 2 = 1 := by omega
              have hp3' : 3 * p3 = 3 ^ oddSteps n (j + 1) := by
                rw [count_succ, if_pos hpar, pow_succ, hp3]; ring
              exact ih (j + 1) r ((3 * x + 1) / 2) (2 * p2) (3 * p3) hp2' hj' hb0 n q' d hn' hn2 hnlt hd hct htn hp3' hprev'
          · set q' := q / 2
            have hqq : q = 2 * q' + 1 := by omega
            have hn' : n = (r + p2) + (2 * p2) * q' := by rw [hn, hqq]; ring
            have hxn' : T^[j] n = (x + p3) + 2 * (p3 * q') := by rw [hxn, hqq]; ring
            have hb1 := hchk2.2
            by_cases heven : (x + p3) % 2 = 0
            · have hbeq : ((x + p3) % 2 == 0) = true := by simp [heven]
              rw [if_pos hbeq] at hb1
              have htn : T^[j + 1] n = (x + p3) / 2 + p3 * q' := by
                rw [Function.iterate_succ_apply', T_even (by omega), hxn']; omega
              have hpar : T^[j] n % 2 ≠ 1 := by omega
              have hp3' : p3 = 3 ^ oddSteps n (j + 1) := by
                rw [count_succ, if_neg hpar, Nat.add_zero, hp3]
              exact ih (j + 1) (r + p2) ((x + p3) / 2) (2 * p2) p3 hp2' hj' hb1 n q' d hn' hn2 hnlt hd hct htn hp3' hprev'
            · have hbeq : ((x + p3) % 2 == 0) ≠ true := by simp [heven]
              rw [if_neg hbeq] at hb1
              have htn : T^[j + 1] n = (3 * (x + p3) + 1) / 2 + (3 * p3) * q' := by
                have h3 : 3 * T^[j] n + 1 = (3 * (x + p3) + 1) + 2 * ((3 * p3) * q') := by
                  rw [hxn']; ring
                rw [Function.iterate_succ_apply', T_odd (by omega), h3]
                have : (x + p3) % 2 = 1 := by omega
                omega
              have hpar : T^[j] n % 2 = 1 := by omega
              have hp3' : 3 * p3 = 3 ^ oddSteps n (j + 1) := by
                rw [count_succ, if_pos hpar, pow_succ, hp3]; ring
              exact ih (j + 1) (r + p2) ((3 * (x + p3) + 1) / 2) (2 * p2) (3 * p3) hp2' hj' hb1 n q' d hn' hn2 hnlt hd hct htn hp3' hprev'

private lemma branch_27 : checkTree 99730 9 27 242 256 2187 = true := by decide
private lemma branch_31 : checkTree 99730 9 31 91 256 729 = true := by decide
private lemma branch_47 : checkTree 99730 9 47 137 256 729 = true := by decide
private lemma branch_63 : checkTree 99730 9 63 182 256 729 = true := by decide
private lemma branch_71 : checkTree 99730 9 71 206 256 729 = true := by decide
private lemma branch_91 : checkTree 99730 9 91 263 256 729 = true := by decide
private lemma branch_103 : checkTree 99730 9 103 890 256 2187 = true := by decide
private lemma branch_111 : checkTree 99730 9 111 319 256 729 = true := by decide
private lemma branch_127 : checkTree 99730 9 127 1093 256 2187 = true := by decide
private lemma branch_155 : checkTree 99730 9 155 445 256 729 = true := by decide
private lemma branch_159 : checkTree 99730 9 159 1367 256 2187 = true := by decide
private lemma branch_167 : checkTree 99730 9 167 479 256 729 = true := by decide
private lemma branch_191 : checkTree 99730 9 191 1640 256 2187 = true := by decide
private lemma branch_207 : checkTree 99730 9 207 593 256 729 = true := by decide
private lemma branch_223 : checkTree 99730 9 223 638 256 729 = true := by decide
private lemma branch_231 : checkTree 99730 9 231 661 256 729 = true := by decide
private lemma branch_239 : checkTree 99730 9 239 2051 256 2187 = true := by decide
private lemma branch_251 : checkTree 99730 9 251 719 256 729 = true := by decide
private lemma branch_255 : checkTree 99730 9 255 6560 256 6561 = true := by decide

private def survivors8 : List (ℕ × ℕ × ℕ) :=
  [(27, 242, 2187), (31, 91, 729), (47, 137, 729), (63, 182, 729), (71, 206, 729), (91, 263, 729), (103, 890, 2187), (111, 319, 729), (127, 1093, 2187), (155, 445, 729), (159, 1367, 2187), (167, 479, 729), (191, 1640, 2187), (207, 593, 729), (223, 638, 729), (231, 661, 729), (239, 2051, 2187), (251, 719, 729), (255, 6560, 6561)]

private def checkLeaf8 (r x p3 : ℕ) : Bool :=
  decide ((r, x, p3) ∈ survivors8)

private lemma checkLeaf8_sound {r x p3 : ℕ} (h : checkLeaf8 r x p3 = true) :
    checkTree 99730 9 r x 256 p3 = true := by
  have hm : (r, x, p3) ∈ survivors8 := of_decide_eq_true h
  simp only [survivors8, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · exact branch_27
  · exact branch_31
  · exact branch_47
  · exact branch_63
  · exact branch_71
  · exact branch_91
  · exact branch_103
  · exact branch_111
  · exact branch_127
  · exact branch_155
  · exact branch_159
  · exact branch_167
  · exact branch_191
  · exact branch_207
  · exact branch_223
  · exact branch_231
  · exact branch_239
  · exact branch_251
  · exact branch_255

private def checkPrefix (fuel r x p2 p3 : ℕ) : Bool :=
  if Nat.blt p3 p2 then true
  else
    match fuel with
    | 0 => checkLeaf8 r x p3
    | f + 1 =>
      let b0 := if x % 2 == 0 then checkPrefix f r (x / 2) (2 * p2) p3
                else checkPrefix f r ((3 * x + 1) / 2) (2 * p2) (3 * p3)
      let r1 := r + p2
      let x1 := x + p3
      let b1 := if x1 % 2 == 0 then checkPrefix f r1 (x1 / 2) (2 * p2) p3
                else checkPrefix f r1 ((3 * x1 + 1) / 2) (2 * p2) (3 * p3)
      b0 && b1

private lemma checkPrefix_sound :
    ∀ fuel r x p2 p3,
      p2 = 2 ^ (8 - fuel) →
      fuel ≤ 8 →
      checkPrefix fuel r x p2 p3 = true →
      checkTree 99730 (fuel + 9) r x p2 p3 = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro r x p2 p3 hp2 _ hchk
    simp only [Nat.sub_zero] at hp2
    have hp2' : p2 = 256 := by norm_num at hp2; exact hp2
    subst hp2'
    simp only [checkPrefix] at hchk
    split at hchk
    · rename_i hlt
      rw [checkTree, if_pos hlt]
    · exact checkLeaf8_sound hchk
  | succ f ih =>
    intro r x p2 p3 hp2 hf hchk
    simp only [checkPrefix] at hchk
    have hlt_lim : ¬ Nat.ble 99730 p2 = true := by
      intro hge
      have h1 : 99730 ≤ p2 := Nat.ble_eq.mp hge
      have h2 : 2 ^ (8 - (f + 1)) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    split at hchk
    · rename_i hlt
      rw [checkTree, if_pos hlt]
    · rename_i hnotlt
      obtain ⟨hb0, hb1⟩ := Bool.and_eq_true _ _ |>.mp hchk
      have hpow : 2 * p2 = 2 ^ (8 - f) := by
        rw [hp2]
        have : 8 - f = (8 - (f + 1)) + 1 := by omega
        rw [this, pow_succ]; ring
      change checkTree 99730 ((f + 9) + 1) r x p2 p3 = true
      rw [checkTree, if_neg hnotlt]
      by_cases hrr : Nat.ble 99730 r = true
      · rw [if_pos hrr]
      · rw [if_neg hrr, if_neg hlt_lim]
        dsimp only
        apply Bool.and_eq_true _ _ |>.mpr
        constructor
        · split
          · rename_i he0; rw [if_pos he0] at hb0; exact ih r (x / 2) (2 * p2) p3 hpow (by omega) hb0
          · rename_i ho0; rw [if_neg ho0] at hb0; exact ih r ((3 * x + 1) / 2) (2 * p2) (3 * p3) hpow (by omega) hb0
        · split
          · rename_i he1; rw [if_pos he1] at hb1; exact ih (r + p2) ((x + p3) / 2) (2 * p2) p3 hpow (by omega) hb1
          · rename_i ho1; rw [if_neg ho1] at hb1; exact ih (r + p2) ((3 * (x + p3) + 1) / 2) (2 * p2) (3 * p3) hpow (by omega) hb1

private lemma prefix_verified : checkPrefix 8 0 0 1 1 = true := by decide

private lemma tree_verified : checkTree 99730 17 0 0 1 1 = true :=
  checkPrefix_sound 8 0 0 1 1 (by norm_num) (by omega) prefix_verified

private lemma drop_small_start {start depth : ℕ} (h2 : 2 ≤ start) (hsmall : start < 99730)
    (hlong : 26 < depth) (hct : IsCoefTime start depth) : T^[depth] start < start :=
  checkTree_sound (by norm_num) 17 0 0 0 1 1 rfl (by omega) tree_verified start start depth
    (by omega) h2 hsmall hlong hct (by simp) (by simp [oddSteps]) (by intro e he; omega)

private def checkBoundStep (_d u p2 p3 : ℕ) : Bool :=
  if Nat.blt (3 * p2) (4 * p3) then
    Nat.blt (u * p3) (99730 * 3 * (p2 - p3))
  else
    true

private def checkBoundsChunk (steps d u p2 p3 : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  match steps with
  | 0 => (true, d, u, p2, p3)
  | s + 1 =>
    let ok := checkBoundStep d u p2 p3
    let p2' := 2 * p2
    let (u', p3') := if Nat.blt (3 * p3) p2' then (u + 1, 3 * p3) else (u, p3)
    let (rest, d1, u1, p21, p31) := checkBoundsChunk s (d + 1) u' p2' p3'
    (ok && rest, d1, u1, p21, p31)

private def checkBounds (outer inner d u p2 p3 : ℕ) : Bool :=
  match outer with
  | 0 => true
  | o + 1 =>
    let (ok, d1, u1, p21, p31) := checkBoundsChunk inner d u p2 p3
    ok && checkBounds o inner d1 u1 p21 p31

private lemma checkBoundsChunk_sound :
    ∀ steps d u p2 p3,
      p2 = 2 ^ d →
      p3 = 3 ^ u →
      p3 < p2 →
      p2 ≤ 3 * p3 →
      let (ok, d1, u1, p21, p31) := checkBoundsChunk steps d u p2 p3
      ok = true →
      d1 = d + steps ∧ p21 = 2 ^ d1 ∧ p31 = 3 ^ u1 ∧ p31 < p21 ∧ p21 ≤ 3 * p31 ∧
      ∀ k, d ≤ k → k < d + steps →
        let uk := Nat.log 3 (2 ^ k - 1)
        3 * 2 ^ k < 4 * 3 ^ uk →
        uk * 3 ^ uk / (3 * (2 ^ k - 3 ^ uk)) ≤ 99729 := by
  intro steps
  induction steps with
  | zero =>
    intro d u p2 p3 hp2 hp3 hlt hle _
    refine ⟨rfl, hp2, hp3, hlt, hle, ?_⟩
    intro k hdk hklt; omega
  | succ s ih =>
    intro d u p2 p3 hp2 hp3 hlt hle
    simp only [checkBoundsChunk]
    split
    · rename_i hup
      have hup' : 3 * p3 < 2 * p2 := Nat.blt_eq.mp hup
      have hp2' : 2 * p2 = 2 ^ (d + 1) := by rw [hp2, pow_succ]; ring
      have hp3' : 3 * p3 = 3 ^ (u + 1) := by rw [hp3, pow_succ]; ring
      have hih := ih (d + 1) (u + 1) (2 * p2) (3 * p3) hp2' hp3' hup' (by omega)
      rcases hEq : checkBoundsChunk s (d + 1) (u + 1) (2 * p2) (3 * p3) with ⟨rest, d1, u1, p21, p31⟩
      rw [hEq] at hih
      dsimp only at hih ⊢
      intro hok
      obtain ⟨hstep, hrest⟩ := Bool.and_eq_true _ _ |>.mp hok
      obtain ⟨hd1, hp21, hp31, hlt1, hle1, hall⟩ := hih hrest
      refine ⟨by omega, hp21, hp31, hlt1, hle1, ?_⟩
      intro k hdk hklt
      by_cases hkd : k = d
      · subst hkd
        have hu : Nat.log 3 (2 ^ k - 1) = u := by
          have hnz : 2 ^ k - 1 ≠ 0 := by
            have : 0 < 3 ^ u := by positivity
            omega
          apply Nat.le_antisymm
          · apply Nat.le_of_lt_succ
            apply (Nat.log_lt_iff_lt_pow (by decide) hnz).mpr
            rw [pow_succ]; omega
          · exact (Nat.le_log_iff_pow_le (by decide) hnz).mpr (by omega)
        rw [hu]
        intro hclose
        have hblt : Nat.blt (3 * p2) (4 * p3) = true := Nat.blt_eq.mpr (by rw [hp2, hp3]; exact hclose)
        simp only [checkBoundStep, hblt, if_true] at hstep
        have hmul : u * p3 < 99730 * 3 * (p2 - p3) := Nat.blt_eq.mp hstep
        have hgap : 0 < 3 * (2 ^ k - 3 ^ u) := by omega
        have hlt_div : u * 3 ^ u / (3 * (2 ^ k - 3 ^ u)) < 99730 := by
          apply (Nat.div_lt_iff_lt_mul hgap).mpr
          rw [← hp2, ← hp3]; linarith
        omega
      · exact hall k (by omega) (by omega)
    · rename_i hkeep
      have hkeep' : 2 * p2 ≤ 3 * p3 := by have := mt Nat.blt_eq.mpr hkeep; omega
      have hp2' : 2 * p2 = 2 ^ (d + 1) := by rw [hp2, pow_succ]; ring
      have hih := ih (d + 1) u (2 * p2) p3 hp2' hp3 (by omega) hkeep'
      rcases hEq : checkBoundsChunk s (d + 1) u (2 * p2) p3 with ⟨rest, d1, u1, p21, p31⟩
      rw [hEq] at hih
      dsimp only at hih ⊢
      intro hok
      obtain ⟨hstep, hrest⟩ := Bool.and_eq_true _ _ |>.mp hok
      obtain ⟨hd1, hp21, hp31, hlt1, hle1, hall⟩ := hih hrest
      refine ⟨by omega, hp21, hp31, hlt1, hle1, ?_⟩
      intro k hdk hklt
      by_cases hkd : k = d
      · subst hkd
        have hu : Nat.log 3 (2 ^ k - 1) = u := by
          have hnz : 2 ^ k - 1 ≠ 0 := by
            have : 0 < 3 ^ u := by positivity
            omega
          apply Nat.le_antisymm
          · apply Nat.le_of_lt_succ
            apply (Nat.log_lt_iff_lt_pow (by decide) hnz).mpr
            rw [pow_succ]; omega
          · exact (Nat.le_log_iff_pow_le (by decide) hnz).mpr (by omega)
        rw [hu]
        intro hclose
        have hblt : Nat.blt (3 * p2) (4 * p3) = true := Nat.blt_eq.mpr (by rw [hp2, hp3]; exact hclose)
        simp only [checkBoundStep, hblt, if_true] at hstep
        have hmul : u * p3 < 99730 * 3 * (p2 - p3) := Nat.blt_eq.mp hstep
        have hgap : 0 < 3 * (2 ^ k - 3 ^ u) := by omega
        have hlt_div : u * 3 ^ u / (3 * (2 ^ k - 3 ^ u)) < 99730 := by
          apply (Nat.div_lt_iff_lt_mul hgap).mpr
          rw [← hp2, ← hp3]; linarith
        omega
      · exact hall k (by omega) (by omega)

private lemma checkBounds_sound :
    ∀ outer inner d u p2 p3,
      p2 = 2 ^ d →
      p3 = 3 ^ u →
      p3 < p2 →
      p2 ≤ 3 * p3 →
      checkBounds outer inner d u p2 p3 = true →
      ∀ k, d ≤ k → k < d + outer * inner →
        let uk := Nat.log 3 (2 ^ k - 1)
        3 * 2 ^ k < 4 * 3 ^ uk →
        uk * 3 ^ uk / (3 * (2 ^ k - 3 ^ uk)) ≤ 99729 := by
  intro outer
  induction outer with
  | zero => intro inner d u p2 p3 _ _ _ _ _ k hdk hklt; simp at hklt; omega
  | succ o ih =>
    intro inner d u p2 p3 hp2 hp3 hlt hle hchk k hdk hklt
    simp only [checkBounds] at hchk
    rcases hEq : checkBoundsChunk inner d u p2 p3 with ⟨ok, d1, u1, p21, p31⟩
    rw [hEq] at hchk
    dsimp only at hchk
    obtain ⟨hok, hrest⟩ := Bool.and_eq_true _ _ |>.mp hchk
    have hchunk := checkBoundsChunk_sound inner d u p2 p3 hp2 hp3 hlt hle
    rw [hEq] at hchunk
    dsimp only at hchunk
    obtain ⟨hd1, hp21, hp31, hlt1, hle1, hall⟩ := hchunk hok
    by_cases hkin : k < d + inner
    · exact hall k hdk hkin
    · exact ih inner d1 u1 p21 p31 hp21 hp31 hlt1 hle1 hrest k (by omega)
        (by rw [hd1]; rw [show d + (o + 1) * inner = d + inner + o * inner by ring] at hklt; exact hklt)

private lemma bounds_verified :
    checkBounds 36 42 27 17 (2 ^ 27) (3 ^ 17) = true := by
  rfl

private lemma bound_through_1538 {depth : ℕ} (h27 : 27 ≤ depth) (h1538 : depth ≤ 1538)
    (hclose : 3 * 2 ^ depth < 4 * 3 ^ Nat.log 3 (2 ^ depth - 1)) :
    let u := Nat.log 3 (2 ^ depth - 1)
    u * 3 ^ u / (3 * (2 ^ depth - 3 ^ u)) ≤ 99729 :=
  checkBounds_sound 36 42 27 17 (2 ^ 27) (3 ^ 17) rfl rfl (by norm_num) (by norm_num)
    bounds_verified depth h27 (by omega) hclose

end

theorem main : H1 → H2 → OMA.R_oeis_a126241_R1_H2_R1.H2 := by
  intro hmod hconv start depth h2 hlong hct
  dsimp only
  intro hodds hclose hsize
  by_cases h1538 : depth ≤ 1538
  · have hu : oddSteps start depth = Nat.log 3 (2 ^ depth - 1) := odd_count_at_crossing hct
    have hclose' : 3 * 2 ^ depth < 4 * 3 ^ Nat.log 3 (2 ^ depth - 1) := by rwa [← hu]
    have hbound := bound_through_1538 (by omega) h1538 hclose'
    have hsmall : start < 99730 := by
      dsimp only at hbound
      rw [hu] at hsize
      omega
    exact drop_small_start h2 hsmall hlong hct
  · have hgt : 1538 < depth := by omega
    by_cases hgap : 3 ^ oddSteps start depth ≤ 2 * depth * (2 ^ depth - 3 ^ oddSteps start depth)
    · exact hmod start depth h2 hgt hct hodds hclose hgap hsize
    · exact hconv start depth h2 hgt hct hodds (by omega) hsize

end OMA.R_oeis_a126241_R1_H2_R1_H2_R1

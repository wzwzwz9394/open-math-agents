import OMAReductions.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou

-- Furanmaiの327680以上655360未満に対する証明(Apache-2.0)を使用
-- https://github.com/lefttosolve2/open-math-agents/blob/4ae20ba1fbe8f15f73de47f0f90bef1d2c282a5d/proofs/mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1.R1.H1.lean
-- huurouによる655360以上1310720未満の証明を対象範囲に合わせて変更
-- https://github.com/lefttosolve2/open-math-agents/pull/374806

-- 最初の13回の半減での偶奇は剰余ごとに決まり、64通りの商に共通する
-- 奇数のときは3x+1の直後の半減を含めて1回と数える
private def halfStep (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def prefixPair : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, u, v => (u, v)
  | t+1, u, v =>
    if v % 2 = 0 then prefixPair t (u/2) (v/2)
    else prefixPair t (3*u/2) ((3*v+1)/2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1.R1.H1.lean#L16-L41 (via LTS Wiki)
private lemma prefixPair_spec (a : ℕ → ℕ)
    (step : ∀ x, x ∈ Set.range a → halfStep x ∈ Set.range a)
    (q t u v : ℕ) (hu : 2^t ∣ u) (h : u*q+v ∈ Set.range a) :
    (prefixPair t u v).1*q + (prefixPair t u v).2 ∈ Set.range a := by
  induction t generalizing u v with
  | zero => exact h
  | succ t ih =>
    obtain ⟨w, rfl⟩ := hu
    rw [pow_succ]
    rw [pow_succ] at h
    have hx := step _ h
    let b := 2^t*w
    rw [show 2^t*2*w = b*2 by dsimp [b]; ring] at hx ⊢
    rw [prefixPair]
    unfold halfStep at hx
    rw [show b*2*q = b*q*2 by ring] at hx
    split
    next hv =>
      rw [if_pos (by omega), show (b*q*2 + v)/2 = b*q + v/2 by omega] at hx
      rw [show b*2/2 = b by omega]
      exact ih b _ ⟨w, rfl⟩ hx
    next hv =>
      rw [if_neg (by omega), show (3*(b*q*2+v)+1)/2 = 3*b*q + (3*v+1)/2 by
        rw [show 3*b*q = 3*(b*q) by ring]; omega] at hx
      rw [show 3*(b*2)/2 = 3*b by omega]
      exact ih (3*b) _ ⟨3*w, by dsimp [b]; ring⟩ hx

private def suffixCheck (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | t+1, x => decide (x < n) || decide (x % 5 = 0) || suffixCheck n t (halfStep x)

private lemma suffixCheck_false (a : ℕ → ℕ)
    (step : ∀ x, x ∈ Set.range a → halfStep x ∈ Set.range a)
    (hm : ∀ j, a 0 ≤ a j) (hf : ∀ j, a j % 5 ≠ 0)
    (t x : ℕ) (h : x ∈ Set.range a) : suffixCheck (a 0) t x = false := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    obtain ⟨j, rfl⟩ := h
    simp only [suffixCheck, decide_eq_false (not_lt.mpr (hm j)), decide_eq_false (hf j),
      Bool.false_or, ih _ (step _ ⟨j, rfl⟩)]

private def survivorResidues : List ℕ := [27, 159, 239, 319, 359, 479, 511, 639, 767, 959, 1151, 1179, 1279, 1407, 1439, 1627, 1819,
   1919, 1951, 1959, 2111, 2159, 2287, 2299, 2527, 2559, 2719, 2791, 2799, 2879, 2927, 3239,
   3391, 3431, 3519, 3567, 3711, 3791, 3839, 3867, 4187, 4287, 4319, 4351, 4719, 5087, 5119,
   5147, 5151, 5167, 5351, 5359, 5567, 5599, 5631, 5659, 5759, 5791, 5839, 5991, 6079, 6207,
   6351, 6367, 6427, 6471, 6527, 6759, 6847, 7039, 7167, 7359, 7407, 7551, 7647, 7679, 7711,
   7727, 8027, 8039, 8127, 8191, 8319, 8351, 8359, 8511, 8551, 8639, 8679, 8687, 8859, 9031,
   9087, 9119, 9199, 9307, 9319, 9471, 9499, 9727, 9831, 9967, 10239, 10399, 10559, 10599,
   10687, 10719, 10751, 10911, 11007, 11039, 11071, 11111, 11199, 11391, 11419, 11471, 11519,
   11567, 11591, 11679, 11967, 12059, 12191, 12287, 12399, 12479, 12539, 12767, 12799, 12827,
   12847, 12959, 13031, 13039, 13159, 13311, 13471, 13671, 13759, 13951, 14031, 14079, 14107,
   14207, 14427, 14439, 14591, 14619, 14719, 14747, 14951, 14959, 15099, 15359, 15387, 15391,
   15519, 15599, 15899, 15999, 16031, 16079, 16127, 16191, 16231, 16367, 16447, 16511, 16607,
   16667, 16711, 16799, 17087, 17179, 17279, 17311, 17407, 17647, 17659, 17791, 17871, 17887,
   17967, 18159, 18287, 18431, 18559, 18591, 18639, 18687, 18751, 18919, 18927, 19071, 19099,
   19151, 19199, 19227, 19271, 19327, 19439, 19559, 19711, 19739, 19967, 20207, 20479]

private def testBlock (i : ℕ) : Bool :=
  survivorResidues.all fun r =>
    let p := prefixPair 13 40960 r
    (List.range' (64 + 8*i) 8).all fun q =>
      suffixCheck (40960*q+r) 90 (p.1*q+p.2)

private lemma checkedBlock0 : testBlock 0 = true := by decide +kernel
private lemma checkedBlock1 : testBlock 1 = true := by decide +kernel
private lemma checkedBlock2 : testBlock 2 = true := by decide +kernel
private lemma checkedBlock3 : testBlock 3 = true := by decide +kernel
private lemma checkedBlock4 : testBlock 4 = true := by decide +kernel
private lemma checkedBlock5 : testBlock 5 = true := by decide +kernel
private lemma checkedBlock6 : testBlock 6 = true := by decide +kernel
private lemma checkedBlock7 : testBlock 7 = true := by decide +kernel

theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a hlo hhi hr hm hrec hf
  have step : ∀ x, x ∈ Set.range a → halfStep x ∈ Set.range a := by
    rintro _ ⟨j, rfl⟩
    unfold halfStep
    split
    next hj => exact ⟨j+1, (hrec j).trans (if_pos hj)⟩
    next hj =>
      refine ⟨j+1+1, ?_⟩
      rw [hrec (j+1), hrec j, if_neg hj, if_pos (by omega)]
  let q := a 0 / 40960
  let r := a 0 % 40960
  have eq : 40960*q+r = a 0 := Nat.div_add_mod _ _
  have hq : 64 ≤ q ∧ q < 128 := by dsimp [q]; omega
  let i := (q-64)/8
  have hi : i < 8 := by dsimp [i]; omega
  have ok : testBlock i = true := by
    interval_cases i
    · exact checkedBlock0
    · exact checkedBlock1
    · exact checkedBlock2
    · exact checkedBlock3
    · exact checkedBlock4
    · exact checkedBlock5
    · exact checkedBlock6
    · exact checkedBlock7
  unfold testBlock at ok
  have hrow := List.all_eq_true.mp ok r (show r ∈ survivorResidues from hr)
  have mem : q ∈ List.range' (64 + 8*i) 8 :=
    List.mem_range'_1.mpr (by dsimp [i]; omega)
  have done := List.all_eq_true.mp hrow q mem
  have reach := prefixPair_spec a step q 13 40960 r (by decide) ⟨0, eq.symm⟩

  rw [eq, suffixCheck_false a step hm hf 90 _ reach] at done
  contradiction

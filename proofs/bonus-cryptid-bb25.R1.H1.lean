import OMAReductions.R_bonus_cryptid_bb25_R1

/-!
# Proof of `bonus-cryptid-bb25.R1.H1`

We establish both parts of `OMA.R_bonus_cryptid_bb25_R1.H1`:
1. The exact 10-step prefix trajectory of `OMA.S_bonus_cryptid_bb25.advanceWalk` from
   `(1287547464911049659, 10)` to `(22863915909948835951, 16)`, verified step by step via
   `norm_num` certificates without kernel big-integer unfolding.
2. By induction on `t`, the Option-to-Total-Map Dichotomy: at every step `t`, either
   `(advanceWalk^[t]) (some s) = none` (absorbing halted state) or
   `(advanceWalk^[t]) (some s) = some ((walkStep^[t]) s)`. Consequently, whenever
   `((walkStep^[t]) s).2 = 0` and `((walkStep^[t]) s).1 % 3 ≠ 1`, step `t + 1` of `advanceWalk`
   yields `none`.
-/

open OMA.S_bonus_cryptid_bb25 (advanceWalk)

private def walkStep (p : ℕ × ℕ) : ℕ × ℕ :=
  let q := p.1 / 3
  if p.1 % 3 = 1 then (4 * q + 3, p.2 + 3)
  else if p.1 % 3 = 0 then (4 * q + 3, p.2 - 1)
  else (4 * q + 5, p.2 - 1)

private lemma step_mod1_eq (a b a' b' : ℕ)
    (h1 : a % 3 = 1) (ha' : 4 * (a / 3) + 3 = a') (hb' : b + 3 = b') :
    advanceWalk (some (a, b)) = some (a', b') := by
  simp only [advanceWalk, if_pos h1, ha', hb']

private lemma step_mod0_eq (a b a' b' : ℕ)
    (h0 : a % 3 = 0) (hb : b ≠ 0) (ha' : 4 * (a / 3) + 3 = a') (hb' : b - 1 = b') :
    advanceWalk (some (a, b)) = some (a', b') := by
  have h1 : a % 3 ≠ 1 := by omega
  simp only [advanceWalk, if_neg h1, if_neg hb, if_pos h0, ha', hb']

private lemma step_mod2_eq (a b a' b' : ℕ)
    (h2 : a % 3 = 2) (hb : b ≠ 0) (ha' : 4 * (a / 3) + 5 = a') (hb' : b - 1 = b') :
    advanceWalk (some (a, b)) = some (a', b') := by
  have h1 : a % 3 ≠ 1 := by omega
  have h0 : a % 3 ≠ 0 := by omega
  simp only [advanceWalk, if_neg h1, if_neg hb, if_neg h0, ha', hb']

private lemma iter_step {n : ℕ} {x y z : Option (ℕ × ℕ)}
    (h1 : advanceWalk x = y) (h2 : (advanceWalk^[n]) y = z) :
    (advanceWalk^[n + 1]) x = z := by
  calc
    (advanceWalk^[n + 1]) x = (advanceWalk^[n]) (advanceWalk x) := rfl
    _ = (advanceWalk^[n]) y := congrArg (advanceWalk^[n]) h1
    _ = z := h2

private lemma prefix_ten_steps :
    (advanceWalk^[10]) (some (1287547464911049659, 10)) =
      some (22863915909948835951, 16) := by
  apply iter_step (n := 9) (step_mod2_eq 1287547464911049659 10 1716729953214732881 9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  apply iter_step (n := 8) (step_mod2_eq 1716729953214732881 9 2288973270952977177 8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  apply iter_step (n := 7) (step_mod0_eq 2288973270952977177 8 3051964361270636239 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  apply iter_step (n := 6) (step_mod1_eq 3051964361270636239 7 4069285815027514987 10
    (by norm_num) (by norm_num) (by norm_num))
  apply iter_step (n := 5) (step_mod1_eq 4069285815027514987 10 5425714420036686651 13
    (by norm_num) (by norm_num) (by norm_num))
  apply iter_step (n := 4) (step_mod0_eq 5425714420036686651 13 7234285893382248871 12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  apply iter_step (n := 3) (step_mod1_eq 7234285893382248871 12 9645714524509665163 15
    (by norm_num) (by norm_num) (by norm_num))
  apply iter_step (n := 2) (step_mod1_eq 9645714524509665163 15 12860952699346220219 18
    (by norm_num) (by norm_num) (by norm_num))
  apply iter_step (n := 1) (step_mod2_eq 12860952699346220219 18 17147936932461626961 17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  apply iter_step (n := 0) (step_mod0_eq 17147936932461626961 17 22863915909948835951 16
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  rfl

private lemma advanceWalk_track (s : ℕ × ℕ) (t : ℕ) :
    (advanceWalk^[t]) (some s) = none ∨
    (advanceWalk^[t]) (some s) = some ((walkStep^[t]) s) := by
  induction t with
  | zero => exact Or.inr rfl
  | succ t ih =>
    have hA : (advanceWalk^[t + 1]) (some s) = advanceWalk ((advanceWalk^[t]) (some s)) :=
      Function.iterate_succ_apply' advanceWalk t (some s)
    have hW : (walkStep^[t + 1]) s = walkStep ((walkStep^[t]) s) :=
      Function.iterate_succ_apply' walkStep t s
    rw [hA, hW]
    rcases ih with hnone | hsome
    · exact Or.inl (congrArg advanceWalk hnone)
    · rw [hsome]
      rcases (walkStep^[t]) s with ⟨a, b⟩
      dsimp only [advanceWalk, walkStep]
      by_cases h1 : a % 3 = 1
      · exact Or.inr (by simp only [if_pos h1])
      · by_cases hb : b = 0
        · exact Or.inl (by simp only [if_neg h1, if_pos hb])
        · by_cases h0 : a % 3 = 0
          · exact Or.inr (by simp only [if_neg h1, if_neg hb, if_pos h0])
          · exact Or.inr (by simp only [if_neg h1, if_neg hb, if_neg h0])

private lemma advanceWalk_stop (s : ℕ × ℕ) (t : ℕ)
    (hb : ((walkStep^[t]) s).2 = 0) (ha : ((walkStep^[t]) s).1 % 3 ≠ 1) :
    (advanceWalk^[t + 1]) (some s) = none := by
  have hA : (advanceWalk^[t + 1]) (some s) = advanceWalk ((advanceWalk^[t]) (some s)) :=
    Function.iterate_succ_apply' advanceWalk t (some s)
  rw [hA]
  rcases advanceWalk_track s t with hnone | hsome
  · exact congrArg advanceWalk hnone
  · rw [hsome]
    cases hst : (walkStep^[t]) s with
    | mk a b =>
      rw [hst] at hb ha
      dsimp only at hb ha
      simp only [advanceWalk, if_neg ha, if_pos hb]

theorem OMA.solution : OMA.R_bonus_cryptid_bb25_R1.H1 :=
  ⟨prefix_ten_steps, advanceWalk_stop⟩

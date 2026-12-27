import OMAReductions.R_oeis_a110772_R1_H2_R1
import Mathlib

open OMA.S_oeis_a110772

private lemma concat_one_digit (c m : ℕ) (hpos : 0 < m) (hlt : m < 10) :
    concat c m = c * 10 + m := by
  have hdiv : m / 10 = 0 := Nat.div_eq_of_lt hlt
  unfold concat
  rw [Nat.digits_def' (by decide : 1 < 10) hpos, hdiv]
  simp

private lemma concat_two_digits (c m : ℕ) (hlo : 10 ≤ m) (hhi : m < 100) :
    concat c m = c * 100 + m := by
  have hpos : 0 < m := by omega
  have hdiv_pos : 0 < m / 10 := by omega
  have hdiv2 : m / 10 / 10 = 0 := by omega
  unfold concat
  rw [Nat.digits_def' (by decide : 1 < 10) hpos,
    Nat.digits_def' (by decide : 1 < 10) hdiv_pos, hdiv2]
  simp

private lemma step_eval {k c m₀ c₁ : ℕ} {L : List ℕ}
    (hs : state k = some (L, c))
    (hpos : 0 < m₀) (hnmem : m₀ ∉ L) (hc₁ : concat c m₀ = c₁) (hp : c₁.Prime)
    (hmin : ∀ x < m₀, ¬ (0 < x ∧ x ∉ L ∧ (concat c x).Prime)) :
    state (k + 1) = some (L ++ [m₀], c₁) := by
  classical
  have hex : ∃ x : ℕ, 0 < x ∧ x ∉ L ∧ (concat c x).Prime :=
    ⟨m₀, hpos, hnmem, by rwa [hc₁]⟩
  have hstep := OMA.R_oeis_a110772_R1.state_succ_of_candidate hs hex
  have hfind : Nat.find hex = m₀ := by
    rw [Nat.find_eq_iff]
    exact ⟨⟨hpos, hnmem, by rwa [hc₁]⟩, hmin⟩
  rw [hfind, hc₁] at hstep
  exact hstep

private lemma state_one : state 1 = some ([2, 3], 23) := by
  refine step_eval (k := 0) (c := 2) (m₀ := 3) (c₁ := 23) (L := [2])
    rfl (by omega) (by simp) (by rw [concat_one_digit 2 3 (by omega) (by omega)]) (by norm_num) ?_
  rintro x hx ⟨hxpos, hxn, hxp⟩
  rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl
  · rw [concat_one_digit 2 1 (by omega) (by omega)] at hxp
    exact absurd hxp (by norm_num)
  · exact hxn (by simp)

private lemma state_two : state 2 = some ([2, 3, 9], 239) := by
  refine step_eval (k := 1) (c := 23) (m₀ := 9) (c₁ := 239) (L := [2, 3])
    state_one (by omega) (by simp) (by rw [concat_one_digit 23 9 (by omega) (by omega)]) (by norm_num) ?_
  rintro x hx ⟨hxpos, hxn, hxp⟩
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [concat_one_digit 23 1 (by omega) (by omega)] at hxp; exact absurd hxp (by norm_num)
  · exact hxn (by simp)
  · exact hxn (by simp)
  · rw [concat_one_digit 23 4 (by omega) (by omega)] at hxp; exact absurd hxp (by norm_num)
  · rw [concat_one_digit 23 5 (by omega) (by omega)] at hxp; exact absurd hxp (by norm_num)
  · rw [concat_one_digit 23 6 (by omega) (by omega)] at hxp; exact absurd hxp (by norm_num)
  · rw [concat_one_digit 23 7 (by omega) (by omega)] at hxp; exact absurd hxp (by norm_num)
  · rw [concat_one_digit 23 8 (by omega) (by omega)] at hxp; exact absurd hxp (by norm_num)

private lemma state_three : state 3 = some ([2, 3, 9, 11], 23911) := by
  refine step_eval (k := 2) (c := 239) (m₀ := 11) (c₁ := 23911) (L := [2, 3, 9])
    state_two (by omega) (by simp) (by rw [concat_two_digits 239 11 (by omega) (by omega)]) (by norm_num) ?_
  rintro x hx ⟨hxpos, hxn, hxp⟩
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [concat_one_digit 239 1 (by omega) (by omega)] at hxp; exact absurd hxp (by norm_num)
  · exact hxn (by simp)
  · exact hxn (by simp)
  · rw [concat_one_digit 239 4 (by omega) (by omega)] at hxp; exact absurd hxp (by norm_num)
  · rw [concat_one_digit 239 5 (by omega) (by omega)] at hxp; exact absurd hxp (by norm_num)
  · rw [concat_one_digit 239 6 (by omega) (by omega)] at hxp; exact absurd hxp (by norm_num)
  · rw [concat_one_digit 239 7 (by omega) (by omega)] at hxp; exact absurd hxp (by norm_num)
  · rw [concat_one_digit 239 8 (by omega) (by omega)] at hxp; exact absurd hxp (by norm_num)
  · exact hxn (by simp)
  · rw [concat_two_digits 239 10 (by omega) (by omega)] at hxp; exact absurd hxp (by norm_num)

theorem OMA.solution : OMA.R_oeis_a110772_R1_H2_R1.H1 := by
  intro m hmem _ _ hav
  exfalso
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · obtain ⟨L, c, hs, hn⟩ := hav 1
    rw [state_one] at hs
    cases hs
    exact hn (by simp)
  · obtain ⟨L, c, hs, hn⟩ := hav 2
    rw [state_two] at hs
    cases hs
    exact hn (by simp)
  · obtain ⟨L, c, hs, hn⟩ := hav 3
    rw [state_three] at hs
    cases hs
    exact hn (by simp)

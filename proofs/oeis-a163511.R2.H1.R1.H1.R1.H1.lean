import OMAReductions.R_oeis_a163511_R2_H1_R1_H1_R1

-- Source: https://oeis.org/A163511
-- Credit: @trnorga

namespace OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1

open OMA.S_oeis_a163511

private lemma not_fifth_pow_of_lt {n rt : ℕ} (h1 : rt ^ 5 < n) (h2 : n < (rt + 1) ^ 5)
    (y : ℕ) : n ≠ y ^ 5 := by
  intro h
  rw [h] at h1 h2
  have hlt1 : rt < y := by
    by_contra hle
    push_neg at hle
    have := Nat.pow_le_pow_left hle 5
    omega
  have hlt2 : y < rt + 1 := by
    by_contra hle
    push_neg at hle
    have := Nat.pow_le_pow_left hle 5
    omega
  omega

private def goodU (u : ℕ) : Bool :=
  decide (3 ≤ u) &&
  decide (u % 2 = 1) &&
  decide (u % 31 = 7 ∨ u % 31 = 14 ∨ u % 31 = 19 ∨ u % 31 = 25 ∨ u % 31 = 28) &&
  (List.range 10).all (fun s =>
    if 2 ≤ s then
      (List.range 20).all (fun w => decide (u + 1 ≠ 2 ^ s * (16 * w + 1))) &&
      decide (u ≠ 2 ^ s + 1)
    else true) &&
  (List.range 10).all (fun s =>
    if 1 ≤ s then
      (List.range 160).all (fun v =>
        if v % 2 = 1 ∧ u = 2 ^ s * v + 1 then decide (5 ∣ s - 1) else true)
    else true)

private lemma goodU_imp_mem :
    ∀ u : Fin 301, goodU u.1 = true →
      u.1 ∈ [19, 59, 87, 107, 143, 183, 193, 211, 231, 267] := by
  decide +kernel

private lemma u_in_list {u : ℕ} (hu : u ≤ 300) (h3 : 3 ≤ u) (hodd : Odd u)
    (h31 : u % 31 = 7 ∨ u % 31 = 14 ∨ u % 31 = 19 ∨ u % 31 = 25 ∨ u % 31 = 28)
    (h1 : ∀ s w : ℕ, 2 ≤ s → u + 1 ≠ 2 ^ s * (16 * w + 1))
    (h2 : ∀ s : ℕ, 2 ≤ s → u ≠ 2 ^ s + 1)
    (h4 : ∀ s v : ℕ, 1 ≤ s → Odd v → u = 2 ^ s * v + 1 → 5 ∣ s - 1) :
    u ∈ [19, 59, 87, 107, 143, 183, 193, 211, 231, 267] := by
  apply goodU_imp_mem ⟨u, by omega⟩
  simp only [goodU, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨h3, ?_⟩, h31⟩, ?_⟩, ?_⟩
  · rcases hodd with ⟨k, rfl⟩; omega
  · intro s _
    split_ifs with hs
    · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      exact ⟨fun w _ => h1 s w hs, h2 s hs⟩
    · rfl
  · intro s _
    split_ifs with hs
    · simp only [List.all_eq_true, List.mem_range]
      intro v _
      split_ifs with hv
      · simp only [decide_eq_true_eq]
        exact h4 s v hs (Nat.odd_iff.mpr hv.1) hv.2
      · rfl
    · rfl

private lemma a_eq_19 : a (19 ^ 5) = 41975381958125 := by decide +kernel
private lemma a_eq_59 : a (59 ^ 5) = 171035391683147210065 := by decide +kernel
private lemma a_eq_87 : a (87 ^ 5) = 977474392919527827492259 := by decide +kernel
private lemma a_eq_107 : a (107 ^ 5) = 2454280203673941332705 := by decide +kernel
private lemma a_eq_143 : a (143 ^ 5) = 2733569897522283687857 := by decide +kernel
private lemma a_eq_183 : a (183 ^ 5) = 4424918248165401181819544921 := by decide +kernel
private lemma a_eq_193 : a (193 ^ 5) = 8738169515471509864101 := by decide +kernel
private lemma a_eq_211 : a (211 ^ 5) = 4451606489943635947520298828125 := by decide +kernel
private lemma a_eq_231 : a (231 ^ 5) = 6141400455359569261566966180689 := by decide +kernel
private lemma a_eq_267 : a (267 ^ 5) = 2509195884669222267575485 := by decide +kernel

end OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a163511_R2_H1_R1_H1_R1.H1 := by
  intro u y hu h3 hodd h31 h1 h2 h4
  have hmem := OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.u_in_list hu h3 hodd h31 h1 h2 h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.a_eq_19]
    exact OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.not_fifth_pow_of_lt (rt := 530)
      (by norm_num) (by norm_num) y
  · rw [OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.a_eq_59]
    exact OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.not_fifth_pow_of_lt (rt := 11133)
      (by norm_num) (by norm_num) y
  · rw [OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.a_eq_87]
    exact OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.not_fifth_pow_of_lt (rt := 62808)
      (by norm_num) (by norm_num) y
  · rw [OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.a_eq_107]
    exact OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.not_fifth_pow_of_lt (rt := 18966)
      (by norm_num) (by norm_num) y
  · rw [OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.a_eq_143]
    exact OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.not_fifth_pow_of_lt (rt := 19379)
      (by norm_num) (by norm_num) y
  · rw [OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.a_eq_183]
    exact OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.not_fifth_pow_of_lt (rt := 338205)
      (by norm_num) (by norm_num) y
  · rw [OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.a_eq_193]
    exact OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.not_fifth_pow_of_lt (rt := 24450)
      (by norm_num) (by norm_num) y
  · rw [OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.a_eq_211]
    exact OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.not_fifth_pow_of_lt (rt := 1348041)
      (by norm_num) (by norm_num) y
  · rw [OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.a_eq_231]
    exact OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.not_fifth_pow_of_lt (rt := 1437651)
      (by norm_num) (by norm_num) y
  · rw [OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.a_eq_267]
    exact OMA.P_oeis_a163511_R2_H1_R1_H1_R1_H1.not_fifth_pow_of_lt (rt := 75841)
      (by norm_num) (by norm_num) y

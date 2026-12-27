import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @damred

namespace CommonCarry699

def Witness (n i j : ℕ) : Prop :=
  ∃ p d : ℕ, p.Prime ∧ i ≤ p ∧ 0 < d ∧ n % p^d < i % p^d ∧ n % p^d < j % p^d

-- With j fixed, keep an upper bound u for the columns i still to check.
-- If p covers j and u ≤ p, u < p^d, it also covers every i in (n % p^d, u].
def cover (n j u : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (u < 4)
  | (p,d) :: xs =>
    if u ≤ p ∧ u < p^d ∧ n % p^d < j % p^d then
      cover n j (min u (n % p^d)) xs
    else cover n j u xs

theorem cover_sound {n i j : ℕ} (hi : 4 ≤ i) (xs : List (ℕ × ℕ)) (u : ℕ) (hu : i ≤ u)
    (hp : xs.all (fun a => decide (a.1.Prime ∧ 0 < a.2)) = true)
    (hc : cover n j u xs = true) : Witness n i j := by
  induction xs generalizing u with
  | nil =>
    simp only [cover, decide_eq_true_eq] at hc
    omega
  | cons a xs ih =>
    obtain ⟨p,d⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [cover] at hc
    split at hc
    · rename_i h
      by_cases hsmall : i ≤ n % p^d
      · exact ih _ (Nat.le_min.mpr ⟨hu, hsmall⟩) hp.2 hc
      · refine ⟨p, d, hp.1.1, Nat.le_trans hu h.1, hp.1.2, ?_, h.2.2⟩
        rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hu h.2.1)]
        exact Nat.lt_of_not_ge hsmall
    · exact ih _ hu hp.2 hc

def row (n : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  xs.all (fun a => decide (a.1.Prime ∧ 0 < a.2)) &&
  (List.range 45).all fun j =>
    decide (n^2 ≤ j^3 ∨ n/2 < j) || cover n j (min 26 (j - 1)) xs

def rows (base : ℕ) : List (List (ℕ × ℕ)) → Bool
  | [] => decide (300 < base)
  | xs :: xss => row base xs && rows (base+1) xss

theorem rows_sound {n : ℕ} (hn : n ≤ 300) (xss : List (List (ℕ × ℕ)))
    (base : ℕ) (hb : base ≤ n) (h : rows base xss = true) :
    ∃ xs, row n xs = true := by
  induction xss generalizing base with
  | nil =>
    simp only [rows, decide_eq_true_eq] at h
    omega
  | cons xs xss ih =>
    rw [rows, Bool.and_eq_true] at h
    by_cases he : base = n
    · exact ⟨xs, he ▸ h.1⟩
    · exact ih _ (by omega) h.2

-- Each row n lists at most three candidate prime powers (p,d).
def candidates : List (List (ℕ × ℕ)) :=
[
  [], [], [], [], [], [],
  [], [], [], [], [], [],
  [(11, 1)], [(11, 1)], [(7, 1)], [(7, 1)], [(7, 1)], [(7, 1)],
  [(17, 1)], [(17, 1)], [(17, 1)], [(19, 1)], [(11, 1)], [(11, 1)],
  [(11, 1)], [(11, 1)], [(13, 1)], [(13, 1)], [(13, 1)], [(13, 1)],
  [(29, 1)], [(29, 1)], [(29, 1)], [(11, 1)], [(11, 1)], [(11, 1)],
  [(11, 1)], [(17, 1)], [(19, 1)], [(13, 1)], [(13, 1)], [(13, 1)],
  [(13, 1)], [(41, 1)], [(41, 1)], [(43, 1)], [(23, 1)], [(23, 1)],
  [(23, 1)], [(23, 1)], [(47, 1)], [(17, 1)], [(17, 1)], [(17, 1)],
  [(17, 1)], [(53, 1)], [(53, 1)], [(19, 1)], [(19, 1)], [(19, 1)],
  [(19, 1)], [(29, 1)], [(31, 1)], [(31, 1)], [(31, 1)], [(31, 1)],
  [(31, 1), (11, 1), (7, 1)], [(67, 1)], [(17, 1)], [(17, 1)], [(17, 1)], [(23, 1)],
  [(23, 1)], [(71, 1)], [(37, 1)], [(37, 1)], [(19, 1)], [(19, 1)],
  [(19, 1)], [(19, 1)], [(79, 1)], [(79, 1)], [(41, 1)], [(41, 1)],
  [(41, 1)], [(41, 1)], [(43, 1)], [(29, 1)], [(29, 1)], [(29, 1)],
  [(29, 1)], [(89, 1)], [(23, 1)], [(23, 1)], [(23, 1)], [(23, 1)],
  [(31, 1)], [(47, 1)], [(97, 1)], [(97, 1)], [(97, 1)], [(101, 1)],
  [(101, 1)], [(101, 1)], [(101, 1)], [(103, 1)], [(53, 1)], [(53, 1)],
  [(53, 1)], [(53, 1)], [(107, 1)], [(37, 1)], [(37, 1)], [(37, 1)],
  [(37, 1)], [(113, 1)], [(29, 1)], [(29, 1)], [(29, 1)], [(29, 1)],
  [(59, 1)], [(59, 1)], [(61, 1)], [(41, 1)], [(31, 1)], [(31, 1)],
  [(31, 1)], [(31, 1)], [(127, 1)], [(43, 1)], [(43, 1)], [(43, 1)],
  [(43, 1)], [(131, 1)], [(67, 1)], [(67, 1)], [(67, 1)], [(67, 1)],
  [(137, 1)], [(137, 1)], [(137, 1)], [(47, 1)], [(47, 1)], [(47, 1)],
  [(47, 1)], [(29, 1)], [(29, 1)], [(29, 1)], [(29, 1)], [(37, 1)],
  [(37, 1)], [(37, 1)], [(149, 1)], [(151, 1)], [(151, 1)], [(31, 1)],
  [(31, 1)], [(31, 1)], [(31, 1)], [(53, 1)], [(53, 1)], [(53, 1)],
  [(53, 1)], [(163, 1)], [(41, 1)], [(41, 1)], [(41, 1)], [(41, 1)],
  [(83, 1)], [(83, 1)], [(167, 1)], [(167, 1), (13, 2)], [(43, 1)], [(43, 1)],
  [(43, 1)], [(43, 1)], [(173, 1)], [(59, 1)], [(59, 1)], [(59, 1)],
  [(59, 1)], [(89, 1)], [(179, 1)], [(61, 1)], [(61, 1)], [(37, 1)],
  [(37, 1)], [(37, 1)], [(37, 1)], [(47, 1)], [(47, 1)], [(47, 1)],
  [(191, 1)], [(191, 1)], [(97, 1)], [(97, 1)], [(97, 1)], [(97, 1)],
  [(197, 1)], [(197, 1)], [(197, 1)], [(67, 1)], [(67, 1)], [(67, 1)],
  [(67, 1)], [(41, 1)], [(41, 1)], [(41, 1)], [(41, 1)], [(103, 1)],
  [(103, 1), (19, 1), (7, 1)], [(211, 1)], [(53, 1)], [(53, 1)], [(53, 1)], [(43, 1)],
  [(43, 1)], [(43, 1)], [(43, 1)], [(73, 1)], [(73, 1)], [(73, 1)],
  [(37, 1)], [(37, 1)], [(37, 1)], [(37, 1)], [(113, 1)], [(113, 1)],
  [(113, 1)], [(113, 1)], [(227, 1)], [(229, 1)], [(229, 1)], [(233, 1)],
  [(233, 1)], [(47, 1)], [(47, 1)], [(47, 1)], [(47, 1)], [(59, 1)],
  [(79, 1)], [(239, 1)], [(239, 1)], [(241, 1)], [(61, 1)], [(61, 1)],
  [(41, 1)], [(41, 1)], [(41, 1)], [(41, 1)], [(83, 1)], [(83, 1)],
  [(83, 1)], [(251, 1)], [(127, 1)], [(127, 1)], [(127, 1)], [(127, 1)],
  [(43, 1)], [(43, 1)], [(43, 1)], [(43, 1)], [(131, 1)], [(131, 1)],
  [(131, 1)], [(53, 1)], [(53, 1)], [(53, 1)], [(53, 1)], [(67, 1)],
  [(67, 1)], [(67, 1)], [(269, 1)], [(271, 1)], [(137, 1)], [(137, 1)],
  [(137, 1)], [(137, 1)], [(139, 1)], [(139, 1)], [(139, 1)], [(139, 1)],
  [(47, 1)], [(47, 1)], [(47, 1)], [(47, 1)], [(71, 1)], [(71, 1)],
  [(71, 1), (41, 1), (11, 1)], [(71, 1), (41, 1), (11, 1)], [(41, 1), (29, 1)], [(97, 1)], [(73, 1)], [(73, 1)],
  [(73, 1)], [(59, 1)], [(59, 1)], [(59, 1)], [(59, 1)], [(149, 1)],
  [(149, 1)]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem checked : rows 0 candidates = true := by decide +kernel

end CommonCarry699

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n i j hn hi hi' _ hij hj hcube
  have hj' : j < 45 := by
    by_contra h
    have hl := Nat.pow_le_pow_left (Nat.le_of_not_gt h) 3
    have hr := Nat.pow_le_pow_left hn 2
    omega
  obtain ⟨xs,h⟩ := CommonCarry699.rows_sound hn _ 0 (Nat.zero_le n) CommonCarry699.checked
  rw [CommonCarry699.row, Bool.and_eq_true] at h
  have hc := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj')
  rw [Bool.or_eq_true, decide_eq_true_eq] at hc
  exact CommonCarry699.cover_sound hi xs _ (Nat.le_min.mpr ⟨hi', by omega⟩) h.1
    (hc.resolve_left (by omega))

import OMAReductions.R_oeis_a323016_R1
-- Step oeis-a323016.R1.H1: hypothesis H1 of reduction oeis-a323016.R1
-- Credit: @muhuuh

/-!
A finite check. For each `4 ≤ n ≤ 200` the kernel finds `p, q, r, s` among the primes from 5 to
67 with `24n + 4 = p² + q² + r² + s²`, and confirms each is prime by trial division (all are
below `9 ^ 2`).
-/

theorem OMA.a323016_certificate : ∀ n ∈ List.range 201, 4 ≤ n →
    ∃ p ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    ∃ q ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    ∃ r ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    ∃ s ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
      24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 ∧
      ∀ x ∈ [p, q, r, s], 5 ≤ x ∧ x < 9 ^ 2 ∧ ∀ d ∈ List.range 9, 2 ≤ d → d < x → ¬d ∣ x := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a323016_R1.H1 := by
  have key : ∀ x, (2 ≤ x ∧ ∀ d ∈ List.range 9, 2 ≤ d → d < x → ¬d ∣ x) → x < 9 ^ 2 → x.Prime :=
    fun x ⟨h2, hx⟩ hl => Nat.prime_def_le_sqrt.mpr ⟨h2, fun d hd hle hdv => hx d
      (List.mem_range.mpr (hle.trans_lt (Nat.sqrt_lt'.mpr hl))) hd (hle.trans_lt (Nat.sqrt_lt_self (by omega))) hdv⟩
  intro n hn h4
  obtain ⟨p, -, q, -, r, -, s, -, he, hT⟩ :=
    OMA.a323016_certificate n (List.mem_range.mpr (by omega)) h4
  have P : ∀ x ∈ [p, q, r, s], x.Prime ∧ 5 ≤ x := fun x hx =>
    have ⟨h5, hl, h⟩ := hT x hx
    ⟨key x ⟨by omega, h⟩ hl, h5⟩
  exact ⟨p, q, r, s, (P p (by simp)).1, (P q (by simp)).1, (P r (by simp)).1, (P s (by simp)).1,
    (P p (by simp)).2, (P q (by simp)).2, (P r (by simp)).2, (P s (by simp)).2, he⟩

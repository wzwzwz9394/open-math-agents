import OMAReductions.R_oeis_a228430_R1

/-!
Zhi-Wei Sun proposed the two triangular-number representations recorded in
OEIS A228430 (https://oeis.org/A228430). This verifies the range 1 through
300 in perturbedmuffin's reduction. Each table gives the first summand x
for its index n. The zero entries mark the exceptions, including index zero.
-/
namespace SunRepresentations

private def quartic : Array ℕ :=
  #[
    0, 0, 1, 2, 1, 1, 0, 2, 1, 1, 3, 2, 1, 1, 4, 2, 5, 1,
    7, 14, 1, 1, 3, 10, 2, 4, 4, 22, 2, 8, 4, 3, 10, 4, 3, 2,
    1, 5, 7, 2, 2, 1, 4, 2, 2, 1, 7, 2, 2, 4, 7, 7, 2, 4,
    4, 2, 5, 1, 3, 2, 17, 1, 8, 2, 1, 1, 8, 2, 14, 1, 4, 7,
    1, 4, 4, 47, 2, 1, 7, 2, 13, 4, 8, 26, 22, 1, 4, 2, 5, 4,
    8, 2, 2, 4, 7, 7, 2, 1, 4, 7, 1, 4, 4, 2, 38, 4, 3, 2,
    1, 4, 4, 2, 2, 1, 4, 7, 2, 8, 12, 74, 14, 4, 8, 7, 6, 29,
    4, 6, 2, 17, 3, 7, 1, 4, 7, 7, 1, 5, 7, 3, 26, 1, 3, 7,
    2, 4, 8, 2, 22, 1, 4, 7, 5, 13, 8, 22, 5, 4, 7, 7, 2, 4,
    19, 15, 2, 4, 7, 2, 2, 1, 7, 10, 2, 4, 8, 6, 2, 4, 7, 11,
    1, 16, 4, 2, 9, 1, 16, 7, 1, 37, 3, 2, 14, 4, 4, 19, 6, 8,
    16, 3, 2, 4, 8, 19, 1, 8, 4, 7, 1, 1, 4, 3, 5, 13, 3, 2,
    2, 5, 7, 2, 2, 4, 7, 3, 1, 8, 3, 7, 5, 1, 31, 19, 6, 4,
    4, 3, 26, 5, 4, 2, 14, 5, 4, 7, 22, 8, 7, 7, 5, 4, 4, 10,
    5, 8, 7, 11, 5, 5, 80, 6, 2, 4, 3, 10, 2, 1, 8, 22, 2, 8,
    7, 6, 1, 4, 8, 7, 2, 4, 16, 19, 6, 5, 7, 6, 17, 4, 12, 2,
    2, 4, 19, 14, 5, 8, 4, 3, 1, 5, 7, 2, 1
  ]

private def cubic : Array ℕ :=
  #[
    0, 0, 1, 0, 1, 1, 4, 2, 1, 1, 7, 2, 1, 1, 0, 7, 2, 1,
    7, 3, 2, 1, 7, 2, 1, 0, 4, 10, 2, 4, 7, 3, 5, 4, 3, 2,
    1, 5, 4, 19, 6, 1, 16, 6, 2, 1, 4, 7, 1, 8, 7, 10, 2, 4,
    7, 2, 5, 1, 4, 7, 37, 5, 8, 31, 1, 1, 4, 2, 5, 1, 16, 2,
    1, 8, 4, 7, 1, 5, 19, 6, 2, 4, 3, 2, 22, 1, 4, 7, 9, 4,
    16, 3, 25, 13, 4, 7, 1, 8, 16, 7, 1, 4, 7, 6, 2, 16, 15, 7,
    1, 9, 52, 10, 5, 5, 7, 6, 2, 40, 4, 2, 37, 5, 7, 7, 6, 16,
    19, 7, 2, 28, 16, 7, 1, 8, 8, 7, 6, 28, 4, 6, 17, 1, 12, 23,
    37, 12, 8, 10, 6, 1, 7, 14, 5, 4, 8, 7, 10, 13, 16, 7, 2, 37,
    7, 7, 1, 16, 7, 11, 1, 8, 7, 7, 5, 8, 16, 26, 5, 13, 4, 11,
    1, 9, 8, 7, 2, 1, 7, 7, 10, 52, 12, 10, 13, 9, 8, 31, 9, 20,
    7, 3, 2, 13, 8, 19, 13, 16, 11, 7, 6, 4, 16, 14, 10, 16, 7, 7,
    25, 17, 7, 7, 2, 5, 7, 6, 1, 16, 11, 11, 46, 13, 52, 19, 6, 4,
    16, 7, 5, 13, 8, 11, 22, 8, 35, 7, 6, 16, 7, 11, 13, 16, 7, 10,
    10, 4, 8, 7, 9, 5, 55, 2, 22, 13, 11, 19, 49, 1, 8, 7, 5, 8,
    7, 7, 1, 100, 16, 7, 13, 12, 8, 22, 22, 5, 16, 11, 37, 1, 8, 10,
    25, 12, 7, 7, 10, 4, 19, 11, 5, 13, 7, 14, 1
  ]

/-- The divisors tested are 2 up to and including k + 1. -/
private def noDivisor (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (p % (k + 2) != 0) && noDivisor p k

private theorem noDivisor_sound {p k : ℕ} (h : noDivisor p k = true) :
    ∀ d, 2 ≤ d → d ≤ k+1 → ¬ d ∣ p := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [noDivisor, Bool.and_eq_true, bne_iff_ne] at h
    intro d hd hdk
    by_cases he : d = k+2
    · subst d
      exact fun hdvd => h.1 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact ih h.2 d hd (by omega)

private def trial (p : ℕ) : Bool :=
  decide (2 ≤ p) && noDivisor p (p.sqrt - 1)

private theorem trial_sound {p : ℕ} (h : trial p = true) : p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, fun d hd hs => ?_⟩
  exact noDivisor_sound h.2 d hd (by omega)

private def checkEntry (e : ℕ) (w : Array ℕ) (n : ℕ) : Bool :=
  let x := w[n]?.getD 0
  let y := n-x
  decide (0 < x ∧ x < n) && trial (x^e + y*(y+1)/2)

private theorem checkEntry_sound {e n : ℕ} {w : Array ℕ} (h : checkEntry e w n = true) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ (x^e + y*(y+1)/2).Prime := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpos,hlt⟩, hp⟩ := h
  exact ⟨w[n]?.getD 0, n - w[n]?.getD 0, hpos, by omega, by omega, trial_sound hp⟩

private def verified (n : ℕ) : Bool :=
  (decide (n ∈ ([0,1,6] : List ℕ)) || checkEntry 4 quartic n) &&
  (decide (n ∈ ([0,1,3,14,25] : List ℕ)) || checkEntry 3 cubic n)

set_option maxRecDepth 16000 in
private theorem tables_ok : (List.range 301).all verified = true := by decide +kernel

end SunRepresentations

open SunRepresentations in
theorem OMA.solution : OMA.R_oeis_a228430_R1.H1 := by
  have cert (n : ℕ) (hn : n ≤ 300) : verified n = true :=
    List.all_eq_true.mp tables_ok n (List.mem_range.mpr (by omega))
  constructor
  · intro n hn hmax
    constructor
    · rintro ⟨x,y,hx,hy,he,hp⟩
      refine ⟨by omega, ?_⟩
      rintro rfl
      have hx' : x ≤ 5 := by omega
      have hy' : y ≤ 5 := by omega
      interval_cases x <;> interval_cases y <;> norm_num at *
    · rintro ⟨h1,h6⟩
      have hall := cert n hmax
      simp only [verified, Bool.and_eq_true] at hall
      have h := hall.1
      have hz : n ≠ 0 := by omega
      apply checkEntry_sound (w := quartic)
      simpa [hz,h1,h6] using h
  · intro n hn hmax hnexc
    have hall := cert n hmax
    simp only [verified, Bool.and_eq_true] at hall
    have h := hall.2
    have hz : n ≠ 0 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnexc
    apply checkEntry_sound (w := cubic)
    simpa [hz,hnexc.1,hnexc.2.1,hnexc.2.2.1,hnexc.2.2.2] using h

import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @czm111111

/-!
# A fixed-height test for the vertical lines of the knight automaton

At time t = 2^n consider the vertical line x = 2t - d. The two fastest moves
give an XOR rule on the leading edge. Iterating the rule in blocks of length
2^n cancels both middle terms and leaves only the two endpoints.

Inside the edge, a birth at height t - r with 0 < d < r < t would generate
births at the *fixed* height r at all later dyadic times. Thus a single-site
gap arbitrarily far out suffices. For d ≥ 0 every remaining birth lies within
distance d of one of the two heights ±t. In particular the bound is uniform in n.

Source: https://oeis.org/A322051, with generation one indexed by gen 0.
Uses the symmetry and update lemmas from A322051.R1.H1.R1.
The lemma relay_of_copy connects the first hypothesis to the merged sibling
copy theorem in proofs/oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H3.lean (LTS Wiki).
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2

open Finset OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

/-- A birth at fixed distance below the tip produces a fixed height after doubling. -/
def H1 : Prop :=
  ∀ d r : ℤ, 0 < d → d < r → ∀ n : ℕ, r < (2 : ℤ)^n →
    (2 * (2 : ℤ)^n - d, (2 : ℤ)^n - r) ∈ gen (2^n) \ gen (2^n - 1) →
    ∀ m : ℕ, n < m →
      (2 * (2 : ℤ)^m - d, r) ∈ gen (2^m) \ gen (2^m - 1)

/-- The local question reads one site at a time. Subsequence choices can depend on d and r. -/
def H2 : Prop :=
  ∀ d r : ℤ, 0 < d → d < r → ∀ N : ℕ, ∃ m ≥ N,
    (2 * (2 : ℤ)^m - d, r) ∉ gen (2^m) \ gen (2^m - 1)

/-- Apply the ordinary copy repeatedly, then use the reflected copy exactly once. -/
lemma relay_of_copy (copy : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1.H3) : H1 := by
  intro d r hd hrd n hr hb
  have step : ∀ k ≥ n, r < (2 : ℤ)^k ∧
      (2 * (2 : ℤ)^k - d, (2 : ℤ)^k - r) ∈ gen (2^k) \ gen (2^k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨hr, hb⟩
    | succ k _ ih =>
      have h := (copy k _ ih.2 (by dsimp; omega) (by dsimp; omega)).1
      rw [pow_succ (2 : ℤ)]
      refine ⟨by omega, ?_⟩
      convert h using 2 <;> dsimp <;> ring
  rintro (_ | k) hk
  · omega
  obtain ⟨hrk, hbk⟩ := step k (by omega)
  have h := (copy k _ hbk (by dsimp; omega) (by dsimp; omega)).2.1
    (by dsimp; omega) (by dsimp; omega)
  rw [pow_succ (2 : ℤ)]
  convert h using 2 <;> dsimp <;> ring

lemma speed (t : ℕ) (p : ℤ × ℤ) (hp : p ∈ gen t) :
    p.1 ≤ 2 * (t : ℤ) ∧ p.1 + p.2 ≤ 3 * (t : ℤ) ∧ p.1 - p.2 ≤ 3 * (t : ℤ) := by
  induction t generalizing p with
  | zero =>
    simp only [gen, mem_singleton] at hp
    subst p
    norm_num
  | succ t ih =>
    rcases (mem_gen_succ t p).mp hp with old | ⟨⟨q, hq, h⟩, _⟩
    · have := ih p old
      omega
    have prev := ih q hq
    rcases mem_image.mp h with ⟨v, hv, rfl⟩
    rcases (knight_mem v).mp hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> omega

/-- Only the two predecessors advancing by two in x can reach this column. -/
lemma fastest (t : ℕ) (y : ℤ) :
    ((2 * ((t + 1 : ℕ) : ℤ), y) ∈ gen (t + 1)) ↔
      ¬ ((2 * (t : ℤ), y + 1) ∈ gen t ↔ (2 * (t : ℤ), y - 1) ∈ gen t) := by
  let p := (2 * ((t + 1 : ℕ) : ℤ), y)
  let a := (2 * (t : ℤ), y + 1)
  let b := (2 * (t : ℤ), y - 1)
  have hne : a ≠ b := by simp [a, b]; omega
  have hp : p ∉ gen t := by
    intro h
    have := (speed t p h).1
    dsimp [p] at this
    omega
  have ha : p ∈ nbrs a := by
    rw [mem_nbrs, knight_mem]
    simp only [p, a, Prod.mk_sub_mk, Prod.mk.injEq]
    omega
  have hb : p ∈ nbrs b := by
    rw [mem_nbrs, knight_mem]
    simp only [p, b, Prod.mk_sub_mk, Prod.mk.injEq]
    omega
  have hf : ((nbrs p).filter fun q => q ∈ gen t) =
      (({a, b} : Finset (ℤ × ℤ)).filter fun q => q ∈ gen t) := by
    ext q
    rw [mem_filter, mem_filter, mem_insert, mem_singleton, mem_nbrs, knight_mem]
    by_cases hq : q ∈ gen t
    · obtain ⟨x, z⟩ := q
      have hx := (speed t _ hq).1
      simp only [hq, and_true, Prod.mk_sub_mk, Prod.mk.injEq, p, a, b]
      dsimp at hx
      omega
    · simp [hq]
  change p ∈ gen (t+1) ↔ ¬ (a ∈ gen t ↔ b ∈ gen t)
  rw [mem_gen_succ, hf, filter_insert, filter_singleton]
  by_cases h₁ : a ∈ gen t <;> by_cases h₂ : b ∈ gen t <;>
    simp [hp, h₁, h₂, hne]
  · exact ⟨a.1, a.2, h₁, ha⟩
  · exact ⟨b.1, b.2, h₂, hb⟩

/-- Frobenius doubling on the leading column, starting at any time t. -/
lemma jump (n t : ℕ) (y : ℤ) :
    ((2 * ((t + 2^n : ℕ) : ℤ), y) ∈ gen (t + 2^n)) ↔
      ¬ ((2 * (t : ℤ), y + (2 : ℤ)^n) ∈ gen t ↔ (2 * (t : ℤ), y - (2 : ℤ)^n) ∈ gen t) := by
  induction n generalizing t y with
  | zero => simpa using fastest t y
  | succ n ih =>
    rw [pow_succ (2 : ℕ), mul_two, ← Nat.add_assoc, ih, ih, ih, pow_succ (2 : ℤ),
      add_sub_cancel_right, sub_add_cancel]
    rw [show y + 2^n + 2^n = y + (2 : ℤ)^n * 2 by ring,
        show y - 2^n - 2^n = y - (2 : ℤ)^n * 2 by ring]
    tauto

lemma leading (n : ℕ) (y : ℤ) (h : (2 * (2 : ℤ)^n, y) ∈ gen (2^n)) :
    y = (2 : ℤ)^n ∨ y = -(2 : ℤ)^n := by
  have h0 := jump n 0 y
  simp only [zero_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, mul_zero, gen,
    mem_singleton, Prod.mk.injEq, true_and] at h0
  have h1 := h0.mp h
  by_contra! hfail
  apply h1
  omega

/-- A positive height in the inner interval would persist after one reflection. -/
lemma low (h1 : H1) (h2 : H2) (n : ℕ) (d y : ℤ) (hd : 0 < d) (hy : 0 < y)
    (hb : (2 * (2 : ℤ)^n - d, y) ∈ gen (2^n) \ gen (2^n - 1)) :
    (2 : ℤ)^n - d ≤ y := by
  by_contra! h
  let r := (2 : ℤ)^n - y
  have hr : d < r := by unfold r; omega
  obtain ⟨m, hm, hx⟩ := h2 d r hd hr (n + 1)
  apply hx
  apply h1 d r hd hr n (by unfold r; omega) _ m hm
  simpa [r] using hb

/-- All births on the line lie in two short intervals, including on the leading edge. -/
lemma near_tip (h1 : H1) (h2 : H2) (n : ℕ) (d x y : ℤ)
    (hb : (x, y) ∈ gen (2^n) \ gen (2^n - 1)) (hx : x + d = 2 * (2 : ℤ)^n) :
    y ∈ Icc ((2 : ℤ)^n - d) (2^n + d) ∪ Icc (-(2 : ℤ)^n - d) (-(2 : ℤ)^n + d) := by
  rw [mem_union, mem_Icc, mem_Icc]
  have hm := (mem_sdiff.mp hb).1
  have hs := speed (2^n) _ hm
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hs
  have he : x = 2 * (2 : ℤ)^n - d := by omega
  subst x
  by_cases hd : d = 0
  · subst d
    rw [sub_zero] at hm
    have := leading n y hm
    omega
  have pos : 0 < d := by omega
  have hn : 0 < (2 : ℕ)^n := by positivity
  have hy : y ≠ 0 := by
    have heq : 2^n = (2^n - 1) + 1 := by omega
    apply (off_lines (t := 2^n - 1) (c := (2 * (2 : ℤ)^n - d, y)) ?_).1
    rwa [← heq]
  rcases lt_or_gt_of_ne hy with neg | posy
  · have ref : (2 * (2 : ℤ)^n - d, -y) ∈ gen (2^n) \ gen (2^n - 1) := by
      rw [mem_sdiff, gen_ny, gen_ny]
      exact mem_sdiff.mp hb
    have := low h1 h2 n d (-y) pos (by omega) ref
    omega
  · have := low h1 h2 n d y pos posy hb
    omega

/-- A uniform bound, with no choice of subsequence. -/
lemma column_bound (h1 : H1) (h2 : H2) (n : ℕ) (d : ℤ) :
    ((gen (2^n) \ gen (2^n - 1)).filter
      (fun p => p.1 + d = 2 * (2 : ℤ)^n)).card ≤ 4 * d.toNat + 2 := by
  let S := Icc ((2 : ℤ)^n - d) (2^n + d)
  let T := Icc (-(2 : ℤ)^n - d) (-(2 : ℤ)^n + d)
  let line (y : ℤ) := (2 * (2 : ℤ)^n - d, y)
  have hs : ((gen (2^n) \ gen (2^n - 1)).filter
      (fun p => p.1 + d = 2 * (2 : ℤ)^n)) ⊆ (S ∪ T).image line := by
    rintro ⟨x, y⟩ h
    obtain ⟨hb, hx⟩ := mem_filter.mp h
    dsimp at hx
    exact mem_image.mpr ⟨y, near_tip h1 h2 n d x y hb hx,
      Prod.ext (by dsimp [line]; omega) rfl⟩
  refine (card_le_card hs).trans (card_image_le.trans ((card_union_le S T).trans ?_))
  dsimp [S, T]
  rw [Int.card_Icc, Int.card_Icc]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 d C N
  let n := N + C * (4 * d.toNat + 2)
  refine ⟨n, by unfold n; omega, ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left C (column_bound h1 h2 n d))
    (lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_two_pow_self : n < 2^n))

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2

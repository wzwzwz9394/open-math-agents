import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @remuonageru

open Finset

-- Evaluate before reduction. In ZMod p the sign base is -1 and the shift by p disappears.
private def accum (p b n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => accum p b n k + (p - 1)^k * (2 * k + b)^n

private lemma cast_accum {p : ℕ} (hp : 1 ≤ p) (b n k : ℕ) :
    (accum p b n k : ZMod p) =
      ∑ j ∈ range k, (-1 : ZMod p)^j * (2 * (j : ZMod p) + b)^n := by
  induction k with
  | zero => simp [accum]
  | succ k ih =>
    rw [accum, sum_range_succ, Nat.cast_add, ih]
    simp [Nat.cast_sub hp]

private lemma vanish {p : ℕ} (hp : 1 ≤ p) (b n : ℕ)
    (h : p ∣ (∑ j ∈ range p, (-1 : ZMod (p^2))^j *
      (2 * (j : ZMod (p^2)) + b - p)^n).val) :
    accum p b n p % p = 0 := by
  have : NeZero p := ⟨by omega⟩
  let φ := ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self p (by decide)) (ZMod p)
  have eq (x : ZMod (p^2)) : φ x = (x.val : ZMod p) := by
    calc
      φ x = φ (x.val : ZMod (p^2)) := by rw [ZMod.natCast_zmod_val]
      _ = _ := map_natCast φ x.val
  apply Nat.mod_eq_zero_of_dvd
  rw [← ZMod.natCast_eq_zero_iff, cast_accum hp]
  rw [← ZMod.natCast_eq_zero_iff, ← eq] at h
  simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_sub,
    map_add, map_natCast, map_ofNat, ZMod.natCast_self, sub_zero] using h

private def test (p : ℕ) : Prop :=
  ∀ a : Fin p, 2 ≤ a.val → a.val % 2 = 0 →
    accum p 1 a.val p % p = 0 → accum p 0 (a.val + 1) p % p ≠ 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem tested (p : ℕ) (h : p.Prime) (hl : 47 ≤ p) (hu : p < 101) : test p := by
  have primes : ∀ i : Fin 101, 47 ≤ i.val → i.val.Prime →
      i.val = 47 ∨ i.val = 53 ∨ i.val = 59 ∨ i.val = 61 ∨ i.val = 67 ∨ i.val = 71 ∨ i.val = 73 ∨ i.val = 79 ∨ i.val = 83 ∨ i.val = 89 ∨ i.val = 97 := by decide +kernel
  have cases : p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 :=
    primes ⟨p, hu⟩ hl h
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold test <;> decide +kernel

theorem OMA.solution : OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1.H1 := by
  intro p hp hl hu a ha ha' he hx hy
  exact ((tested p hp hl hu) ⟨a, by omega⟩ ha (Nat.even_iff.mp he)
    (vanish (p := p) (by omega) 1 a hx) (vanish (p := p) (by omega) 0 (a+1) hy)).elim

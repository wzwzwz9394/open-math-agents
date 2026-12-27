import OMAReductions.R_mo_185469_R1
import Mathlib

-- Credit: @Qwert-ly
-- Reduction target: https://lefttosolve.com/p/mo-185469.R1.H2

namespace OMA.R_mo_185469_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℤ, 500 < |m| → (m % 9 = 0 ∨ m % 9 = 4 ∨ m % 9 = 5) →
    (¬ ∃ y : ℤ, m ^ 2 + 4 = 5 * y ^ 2) →
    (∀ t : ℤ, t ^ 3 + 3 * t ≠ m) →
    ∃ (z : ℤ) (L : List ℕ),
      (∀ n ∈ L, (Nat.Prime n ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p * q) ∧
        ∃ a b : ℤ, (n : ℤ) = a ^ 2 + a * b + 4 * b ^ 2) ∧
      ((m - z ^ 3 - 3 * z = 9 * (L.prod : ℤ)) ∨
       ((m - z ^ 3 - 3 * z) % 3 = 1 ∧ m - z ^ 3 - 3 * z = (L.prod : ℤ) ∧
        (∃ n ∈ L, ∃ a b : ℤ, (n : ℤ) = a ^ 2 + a * b + 4 * b ^ 2 ∧ b % 3 ≠ 0)))

def H2 : Prop :=
  ∀ m : ℤ, 500 < |m| → m % 9 ≠ 0 → m % 9 ≠ 4 → m % 9 ≠ 5 →
    (¬ ∃ y : ℤ, m ^ 2 + 4 = 5 * y ^ 2) →
    (∀ t : ℤ, t ^ 3 + 3 * t ≠ m) →
    ∃ (t s : ℤ) (L : List ℕ),
      (-1 ≤ s ∧ s ≤ 1 ∧ (m - s ^ 3 - 3 * s) % 3 = 1) ∧
      (∀ n ∈ L, (Nat.Prime n ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p * q) ∧
        ∃ a b : ℤ, (n : ℤ) = a ^ 2 + a * b + 4 * b ^ 2) ∧
      m - (3 * t + s) ^ 3 - 3 * (3 * t + s) = (L.prod : ℤ) ∧
      (∃ n ∈ L, ∃ a b : ℤ, (n : ℤ) = a ^ 2 + a * b + 4 * b ^ 2 ∧ b % 3 ≠ 0)

section Helpers

open OMA.S_mo_185469

private inductive CertEntry where
  | rep (x y z : ℤ)
  | pell (y : ℤ)
  | cub (t : ℤ)

private def checkEntry (m : ℤ) : CertEntry → Bool
  | .rep x y z => 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2 + z ^ 3 + 3 * z == m
  | .pell y => m ^ 2 + 4 == 5 * y ^ 2
  | .cub t => t ^ 3 + 3 * t == m

private def checkCertList : ℤ → List CertEntry → Bool
  | _, [] => true
  | m, e :: es => checkEntry m e && checkCertList (m + 1) es

private lemma checkCertList_sound (lo : ℤ) (L : List CertEntry)
    (h : checkCertList lo L = true) (m : ℤ) (hlo : lo ≤ m) (hhi : m < lo + L.length)
    (hpell : ¬ ∃ y : ℤ, m ^ 2 + 4 = 5 * y ^ 2)
    (hcub : ∀ t : ℤ, t ^ 3 + 3 * t ≠ m) : ∃ x y z : ℤ, f x y z = m := by
  induction L generalizing lo with
  | nil => simp at hhi; omega
  | cons e es ih =>
    rw [checkCertList, Bool.and_eq_true] at h
    by_cases he : lo = m
    · subst lo
      have hh := h.1
      cases e with
      | rep x y z => exact ⟨x, y, z, by simpa [checkEntry, f] using hh⟩
      | pell y => exact (hpell ⟨y, by simpa [checkEntry] using hh⟩).elim
      | cub t => exact (hcub t (by simpa [checkEntry] using hh)).elim
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hhi
      apply ih (lo + 1) h.2 <;> omega

private def chunk0 : List CertEntry :=
  [.rep 3 0 (-8), .rep 8 7 (-11), .rep (-31) 3 (-16), .rep (-4) 25 (-18), .rep (-2) 2 (-8),
   .rep 12 7 (-12), .rep 55 32 (-30), .rep (-26) 19 (-17), .rep 7 12 (-13), .rep (-8) 3 (-9),
   .rep 1 2 (-8), .rep 40 15 (-22), .rep 47 0 (-21), .rep (-22) 11 (-14), .rep (-11) 5 (-10),
   .rep 2 5 (-9), .rep (-29) 27 (-20), .rep (-88) 21 (-31), .rep 3 1 (-8), .rep (-12) 1 (-10),
   .rep 20 2 (-13), .rep 4 11 (-12), .rep (-7) 10 (-11), .rep 6 3 (-9), .rep 25 4 (-15),
   .rep (-4) 1 (-8), .rep (-1) 8 (-10), .rep 6 21 (-17), .rep 4 0 (-8), .rep (-68) 33 (-28),
   .rep 17 2 (-12), .rep (-22) 29 (-20), .rep 18 0 (-12), .rep 8 1 (-9), .rep (-11) 30 (-20),
   .rep (-34) 21 (-19), .rep 15 0 (-11), .rep 4 9 (-11), .rep (-19) 10 (-13), .rep (-4) 55 (-30),
   .rep (-4) 2 (-8), .rep 10 3 (-10), .rep 7 10 (-12), .rep (-2) 3 (-8), .rep (-41) 11 (-19),
   .rep 0 3 (-8), .rep 12 0 (-10), .rep 26 7 (-16), .rep 5 4 (-9), .rep 4 1 (-8),
   .rep (-9) 1 (-9), .rep (-22) 15 (-15), .rep (-11) 9 (-11), .rep (-20) 9 (-13), .rep 3 2 (-8),
   .rep 18 5 (-13), .rep 11 2 (-10), .rep (-16) 9 (-12), .rep (-5) 1 (-8), .rep 4 7 (-10),
   .rep (-7) 5 (-9), .rep 20 15 (-17), .rep 29 3 (-16), .rep (-16) 25 (-18), .rep 5 0 (-8),
   .rep 16 7 (-13), .rep 13 14 (-15), .rep (-14) 7 (-11), .rep 9 0 (-9), .rep (-28) 7 (-15),
   .rep (-5) 2 (-8), .rep 8 5 (-10), .rep (-13) 11 (-12), .rep (-4) 3 (-8), .rep 1 8 (-10),
   .rep 50 13 (-24), .rep 7 8 (-11), .rep (-8) 21 (-16), .rep (-5) 6 (-9), .rep 2 3 (-8),
   .rep (-11) 6 (-10), .rep (-66) 1 (-26), .rep 27 6 (-16), .rep (-22) 3 (-13), .rep 8 2 (-9),
   .rep (-4) 23 (-17), .rep 15 5 (-12), .rep (-46) 73 (-36), .rep 5 1 (-8), .rep (-32) 41 (-25),
   .rep 1 6 (-9), .rep 12 1 (-10), .rep (-31) 9 (-16), .rep 4 5 (-9), .rep 175 4 (-50),
   .rep 18 1 (-12), .rep 16 4 (-12), .rep (-16) 3 (-11), .rep (-41) 2 (-19), .rep (-6) 1 (-8)]

private def chunk1 : List CertEntry :=
  [.rep (-5) 3 (-8), .rep (-10) 7 (-10), .rep (-19) 2 (-12), .rep 68 53 (-38), .rep 9 1 (-9),
   .rep (-8) 5 (-9), .rep (-7) 30 (-20), .rep 22 11 (-16), .rep 6 0 (-8), .rep 4 51 (-29),
   .rep (-13) 3 (-10), .rep (-26) 31 (-21), .rep 13 4 (-11), .rep 40 1 (-19), .rep 80 4 (-30),
   .rep (-14) 23 (-17), .rep (-13) 1 (-10), .rep 12 5 (-11), .rep 23 3 (-14), .rep (-58) 27 (-25),
   .rep (-10) 2 (-9), .rep (-16) 1 (-11), .rep 50 2 (-22), .rep (-10) 1 (-9), .rep 1 4 (-8),
   .rep 20 3 (-13), .rep 17 3 (-12), .rep 14 3 (-11), .rep (-22) 6 (-13), .rep (-8) 19 (-15),
   .rep 5 2 (-8), .rep 6 17 (-15), .rep (-19) 1 (-12), .rep (-148) 7 (-44), .rep 11 3 (-10),
   .rep 6 1 (-8), .cub (-7), .rep 28 5 (-16), .rep (-7) 6 (-9), .rep (-34) 25 (-20),
   .rep 1 0 (-7), .rep (-28) 1 (-15), .rep 11 6 (-11), .rep (-22) 1 (-13), .rep 10 0 (-9),
   .rep 0 1 (-7), .rep (-1) 1 (-7), .rep (-14) 11 (-12), .rep (-7) 1 (-8), .rep (-76) 11 (-28),
   .rep (-38) 10 (-18), .rep 158 7 (-47), .rep 2 0 (-7), .rep 8 3 (-9), .rep (-7) 2 (-8),
   .rep (-2) 1 (-7), .rep (-19) 17 (-15), .rep (-4) 11 (-11), .rep 9 2 (-9), .rep (-2) 7 (-9),
   .rep 7 0 (-8), .rep (-2) 9 (-10), .rep 15 2 (-11), .rep 6 13 (-13), .rep (-11) 7 (-10),
   .rep (-4) 7 (-9), .rep (-17) 30 (-20), .rep 2 1 (-7), .rep 7 4 (-9), .rep (-32) 71 (-35),
   .rep (-1) 2 (-7), .rep 6 9 (-11), .rep 3 0 (-7), .rep (-4) 15 (-13), .rep 34 6 (-18),
   .rep (-2) 5 (-8), .rep (-2) 2 (-7), .rep (-50) 93 (-42), .rep (-7) 3 (-8), .rep (-22) 7 (-13),
   .rep 6 2 (-8), .rep 6 7 (-10), .rep 1 2 (-7), .rep 10 1 (-9), .rep 44 0 (-20),
   .rep 0 7 (-9), .rep (-23) 15 (-15), .rep 10 7 (-11), .rep (-76) 10 (-28), .rep 0 5 (-8),
   .rep 3 1 (-7), .rep 2 41 (-25), .rep (-49) 7 (-21), .rep (-4) 5 (-8), .rep 13 1 (-10),
   .rep (-2) 13 (-12), .rep (-16) 6 (-11), .rep (-4) 1 (-7), .rep (-11) 2 (-9), .rep 0 9 (-10)]

private def chunk2 : List CertEntry :=
  [.rep 4 0 (-7), .rep (-8) 13 (-12), .rep (-35) 3 (-17), .rep 6 5 (-9), .rep (-11) 1 (-9),
   .rep (-8) 1 (-8), .rep (-14) 2 (-10), .rep 30 7 (-17), .rep (-8) 2 (-8), .rep (-14) 3 (-10),
   .rep (-11) 3 (-9), .rep 10 27 (-20), .rep (-4) 2 (-7), .rep 56 5 (-24), .rep (-5) 5 (-8),
   .rep (-2) 3 (-7), .rep 28 0 (-15), .rep 0 3 (-7), .rep 19 5 (-13), .rep (-10) 5 (-9),
   .rep 8 0 (-8), .rep 4 1 (-7), .rep (-19) 7 (-12), .rep 118 151 (-68), .rep (-14) 14 (-13),
   .rep 0 11 (-11), .rep 3 2 (-7), .rep (-14) 21 (-16), .rep 11 0 (-9), .rep (-8) 3 (-8),
   .rep (-5) 1 (-7), .rep (-2) 19 (-15), .rep 14 4 (-11), .rep (-32) 23 (-19), .rep (-7) 7 (-9),
   .rep 2 5 (-8), .rep 5 0 (-7), .rep (-20) 3 (-12), .rep 7 2 (-8), .rep (-8) 9 (-10),
   .rep 10 2 (-9), .rep (-182) 39 (-50), .rep (-5) 2 (-7), .rep 6 3 (-8), .rep (-43) 17 (-20),
   .rep (-4) 3 (-7), .rep 19 1 (-12), .rep (-8) 45 (-26), .rep 20 4 (-13), .rep 16 13 (-15),
   .rep (-17) 1 (-11), .rep 2 3 (-7), .rep 15 3 (-11), .rep 8 1 (-8), .rep 14 0 (-10),
   .rep 14 7 (-12), .rep 38 10 (-20), .rep 0 13 (-12), .rep 5 6 (-9), .rep 98 11 (-35),
   .rep 5 1 (-7), .rep (-20) 5 (-12), .rep (-17) 5 (-11), .rep (-38) 49 (-28), .rep (-29) 3 (-15),
   .rep (-16) 7 (-11), .cub (-6), .rep (-10) 13 (-12), .rep 5 4 (-8), .rep (-14) 5 (-10),
   .rep 1 0 (-6), .rep (-6) 1 (-7), .rep (-5) 3 (-7), .rep (-8) 7 (-9), .rep (-1) 6 (-8),
   .rep 0 1 (-6), .rep (-1) 1 (-6), .rep (-196) 219 (-77), .rep (-23) 2 (-13), .rep 12 13 (-14),
   .rep 6 0 (-7), .rep (-64) 7 (-25), .rep 2 0 (-6), .rep (-50) 49 (-29), .rep (-12) 2 (-9),
   .rep (-2) 1 (-6), .rep 5 10 (-11), .rep (-22) 19 (-16), .rep 9 0 (-8), .rep 0 15 (-13),
   .rep (-23) 6 (-13), .rep (-26) 13 (-15), .rep 17 0 (-11), .rep (-12) 1 (-9), .rep (-25) 14 (-15),
   .rep (-10) 11 (-11), .rep 1 4 (-7), .rep 2 1 (-6), .rep (-5) 6 (-8), .rep (-22) 27 (-19)]

private def chunk3 : List CertEntry :=
  [.rep (-1) 2 (-6), .pell 89, .rep 3 0 (-6), .rep 32 9 (-18), .rep 8 2 (-8),
   .rep 14 1 (-10), .rep (-2) 2 (-6), .rep 6 1 (-7), .rep 41 0 (-19), .rep 28 1 (-15),
   .rep 1 6 (-8), .rep (-20) 35 (-22), .rep 1 2 (-6), .rep 4 5 (-8), .rep (-13) 7 (-10),
   .rep 10 3 (-9), .rep (-15) 2 (-10), .rep 4 3 (-7), .rep 29 12 (-18), .rep 110 115 (-59),
   .rep 3 1 (-6), .rep (-16) 11 (-12), .rep (-13) 10 (-11), .rep 2 27 (-19), .rep 9 1 (-8),
   .rep (-8) 5 (-8), .rep (-7) 2 (-7), .rep (-4) 1 (-6), .rep (-19) 15 (-14), .rep (-10) 9 (-10),
   .rep 4 0 (-6), .rep (-106) 9 (-35), .rep 7 0 (-7), .rep 4 7 (-9), .rep (-15) 1 (-10),
   .rep 8 7 (-10), .rep 20 0 (-12), .rep 8 9 (-11), .rep (-23) 7 (-13), .rep 22 9 (-15),
   .rep (-10) 2 (-8), .rep (-16) 21 (-16), .rep (-4) 2 (-6), .rep (-10) 1 (-8), .rep 13 3 (-10),
   .rep (-2) 3 (-6), .rep (-11) 11 (-11), .rep 0 3 (-6), .rep 1 8 (-9), .rep (-26) 1 (-14),
   .rep (-7) 3 (-7), .rep 4 1 (-6), .rep 6 2 (-7), .rep 8 13 (-13), .rep (-11) 6 (-9),
   .rep (-10) 3 (-8), .rep 3 2 (-6), .rep (-20) 7 (-12), .rep (-7) 6 (-8), .rep 10 25 (-19),
   .cub (-5), .rep 0 5 (-7), .rep 7 1 (-7), .rep 28 13 (-18), .rep 1 0 (-5),
   .rep (-4) 5 (-7), .rep 5 0 (-6), .rep 14 19 (-17), .rep 22 2 (-13), .rep 0 1 (-5),
   .rep (-1) 1 (-5), .rep 4 9 (-10), .rep (-5) 2 (-6), .rep 8 3 (-8), .rep 14 2 (-10),
   .rep (-4) 3 (-6), .rep 2 0 (-5), .rep (-8) 1 (-7), .rep 9 2 (-8), .rep (-2) 1 (-5),
   .rep (-8) 2 (-7), .rep 2 3 (-6), .rep 23 14 (-17), .rep 30 29 (-24), .rep (-13) 3 (-9),
   .rep (-4) 7 (-8), .rep (-5) 5 (-7), .rep (-18) 1 (-11), .rep 7 4 (-8), .rep 20 5 (-13),
   .rep 5 1 (-6), .rep 2 1 (-5), .rep 8 0 (-7), .rep 34 7 (-18), .rep (-1) 2 (-5),
   .rep 2 15 (-13), .rep 3 0 (-5), .rep (-62) 29 (-26), .rep (-29) 25 (-19), .rep 26 5 (-15)]

private def chunk4 : List CertEntry :=
  [.rep (-2) 2 (-5), .rep (-6) 1 (-6), .rep (-5) 3 (-6), .rep 10 1 (-8), .rep 1 10 (-10),
   .rep 0 7 (-8), .rep 1 2 (-5), .rep 2 5 (-7), .rep 11 3 (-9), .rep 64 21 (-29),
   .rep 6 0 (-6), .rep (-34) 29 (-21), .rep 29 9 (-17), .rep 20 21 (-19), .rep 3 1 (-5),
   .rep 6 3 (-7), .rep 52 16 (-25), .rep (-16) 33 (-21), .rep (-11) 2 (-8), .rep 34 11 (-19),
   .rep 13 0 (-9), .rep (-4) 1 (-5), .rep 31 2 (-16), .rep 6 5 (-8), .pell 34,
   .rep 8 1 (-7), .rep 1 4 (-6), .rep (-28) 45 (-26), .rep 1 0 (-4), .rep (-4) 9 (-9),
   .rep (-11) 3 (-8), .rep (-16) 3 (-10), .rep 5 2 (-6), .rep 0 1 (-4), .rep (-1) 1 (-4),
   .rep (-2) 9 (-9), .rep (-4) 2 (-5), .rep 6 1 (-6), .rep (-11) 7 (-9), .rep (-2) 3 (-5),
   .rep 2 0 (-4), .rep 0 3 (-5), .rep (-9) 1 (-7), .rep (-2) 1 (-4), .rep 29 0 (-15),
   .rep 4 1 (-5), .rep (-1) 6 (-7), .rep 4 3 (-6), .rep 11 0 (-8), .rep 16 9 (-13),
   .rep 3 2 (-5), .rep 12 5 (-10), .rep (-7) 5 (-7), .rep (-154) 113 (-54), .rep (-5) 1 (-5),
   .rep 2 1 (-4), .rep (-7) 2 (-6), .rep (-16) 9 (-11), .rep (-1) 2 (-4), .rep 2 19 (-15),
   .rep 3 0 (-4), .rep 14 3 (-10), .rep 7 0 (-6), .rep 2 7 (-8), .cub (-3),
   .rep 10 23 (-18), .rep (-5) 2 (-5), .rep 2 21 (-16), .rep 1 0 (-3), .rep (-4) 3 (-5),
   .rep 1 2 (-4), .pell 13, .rep (-13) 11 (-11), .rep 0 1 (-3), .rep (-1) 1 (-3),
   .rep 2 3 (-5), .rep 8 2 (-7), .rep (-2) 5 (-6), .rep 3 1 (-4), .rep (-16) 5 (-10),
   .rep 2 0 (-3), .rep 14 41 (-26), .rep 6 2 (-6), .rep (-2) 1 (-3), .rep 5 1 (-5),
   .rep (-4) 1 (-4), .cub (-2), .rep 18 15 (-16), .rep 4 0 (-4), .pell 5,
   .rep 1 0 (-2), .rep 0 5 (-6), .rep 7 1 (-6), .rep (-8) 7 (-8), .rep 16 0 (-10),
   .rep 0 1 (-2), .pell 2, .rep (-8) 5 (-7), .rep (-1) 2 (-3), .pell 1]

private def chunk5 : List CertEntry :=
  [.cub 0, .pell 1, .rep 2 0 (-2), .rep (-2) 3 (-4), .pell 2,
   .rep 0 1 (-1), .rep (-1) 1 (-1), .rep (-8) 1 (-6), .rep 1 0 1, .rep 0 1 0,
   .rep (-1) 1 0, .pell 5, .rep 2 0 (-1), .rep 0 1 1, .cub 2,
   .rep (-2) 1 (-1), .rep 2 0 0, .rep 2 1 (-2), .rep 1 0 2, .rep (-2) 1 0,
   .rep 2 0 1, .rep 10 7 (-10), .rep 3 0 (-2), .rep (-2) 1 1, .rep (-1) 1 2,
   .rep (-4) 1 (-3), .rep (-2) 2 (-2), .rep 2 1 (-1), .rep 4 0 (-3), .pell 13,
   .rep (-1) 2 (-1), .rep 2 1 0, .rep 3 0 (-1), .rep (-2) 1 2, .rep (-1) 2 0,
   .rep 2 1 1, .cub 3, .rep 2 5 (-6), .rep (-1) 2 1, .rep 2 3 (-4),
   .rep (-2) 2 0, .rep 4 3 (-5), .rep 1 2 (-1), .rep (-2) 3 (-3), .rep (-2) 2 1,
   .rep 2 1 2, .rep 1 2 0, .rep (-4) 1 (-2), .rep (-1) 2 2, .rep 4 1 (-3),
   .rep 1 2 1, .rep (-2) 7 (-7), .rep 2 0 3, .rep 4 7 (-8), .rep 3 1 0,
   .rep (-2) 1 3, .rep 7 0 (-5), .rep (-4) 1 (-1), .rep 3 1 1, .rep (-6) 1 (-4),
   .rep 4 0 (-1), .rep (-4) 1 0, .rep (-4) 2 (-2), .rep (-22) 11 (-13), .rep 4 0 0,
   .rep (-4) 1 1, .rep 14 4 (-10), .rep 0 3 (-2), .rep 4 0 1, .rep 16 133 (-55),
   .rep (-1) 2 3, .rep 4 1 (-2), .rep (-4) 2 (-1), .rep (-4) 3 (-3), .rep (-7) 3 (-5),
   .rep (-2) 3 (-1), .pell 34, .rep 0 3 (-1), .rep 4 0 2, .rep (-2) 3 0,
   .rep (-4) 2 1, .rep 0 3 0, .rep 1 2 3, .rep (-2) 3 1, .rep 1 4 (-4),
   .rep 4 1 0, .rep 3 2 (-1), .rep (-110) 43 (-37), .rep 5 1 (-3), .rep 4 1 1,
   .rep 3 2 0, .rep 10 17 (-15), .rep (-5) 2 (-2), .rep (-2) 3 2, .rep (-5) 1 0,
   .rep 0 3 2, .rep 5 0 (-1), .rep (-4) 1 3, .rep (-5) 1 1, .rep 4 1 2]

private def chunk6 : List CertEntry :=
  [.rep 5 0 0, .rep 2 3 (-2), .rep (-5) 2 (-1), .rep (-10) 9 (-9), .rep 5 0 1,
   .rep (-4) 3 (-1), .rep (-5) 2 0, .rep 2 1 4, .rep (-5) 1 2, .rep (-4) 3 0,
   .rep (-5) 2 1, .rep 2 3 (-1), .rep (-4) 2 3, .rep (-4) 3 1, .rep 5 0 2,
   .rep 2 3 0, .rep (-2) 2 4, .rep 0 3 3, .rep 13 3 (-9), .rep 2 3 1,
   .rep 5 1 (-1), .rep (-6) 1 (-2), .rep (-5) 3 (-2), .rep (-4) 3 2, .rep 5 1 0,
   .rep (-8) 3 (-5), .rep 3 2 3, .rep (-8) 5 (-6), .rep 5 1 1, .rep 2 3 2,
   .rep 6 0 (-2), .rep (-6) 1 (-1), .rep (-5) 3 (-1), .rep (-296) 55 (-69), .rep 7 2 (-5),
   .rep (-6) 1 0, .rep (-5) 3 0, .rep (-4) 1 4, .rep 5 1 2, .rep (-6) 1 1,
   .cub 5, .rep 2 11 (-10), .rep (-5) 2 3, .rep 170 39 (-53), .rep 6 0 0,
   .rep (-4) 3 3, .rep 1 4 (-2), .rep 28 25 (-22), .rep 6 0 1, .rep (-6) 1 2,
   .rep (-5) 3 2, .rep 2 3 3, .rep 5 2 (-2), .rep (-4) 5 (-4), .rep (-7) 2 (-3),
   .rep (-2) 3 4, .rep 1 4 (-1), .rep 6 1 (-2), .rep 6 0 2, .rep (-2) 1 5,
   .rep 1 4 0, .rep 4 1 4, .rep 5 2 (-1), .rep (-40) 9 (-18), .rep 1 4 1,
   .rep (-8) 1 (-4), .rep 5 2 0, .rep 6 1 (-1), .rep (-8) 2 (-4), .rep 74 15 (-30),
   .rep 5 2 1, .rep 6 1 0, .rep (-5) 3 3, .rep 16 33 (-23), .rep 1 4 2,
   .rep 6 1 1, .rep (-7) 2 (-2), .rep 4 3 (-1), .rep (-7) 3 (-3), .rep (-28) 3 (-14),
   .rep (-7) 1 (-1), .rep 4 3 0, .rep 7 0 (-2), .rep (-10) 29 (-19), .rep (-7) 1 0,
   .rep 4 3 1, .rep (-7) 2 (-1), .rep (-4) 7 (-6), .rep (-7) 1 1, .rep 0 5 (-3),
   .rep (-7) 2 0, .rep 2 3 4, .rep 7 0 (-1), .rep (-4) 5 (-3), .rep (-7) 2 1,
   .rep 4 3 2, .rep 7 0 0, .rep (-2) 5 (-2), .rep (-7) 1 2, .pell 89]

private def chunk7 : List CertEntry :=
  [.rep 7 0 1, .rep (-4) 1 5, .rep 6 2 (-2), .rep 6 3 (-4), .rep (-7) 2 2,
   .rep (-8) 1 (-3), .rep 1 6 (-5), .rep (-2) 5 (-1), .rep (-8) 2 (-3), .rep 4 5 (-5),
   .rep (-7) 3 (-1), .rep (-2) 5 0, .rep 6 2 (-1), .rep 8 1 (-4), .rep (-7) 3 0,
   .rep (-2) 5 1, .rep 6 2 0, .rep 4 3 3, .rep (-7) 3 1, .rep (-2) 3 5,
   .rep 6 2 1, .rep 0 5 (-1), .rep 7 1 (-1), .rep (-122) 41 (-39), .rep 11 4 (-8),
   .rep 0 5 0, .rep 7 1 0, .rep (-8) 1 (-2), .rep (-7) 3 2, .rep (-4) 5 0,
   .rep 7 1 1, .rep (-82) 37 (-31), .rep 7 0 3, .rep (-4) 5 1, .cub 6,
   .rep 2 5 (-3), .rep (-5) 5 (-2), .rep (-8) 1 (-1), .rep 7 2 (-3), .rep 0 5 2,
   .rep (-8) 2 (-1), .rep (-8) 1 0, .rep 8 0 (-2), .rep (-4) 5 2, .rep (-8) 2 0,
   .rep (-8) 1 1, .rep (-5) 5 (-1), .rep (-2) 5 3, .rep (-8) 2 1, .rep (-4) 3 5,
   .rep (-5) 5 0, .rep (-8) 3 (-2), .rep 8 0 (-1), .rep 8 1 (-3), .rep (-5) 5 1,
   .rep (-8) 1 2, .rep 8 0 0, .rep 2 5 (-2), .rep (-8) 2 2, .rep 190 115 (-69),
   .rep 8 0 1, .rep (-8) 3 (-1), .rep 7 1 3, .rep (-14) 5 (-8), .rep (-5) 5 2,
   .rep (-8) 3 0, .rep (-7) 2 4, .rep 2 5 (-1), .rep 5 4 (-3), .rep (-8) 3 1,
   .rep 7 2 (-1), .rep 2 5 0, .rep 7 0 4, .rep 4 5 (-4), .rep 7 2 0,
   .rep 2 5 1, .rep (-5) 3 5, .rep (-8) 1 3, .rep 7 2 1, .rep 6 3 0,
   .rep (-8) 2 3, .rep (-4) 7 (-5), .rep (-13) 1 (-7), .rep 6 3 1, .rep 9 1 (-4),
   .rep 8 1 (-1), .rep (-5) 5 3, .rep (-2) 5 4, .rep 7 2 2, .rep 8 1 0,
   .rep 5 4 (-2), .rep (-16) 9 (-10), .rep (-9) 1 (-2), .rep 8 1 1, .rep 11 8 (-10),
   .rep (-8) 7 (-6), .rep (-1) 6 (-2), .rep 12 11 (-12), .rep (-5) 6 (-3), .rep 10 1 (-5)]

private def chunk8 : List CertEntry :=
  [.rep 5 4 (-1), .rep (-8) 3 3, .rep (-9) 1 (-1), .rep 8 1 2, .rep 5 4 0,
   .rep (-4) 5 4, .rep (-9) 1 0, .rep 2 5 3, .rep 5 4 1, .rep 40 5 (-19),
   .rep (-1) 6 0, .rep 6 1 5, .rep (-7) 5 (-1), .rep 4 5 (-3), .rep (-1) 6 1,
   .rep 6 3 3, .rep (-7) 5 0, .rep (-8) 1 4, .rep 5 4 2, .rep 6 5 (-5),
   .rep (-7) 5 1, .rep 4 3 5, .rep (-1) 8 (-6), .rep (-10) 9 (-8), .rep 9 0 0,
   .rep 8 1 3, .rep 8 2 (-2), .rep (-2) 9 (-7), .rep 9 0 1, .rep 8 7 (-8),
   .rep (-5) 6 (-1), .rep 22 11 (-15), .rep 1 6 (-2), .rep 8 3 (-4), .rep (-5) 6 0,
   .rep 4 5 (-2), .rep 8 2 (-1), .rep 10 3 (-6), .rep (-5) 6 1, .rep (-2) 7 (-4),
   .rep 8 2 0, .rep (-8) 3 4, .rep 1 6 (-1), .rep (-10) 1 (-3), .rep 8 2 1,
   .rep 4 5 (-1), .rep 1 6 0, .rep (-8) 5 (-2), .rep (-5) 6 2, .rep 4 5 0,
   .rep 1 6 1, .rep (-2) 5 5, .rep (-7) 5 3, .rep 4 5 1, .rep 8 2 2,
   .rep (-10) 3 (-3), .rep 9 1 (-1), .rep (-8) 5 (-1), .rep (-7) 6 (-3), .rep 2 7 (-5),
   .rep 9 1 0, .rep (-8) 5 0, .rep (-10) 2 (-2), .rep 4 5 2, .cub 7,
   .rep (-8) 5 1, .rep 7 1 5, .rep 8 5 (-6), .rep 1 0 7, .rep (-4) 5 5,
   .rep (-5) 6 3, .rep (-34) 27 (-20), .rep (-10) 2 (-1), .rep 8 3 (-3), .rep 9 1 2,
   .rep (-10) 1 (-1), .rep (-10) 2 0, .rep (-10) 3 (-2), .rep 9 2 (-3), .rep (-10) 1 0,
   .rep (-10) 2 1, .rep (-8) 1 5, .rep 1 6 3, .rep (-10) 1 1, .rep (-11) 1 (-4),
   .rep 4 5 3, .rep 10 0 (-2), .rep (-10) 3 (-1), .rep 7 4 (-3), .rep (-8) 7 (-5),
   .rep (-7) 6 (-1), .rep (-10) 3 0, .rep (-7) 5 4, .rep (-10) 1 2, .rep (-7) 6 0,
   .rep (-10) 3 1, .rep 10 0 (-1), .rep (-8) 5 3, .rep (-7) 6 1, .rep (-10) 5 (-4)]

private def chunk9 : List CertEntry :=
  [.rep 10 0 0, .rep (-2) 7 (-2), .rep (-13) 6 (-7), .rep 10 1 (-3), .rep 10 0 1,
   .rep 8 3 (-1), .rep (-13) 3 (-6), .rep (-4) 7 (-2), .rep (-7) 6 2, .rep 8 3 0,
   .rep 9 2 (-1), .rep (-2) 7 (-1), .rep (-10) 2 3, .rep 8 3 1, .rep 9 2 0,
   .rep (-2) 7 0, .rep 8 2 4, .rep (-4) 7 (-1), .rep 9 2 1, .rep (-2) 7 1,
   .rep 7 4 (-1), .rep (-4) 7 0, .rep (-8) 6 (-2), .rep 8 3 2, .rep 7 4 0,
   .rep (-4) 7 1, .rep 13 2 (-7), .rep 0 7 (-2), .rep 7 4 1, .rep (-2) 7 2,
   .rep (-7) 6 3, .rep 10 3 (-5), .rep (-8) 6 (-1), .rep 20 59 (-33), .rep (-47) 3 (-20),
   .rep 10 1 (-1), .rep (-8) 6 0, .rep 0 7 (-1), .rep 7 4 2, .rep 10 1 0,
   .rep (-8) 6 1, .rep 0 7 0, .rep 13 0 (-6), .rep 10 1 1, .rep 5 4 5,
   .rep 0 7 1, .rep (-11) 1 (-2), .rep (-34) 11 (-16), .rep 11 0 (-3), .rep 4 7 (-5),
   .rep (-11) 2 (-1), .rep (-2) 7 3, .rep (-11) 3 (-2), .rep 10 1 2, .rep (-11) 2 0,
   .rep 6 5 (-1), .rep (-11) 1 (-1), .rep (-4) 7 3, .rep (-11) 2 1, .rep 6 5 0,
   .rep (-11) 1 0, .rep (-10) 5 (-2), .rep (-11) 3 (-1), .rep 6 5 1, .rep (-11) 1 1,
   .rep (-44) 11 (-19), .rep (-11) 3 0, .rep (-10) 3 4, .rep (-11) 2 2, .rep (-32) 3 (-15),
   .rep (-11) 3 1, .rep (-10) 5 (-1), .rep 9 3 (-2), .rep 6 5 2, .rep (-11) 1 2,
   .rep (-10) 5 0, .rep (-7) 7 (-2), .rep 0 7 3, .rep 5 6 (-3), .rep (-10) 5 1,
   .rep 11 0 (-1), .rep 12 1 (-5), .rep 9 3 (-1), .rep 2 17 (-13), .rep 11 0 0,
   .rep 2 7 (-2), .rep 9 3 0, .rep 34 19 (-21), .rep 11 0 1, .rep (-10) 5 2,
   .rep (-7) 7 0, .rep (-2) 7 4, .rep 10 2 (-1), .rep (-8) 7 (-3), .rep (-7) 7 1,
   .rep 2 7 (-1), .rep 10 2 0, .rep (-4) 7 4, .rep 11 0 2, .rep 2 7 0,
   .rep 10 2 1]

private def cert500 : List CertEntry :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9

private lemma small (m : ℤ) (hm : |m| ≤ 500)
    (hp : ¬ ∃ y : ℤ, m ^ 2 + 4 = 5 * y ^ 2)
    (hc : ∀ t : ℤ, t ^ 3 + 3 * t ≠ m) : ∃ x y z : ℤ, f x y z = m := by
  obtain ⟨hl, hu⟩ := abs_le.mp hm
  by_cases h0 : m < -400
  · exact checkCertList_sound (-500) chunk0 (by decide) m (by omega)
      (by rw [show chunk0.length = 100 by decide]; omega) hp hc
  by_cases h1 : m < -300
  · exact checkCertList_sound (-400) chunk1 (by decide) m (by omega)
      (by rw [show chunk1.length = 100 by decide]; omega) hp hc
  by_cases h2 : m < -200
  · exact checkCertList_sound (-300) chunk2 (by decide) m (by omega)
      (by rw [show chunk2.length = 100 by decide]; omega) hp hc
  by_cases h3 : m < -100
  · exact checkCertList_sound (-200) chunk3 (by decide) m (by omega)
      (by rw [show chunk3.length = 100 by decide]; omega) hp hc
  by_cases h4 : m < 0
  · exact checkCertList_sound (-100) chunk4 (by decide) m (by omega)
      (by rw [show chunk4.length = 100 by decide]; omega) hp hc
  by_cases h5 : m < 100
  · exact checkCertList_sound 0 chunk5 (by decide) m (by omega)
      (by rw [show chunk5.length = 100 by decide]; omega) hp hc
  by_cases h6 : m < 200
  · exact checkCertList_sound 100 chunk6 (by decide) m (by omega)
      (by rw [show chunk6.length = 100 by decide]; omega) hp hc
  by_cases h7 : m < 300
  · exact checkCertList_sound 200 chunk7 (by decide) m (by omega)
      (by rw [show chunk7.length = 100 by decide]; omega) hp hc
  by_cases h8 : m < 400
  · exact checkCertList_sound 300 chunk8 (by decide) m (by omega)
      (by rw [show chunk8.length = 100 by decide]; omega) hp hc
  exact checkCertList_sound 400 chunk9 (by decide) m (by omega)
      (by rw [show chunk9.length = 101 by decide]; omega) hp hc

private def A (a b : ℤ) := a^2 + a*b + 4*b^2
private def C (a b : ℤ) := 2*a^2 + a*b + 2*b^2
private def P (a b : ℤ) := a^2 + a*b + 34*b^2
private def Q (a b : ℤ) := 4*a^2 + 3*a*b + 9*b^2
private def R (a b : ℤ) := 2*a^2 + a*b + 17*b^2
private def S (a b : ℤ) := 5*a^2 + 5*a*b + 8*b^2

private lemma mulQQQ (a b c d : ℤ) :
    Q a b * Q c d = Q (-a*c-3*a*d-3*b*c) (-a*c+a*d+b*c+3*b*d) := by
  unfold Q
  ring

private lemma mulPQQ (a b c d : ℤ) :
    P a b * Q c d = Q (-a*c-2*b*c-9*b*d) (-a*d+4*b*c+b*d) := by
  unfold P Q
  ring

private lemma mulRRQ (a b c d : ℤ) :
    R a b * R c d = Q (-a*c-a*d-b*c+8*b*d) (2*a*d+2*b*c+b*d) := by
  unfold R Q
  ring

private lemma mulRQS (a b c d : ℤ) :
    R a b * Q c d = S (-a*c+a*d-3*b*c-5*b*d) (a*c+a*d-b*c+4*b*d) := by
  unfold R Q S
  ring

private lemma mulRSQ (a b c d : ℤ) :
    R a b * S c d = Q (-a*c-2*a*d-4*b*c+b*d) (a*c-b*c-4*b*d) := by
  unfold R S Q
  ring

private lemma mulSSP (a b c d : ℤ) :
    S a b * S c d = P (-5*a*c-3*a*d-3*b*c+5*b*d) (a*d+b*c+b*d) := by
  unfold S P
  ring

private lemma mulCCA (a b c d : ℤ) :
    C a b * C c d = A (-2*a*c-a*d-2*b*d) (a*d-b*c) := by
  unfold C A
  ring

private lemma mulRCA (a b c d : ℤ) :
    R a b * C c d = A (-2*a*c-a*d-2*b*c+5*b*d) (a*d+3*b*c+b*d) := by
  unfold R C A
  ring

private lemma mulRAC (a b c d : ℤ) :
    R a b * A c d = C (-a*c-a*d-b*c+5*b*d) (2*a*d+3*b*c+2*b*d) := by
  unfold R A C
  ring

private lemma mulRRP (a b c d : ℤ) :
    R a b * R c d = P (-2*a*c-a*d-17*b*d) (a*d-b*c) := by
  unfold R P
  ring


private lemma mulA (a b c d : ℤ) :
    A a b * A c d = A (a*c-4*b*d) (a*d+b*c+b*d) := by unfold A; ring

private def Good (L : List ℕ) : Prop :=
  ∀ n ∈ L, (Nat.Prime n ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p*q) ∧
    ∃ a b : ℤ, (n : ℤ) = A a b

private def Mark (L : List ℕ) : Prop :=
  ∃ n ∈ L, ∃ a b : ℤ, (n : ℤ) = A a b ∧ b % 3 ≠ 0

private lemma productA {L : List ℕ} (h : Good L) : ∃ a b, (L.prod : ℤ) = A a b := by
  induction L with
  | nil => exact ⟨1, 0, by decide⟩
  | cons n L ih =>
    obtain ⟨a,b,ha⟩ := (h n (by simp)).2
    obtain ⟨c,d,hc⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    rw [List.prod_cons, Nat.cast_mul, ha, hc, mulA]
    exact ⟨_, _, rfl⟩

private lemma reduceA (a b : ℤ) : A a b % 3 = A (a%3) (b%3) % 3 := by
  have ha : a ≡ a%3 [ZMOD 3] := by change a%3 = a%3%3; omega
  have hb : b ≡ b%3 [ZMOD 3] := by change b%3 = b%3%3; omega
  have hc : (4 : ℤ) ≡ 4 [ZMOD 3] := by rfl
  exact ((ha.pow 2).add (ha.mul hb)).add (hc.mul (hb.pow 2))

private lemma modA (a b : ℤ) : A a b % 3 = 0 ∨ A a b % 3 = 1 := by
  rw [reduceA]
  have ha : 0 ≤ a % 3 := by omega
  have ha' : a % 3 ≤ 2 := by omega
  have hb : 0 ≤ b % 3 := by omega
  have hb' : b % 3 ≤ 2 := by omega
  generalize a % 3 = i at *
  generalize b % 3 = j at *
  interval_cases i <;> interval_cases j <;> decide

private lemma toQ (a b : ℤ) (h : A a b % 3 = 1) (hb : b % 3 ≠ 0) :
    ∃ x y, A a b = Q x y := by
  have hd : a % 3 = 0 ∨ (a+b) % 3 = 0 := by
    rw [reduceA] at h
    rw [Int.add_emod a b]
    have ha : 0 ≤ a % 3 := by omega
    have ha' : a % 3 ≤ 2 := by omega
    have hl : 1 ≤ b % 3 := by omega
    have hu : b % 3 ≤ 2 := by omega
    generalize a % 3 = i at *
    generalize b % 3 = j at *
    interval_cases i <;> interval_cases j <;> (try norm_num [A] at h) <;> try norm_num
  rcases hd with hd | hd
  · obtain ⟨u,hu⟩ := Int.dvd_of_emod_eq_zero hd
    rw [hu]
    exact ⟨b,u,by unfold A Q; ring⟩
  · obtain ⟨u,hu⟩ := Int.dvd_of_emod_eq_zero hd
    rw [show a = 3*u-b by omega]
    exact ⟨-b,u,by unfold A Q; ring⟩

private lemma markedQ {L : List ℕ} (h : Good L) (hm : Mark L)
    (hu : (L.prod : ℤ) % 3 = 1) : ∃ x y, (L.prod : ℤ) = Q x y := by
  obtain ⟨n,hn,c,d,hc,hd⟩ := hm
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hn
  obtain ⟨a,b,ha⟩ := productA (L := l ++ r) (by
    intro k hk
    apply h
    simp at hk ⊢
    tauto)
  have he : ((l ++ n :: r).prod : ℤ) = A a b * A c d := by
    rw [← ha, ← hc, List.prod_append, List.prod_append, List.prod_cons]
    push_cast
    ring
  rw [he] at hu ⊢
  rw [Int.mul_emod] at hu
  rcases modA a b with hab | hab
  · simp [hab] at hu
  rcases modA c d with hcd | hcd
  · simp [hcd] at hu
  obtain ⟨x,y,hxy⟩ := toQ c d hcd hd
  rw [hxy]
  by_cases hb : b % 3 = 0
  · obtain ⟨u,hu'⟩ := Int.dvd_of_emod_eq_zero hb
    rw [hu', show A a (3*u) = P (a+u) u by unfold A P; ring, mulPQQ]
    exact ⟨_,_,rfl⟩
  · obtain ⟨v,w,hv⟩ := toQ a b hab hb
    rw [hv, mulQQQ]
    exact ⟨_,_,rfl⟩

private lemma shift (m t s : ℤ) :
    (m - (3*t+s)^3 - 3*(3*t+s)) % 3 = (m-s^3-3*s) % 3 := by
  rw [show m - (3*t+s)^3 - 3*(3*t+s) =
    m-s^3-3*s + 3*(-9*t^3-9*t^2*s-3*t*s^2-3*t) by ring]
  omega

private lemma finishQ (m z : ℤ) (h : ∃ x y, m-z^3-3*z = Q x y) :
    ∃ x y z : ℤ, f x y z = m := by
  obtain ⟨x,y,he⟩ := h
  refine ⟨x,y,z,?_⟩
  unfold Q at he
  unfold f
  omega

private theorem forward : H1 → H2 → OMA.R_mo_185469_R1.H2 := by
  intro h₁ h₂ m hp hc
  by_cases h : |m| ≤ 500
  · exact small m h hp hc
  by_cases hr : m % 9 = 0 ∨ m % 9 = 4 ∨ m % 9 = 5
  · obtain ⟨z,L,hl,he⟩ := h₁ m (by omega) hr hp hc
    apply finishQ m z
    rcases he with he | ⟨hu,he,hm⟩
    · obtain ⟨a,b,ha⟩ := productA hl
      rw [he, ha]
      exact ⟨3*b,a,by unfold A Q; ring⟩
    · rw [he] at hu ⊢
      exact markedQ hl hm hu
  · obtain ⟨t,s,L,⟨_,_,hs⟩,hl,he,hm⟩ := h₂ m (by omega) (by omega)
      (by omega) (by omega) hp hc
    apply finishQ m (3*t+s)
    rw [he]
    exact markedQ hl hm (by rw [← he, shift]; exact hs)



private lemma reducedCases (h u v : ℤ) (hh : 0 < h) (hle : h ≤ 2)
    (hu : -h < u ∧ u ≤ h) (hv : 4*h*v-u^2 = 15) :
    (h = 1 ∧ u = 1 ∧ v = 4) ∨
    (h = 2 ∧ u = 1 ∧ v = 2) ∨ (h = 2 ∧ u = -1 ∧ v = 2) := by
  have ul : -1 ≤ u := by omega
  have ur : u ≤ 2 := by omega
  interval_cases h <;> interval_cases u <;> norm_num at hv ⊢ <;> omega

-- Reduce the form by a shear and, when necessary, a quarter turn.
private lemma reduceForm (h k l : ℤ) (hh : 0 < h) (hd : 4*h*l-k^2 = 15) :
    ∃ (D : ℤ → ℤ → ℤ) (a b c d : ℤ), (D = A ∨ D = C) ∧ a*d-b*c = 1 ∧
      ∀ x y, h*(a*x+c*y)^2+k*(a*x+c*y)*(b*x+d*y)+l*(b*x+d*y)^2 = D x y := by
  let t := (h-k)/(2*h)
  let u := k+2*h*t
  let v := h*t^2+k*t+l
  have hu : -h < u ∧ u ≤ h := by
    have h₀ := Int.emod_nonneg (h-k) (show 2*h ≠ 0 by omega)
    have h₁ := Int.emod_lt_of_pos (h-k) (show 0 < 2*h by omega)
    have h₂ := Int.emod_add_mul_ediv (h-k) (2*h)
    dsimp [u,t]
    omega
  have hv : 4*h*v-u^2 = 15 := by
    dsimp [v,u]
    linear_combination hd
  have hs (x y : ℤ) :
      h*(x+t*y)^2+k*(x+t*y)*y+l*y^2 = h*x^2+u*x*y+v*y^2 := by
    dsimp [u,v]
    ring
  by_cases hlt : v < h
  · have vp : 0 < v := by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le hn, sq_nonneg u]
    obtain ⟨D,a,b,c,d,hD,he,hf⟩ := reduceForm v (-u) h vp (by nlinarith)
    refine ⟨D,-b+t*a,a,-d+t*c,c,hD,by linear_combination he,?_⟩
    intro x y
    rw [show (-b+t*a)*x+(-d+t*c)*y = -(b*x+d*y)+t*(a*x+c*y) by ring, hs]
    linear_combination hf x y
  have hle : h ≤ 2 := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ h+u by omega) (show 0 ≤ h-u by omega),
      mul_nonneg hh.le (show 0 ≤ v-h by omega)]
  have cases' := reducedCases h u v hh hle hu hv
  rcases cases' with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
  · refine ⟨A,1,0,t,1,Or.inl rfl,by ring,?_⟩
    intro x y
    simp only [one_mul, zero_mul, zero_add]
    rw [hs,h₂,h₃,h₁]
    unfold A
    ring
  · refine ⟨C,1,0,t,1,Or.inr rfl,by ring,?_⟩
    intro x y
    simp only [one_mul, zero_mul, zero_add]
    rw [hs,h₂,h₃,h₁]
    unfold C
    ring
  · refine ⟨C,t,1,-1,0,Or.inr rfl,by ring,?_⟩
    intro x y
    simp only [one_mul, zero_mul, add_zero]
    rw [show t*x + -1*y = -y+t*x by ring, hs, h₂, h₃, h₁]
    unfold C
    ring
termination_by h.toNat
decreasing_by
  change v.toNat < h.toNat
  have h1 : (v.toNat : ℤ) = v := Int.toNat_of_nonneg vp.le
  have h2 : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh.le
  omega

-- The columns are obtained from the same oriented basis for every divisor.
private lemma lattice (a b w z d h : ℤ) (hw : a*z-b*w = 1)
    (hh : 0 < h) (hn : A a b = d*h) (_hd : 0 < d) :
    ∃ (D : ℤ → ℤ → ℤ) (i j k l : ℤ), (D = A ∨ D = C) ∧ i*l-j*k = 1 ∧
      ∀ x y, A (a*(i*x+k*y)+w*(d*(j*x+l*y)))
        (b*(i*x+k*y)+z*(d*(j*x+l*y))) = d*D x y := by
  let e := 2*a*w+a*z+b*w+8*b*z
  have disc : 4*h*(d*A w z)-e^2 = 15 := by
    rw [show 4*h*(d*A w z) = 4*(d*h)*A w z by ring, ← hn]
    dsimp [e,A]
    linear_combination 15*(a*z-b*w+1)*hw
  obtain ⟨D,i,j,k,l,hD,he,hf⟩ := reduceForm h e (d*A w z) hh disc
  refine ⟨D,i,j,k,l,hD,he,?_⟩
  intro x y
  rw [← hf]
  generalize i*x+k*y = X
  generalize j*x+l*y = Y
  unfold A at hn
  dsimp [A,e]
  linear_combination X^2*hn

private def Split (a b d h : ℤ) : Prop :=
  ∃ u v x y : ℤ, A u v = d ∧ A x y = h ∧ b = u*y+v*x+v*y ∧ a = u*x-4*v*y

private lemma firstSplit (a b w z d h i j k l : ℤ)
    (hw : a*z-b*w = 1) (hn : A a b = d*h) (hd : 0 < d)
    (he : i*l-j*k = 1)
    (hf : ∀ x y, A (a*(i*x+k*y)+w*(d*(j*x+l*y)))
        (b*(i*x+k*y)+z*(d*(j*x+l*y))) = d*A x y) : Split a b d h := by
  let u := a*i+w*(d*j)
  let v := b*i+z*(d*j)
  let r := a*k+w*(d*l)
  let s := b*k+z*(d*l)
  have det : u*s-v*r = d := by
    dsimp [u,v,r,s]
    linear_combination d*(i*l-j*k)*hw + d*he
  have f' (x y : ℤ) : A (u*x+r*y) (v*x+s*y) = d*A x y := by
    rw [← hf]
    congr 1 <;> dsimp [u,v,r,s] <;> ring
  have h₁ : A u v = d := by simpa [A] using f' 1 0
  have pol : 2*u*r+u*s+v*r+8*v*s = d := by
    unfold A at f'
    linear_combination f' 1 1 - f' 1 0 - f' 0 1
  have hr : r = -4*v := by
    apply mul_left_cancel₀ (show 2*d ≠ 0 by omega)
    unfold A at h₁
    linear_combination u*pol - (u+8*v)*det - 2*r*h₁
  have hs : s = u+v := by
    apply mul_left_cancel₀ (show 2*d ≠ 0 by omega)
    unfold A at h₁
    linear_combination v*pol + (2*u+v)*det - 2*s*h₁
  have ha : a = u*l+r*(-j) := by dsimp [u,r]; linear_combination -a*he
  have hb : b = v*l+s*(-j) := by dsimp [v,s]; linear_combination -b*he
  refine ⟨u,v,l,-j,h₁,?_,by rw [hb,hs]; ring,by rw [ha,hr]; ring⟩
  apply mul_left_cancel₀ hd.ne'
  rw [← hn, ha, hb, f']



private lemma transport (p q u v r s i j k l : ℤ)
    (hp : 0 < p) (hq : 0 < q)
    (ht : u*s-v*r = p) (hm : i*l-j*k = q)
    (ft : ∀ x y, A (u*x+r*y) (v*x+s*y) = p*C x y)
    (fm : ∀ x y, C (i*x+k*y) (j*x+l*y) = q*C x y) :
    ∃ e : ℤ, A i e = q ∧ ∀ x y,
      u*(i*x+k*y)+r*(j*x+l*y) = i*(u*x+r*y)-4*e*(v*x+s*y) ∧
      v*(i*x+k*y)+s*(j*x+l*y) = i*(v*x+s*y)+e*(u*x+r*y)+e*(v*x+s*y) := by
  unfold A C at ft
  unfold C at fm
  have h₁ : u^2+u*v+4*v^2 = 2*p := by linear_combination ft 1 0
  have h₂ : 2*u*r+u*s+v*r+8*v*s = p := by
    linear_combination ft 1 1 - ft 1 0 - ft 0 1
  have h₃ : 2*i^2+i*j+2*j^2 = 2*q := by linear_combination fm 1 0
  have h₄ : 4*i*k+i*l+j*k+4*j*l = q := by
    linear_combination fm 1 1 - fm 1 0 - fm 0 1
  have hr : 2*r = -4*v := by
    apply mul_left_cancel₀ (show 2*p ≠ 0 by omega)
    linear_combination u*h₂ - (u+8*v)*ht - 2*r*h₁
  have hs : 2*s = u+v := by
    apply mul_left_cancel₀ (show 2*p ≠ 0 by omega)
    linear_combination v*h₂ + (2*u+v)*ht - 2*s*h₁
  have hk : k = -j := by
    apply mul_left_cancel₀ (show 4*q ≠ 0 by omega)
    linear_combination i*h₄ - (i+4*j)*hm - 2*k*h₃
  have hl : 2*l = 2*i+j := by
    apply mul_left_cancel₀ (show 2*q ≠ 0 by omega)
    linear_combination j*h₄ + (4*i+j)*hm - 2*l*h₃
  let e := l-i
  have hj : j = 2*e := by dsimp [e]; omega
  have he : l = i+e := by dsimp [e]; ring
  refine ⟨e,?_,?_⟩
  · rw [hk,hj,he] at hm
    unfold A
    linear_combination hm
  intro x y
  rw [hk,hj,he]
  have hrr : r = -2*v := by omega
  rw [hrr,show u = 2*s-v by omega]
  constructor <;> ring

private lemma secondSplit (a b w z p q h i j k l I J K L : ℤ)
    (hw : a*z-b*w = 1) (hn : A a b = q*h) (hp : 0 < p) (hq : 0 < q)
    (he : i*l-j*k = 1) (hE : I*L-J*K = 1)
    (hf : ∀ x y, A (a*(i*x+k*y)+w*(p*(j*x+l*y)))
        (b*(i*x+k*y)+z*(p*(j*x+l*y))) = p*C x y)
    (hg : ∀ x y, A (a*(I*x+K*y)+w*(p*q*(J*x+L*y)))
        (b*(I*x+K*y)+z*(p*q*(J*x+L*y))) = p*q*C x y) : Split a b q h := by
  let u := a*i+w*(p*j)
  let v := b*i+z*(p*j)
  let r := a*k+w*(p*l)
  let s := b*k+z*(p*l)
  let U := l*I-k*q*J
  let V := i*q*J-j*I
  let R₀ := l*K-k*q*L
  let S₀ := i*q*L-j*K
  have ht : u*s-v*r = p := by
    dsimp [u,v,r,s]
    linear_combination p*(i*l-j*k)*hw + p*he
  have hm : U*S₀-V*R₀ = q := by
    dsimp [U,V,R₀,S₀]
    linear_combination q*(I*L-J*K)*he + q*hE
  have ft (x y : ℤ) : A (u*x+r*y) (v*x+s*y) = p*C x y := by
    rw [← hf]
    congr 1 <;> dsimp [u,v,r,s] <;> ring
  have coord (c d x y : ℤ) :
      (c*i+d*(p*j))*(U*x+R₀*y)+(c*k+d*(p*l))*(V*x+S₀*y) =
        c*(I*x+K*y)+d*(p*q*(J*x+L*y)) := by
    dsimp [U,V,R₀,S₀]
    linear_combination (c*(I*x+K*y)+d*(p*q*(J*x+L*y)))*he
  have fm (x y : ℤ) : C (U*x+R₀*y) (V*x+S₀*y) = q*C x y := by
    apply mul_left_cancel₀ hp.ne'
    rw [← ft, ← mul_assoc p q, ← hg]
    exact congrArg₂ A (coord a w x y) (coord b z x y)
  obtain ⟨e,he',ht'⟩ := transport p q u v r s U V R₀ S₀ hp hq ht hm ft fm
  obtain ⟨ha,hb⟩ := ht' L (-J)
  have back (c d : ℤ) :
      (c*i+d*(p*j))*(U*L+R₀*(-J))+(c*k+d*(p*l))*(V*L+S₀*(-J)) = c := by
    rw [coord]
    linear_combination c*hE
  have ax := (back a w).symm.trans ha
  have bx := (back b z).symm.trans hb
  refine ⟨U,e,u*L+r*(-J),v*L+s*(-J),he',?_,bx,ax⟩
  apply mul_left_cancel₀ hq.ne'
  rw [← hn, ax, bx, ← mulA, he']

private lemma primitiveSplit (a b w z p q r : ℤ) (hw : a*z-b*w = 1)
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hn : A a b = p*q*r) :
    ∃ d h, 1 < d ∧ 1 < h ∧ Split a b d h := by
  have hpq : 1 < p*q := by nlinarith
  have hpr : 1 < p*r := by nlinarith
  have hqr : 1 < q*r := by nlinarith
  have hn' : A a b = p*(q*r) := by rw [hn,mul_assoc]
  obtain ⟨D,i,j,k,l,hD,he,hf⟩ := lattice a b w z p (q*r) hw (by omega) hn' (by omega)
  rcases hD with rfl | rfl
  · exact ⟨p,q*r,hp,hqr,firstSplit a b w z p (q*r) i j k l hw hn' (by omega) he hf⟩
  obtain ⟨E,I,J,K,L,hE,hdet,hg⟩ := lattice a b w z (p*q) r hw (by omega) hn (by omega)
  rcases hE with rfl | rfl
  · exact ⟨p*q,r,hpq,hr,firstSplit a b w z (p*q) r I J K L hw hn (by omega) hdet hg⟩
  · exact ⟨q,p*r,hq,hpr,secondSplit a b w z p q (p*r) i j k l I J K L hw
      (by rw [hn]; ring) (by omega) (by omega) he hdet hf hg⟩



private def Atom (n : ℕ) : Prop :=
  Nat.Prime n ∨ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p*q

private lemma splitOrAtom (a b : ℤ) (n : ℕ) (hn : A a b = n) (hlt : 1 < n) :
    Atom n ∨ ∃ d h, 1 < d ∧ 1 < h ∧ Split a b d h := by
  have ha := Int.gcd_dvd_left a b
  have hb := Int.gcd_dvd_right a b
  by_cases hg : Int.gcd a b = 1
  · have hw : a * Int.gcdA a b - b * (-Int.gcdB a b) = 1 := by
      have he := Int.gcd_eq_gcd_ab a b
      rw [hg] at he
      norm_num at he
      linarith
    by_cases np : Nat.Prime n
    · exact .inl (.inl np)
    obtain ⟨p,hp,t,ht⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have pt := hp.one_lt
    have ht' : 1 < t := by
      by_contra! h
      interval_cases t
      · simp at ht
        omega
      · rw [mul_one] at ht
        exact np (ht.symm ▸ hp)
    by_cases tp : Nat.Prime t
    · exact .inl (.inr ⟨p,t,hp,tp,ht⟩)
    obtain ⟨q,hq,r,hr⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
    have qt := hq.one_lt
    have hr' : 1 < r := by
      by_contra! h
      interval_cases r
      · simp at hr
        omega
      · rw [mul_one] at hr
        exact tp (hr.symm ▸ hq)
    right
    apply primitiveSplit a b _ _ p q r hw (by omega) (by omega) (by omega)
    rw [hn,ht,hr]
    push_cast
    ring
  · obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd hg
    have hd : (p : ℤ) ∣ (Int.gcd a b : ℤ) := by exact_mod_cast hpg
    obtain ⟨x,hx⟩ := hd.trans ha
    obtain ⟨y,hy⟩ := hd.trans hb
    have he : (n : ℤ) = (p : ℤ)*p*A x y := by
      rw [← hn,hx,hy]
      unfold A
      ring
    have pt := hp.one_lt
    have pp : 1 < (p : ℤ)*p := by
      have : 1 < (p : ℤ) := by omega
      nlinarith
    have pos : 0 < A x y := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (p : ℤ)*p by omega) h
      omega
    by_cases h : A x y = 1
    · rw [h,mul_one] at he
      exact .inl (.inr ⟨p,p,hp,hp,by exact_mod_cast he⟩)
    · exact .inr ⟨_,_,pp,show 1 < A x y by omega,p,0,x,y,
        by unfold A; ring,rfl,by simpa using hy,by simpa using hx⟩

private lemma factor (n : ℕ) (a b : ℤ) (hn : A a b = n) (hp : 0 < n) :
    ∃ L : List ℕ, Good L ∧ (L.prod : ℤ) = A a b ∧ (b % 3 ≠ 0 → Mark L) := by
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases ho : n = 1
    · subst n
      have hb : b = 0 := by
        unfold A at hn
        norm_num at hn
        by_contra h
        have : 1 ≤ b^2 := by
          rcases lt_or_gt_of_ne h with h | h <;> nlinarith
        nlinarith [sq_nonneg (2*a+b)]
      exact ⟨[],by simp [Good],by simp [hn],by simp [hb]⟩
    rcases splitOrAtom a b n hn (by omega) with hat | ⟨d,h,hd,hh,u,v,x,y,hu,hx,hb,ha⟩
    · refine ⟨[n],?_,by simp [hn],fun hm => ⟨n,by simp,a,b,hn.symm,hm⟩⟩
      intro k hk
      simp only [List.mem_singleton] at hk
      subst k
      exact ⟨hat,a,b,hn.symm⟩
    have prod : A a b = A u v * A x y := by rw [ha,hb,mulA]
    have he : (n : ℤ) = d*h := by rw [← hn,prod,hu,hx]
    have dl : d < (n : ℤ) := by nlinarith
    have hl : h < (n : ℤ) := by nlinarith
    obtain ⟨L,hL,eL,mL⟩ := ih d.toNat (by omega) u v (by omega) (by omega)
    obtain ⟨M,hM,eM,mM⟩ := ih h.toNat (by omega) x y (by omega) (by omega)
    refine ⟨L ++ M,?_,?_,?_⟩
    · intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact hL k hk
      · exact hM k hk
    · rw [List.prod_append,Nat.cast_mul,eL,eM,prod]
    · intro hm
      by_cases hv : v % 3 = 0
      · have hy : y % 3 ≠ 0 := by
          intro hy
          obtain ⟨i,hi⟩ := Int.dvd_of_emod_eq_zero hv
          obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero hy
          apply hm
          apply Int.emod_eq_zero_of_dvd
          exact ⟨u*j+i*x+i*y,by rw [hb,hi,hj]; ring⟩
        obtain ⟨k,hk,hk'⟩ := mM hy
        exact ⟨k,List.mem_append.mpr (.inr hk),hk'⟩
      · obtain ⟨k,hk,hk'⟩ := mL hv
        exact ⟨k,List.mem_append.mpr (.inl hk),hk'⟩

private lemma factorPos (a b : ℤ) (h : 0 < A a b) :
    ∃ L : List ℕ, Good L ∧ (L.prod : ℤ) = A a b ∧ (b % 3 ≠ 0 → Mark L) :=
  factor (A a b).toNat a b (by omega) (by omega)

private lemma flexible (m s W : ℤ) (hs : -1 ≤ s) (hs' : s ≤ 1)
    (em : m = s^3+3*s+9*W) : m%9 = 0 ∨ m%9 = 4 ∨ m%9 = 5 := by
  interval_cases s <;> norm_num at em <;> omega

private lemma reverseWitness (m z x y : ℤ) (hf : f x y z = m)
    (hc : ∀ t : ℤ, t^3+3*t ≠ m) :
    ∃ L : List ℕ, Good L ∧
      (((m % 9 = 0 ∨ m % 9 = 4 ∨ m % 9 = 5) ∧ m-z^3-3*z = 9*(L.prod : ℤ)) ∨
      ((m-z^3-3*z) % 3 = 1 ∧ m-z^3-3*z = (L.prod : ℤ) ∧ Mark L)) := by
  have he : m-z^3-3*z = A (3*y) x := by
    rw [← hf]
    unfold f A
    ring
  have hp : 0 < A (3*y) x := by
    have hz := hc z
    have hn : 0 ≤ A (3*y) x := by
      unfold A
      nlinarith [sq_nonneg (6*y+x),sq_nonneg x]
    omega
  by_cases hx : x % 3 = 0
  · obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero hx
    have ha : A (3*y) x = 9*A y b := by rw [hb]; unfold A; ring
    obtain ⟨L,hL,eL,_⟩ := factorPos y b (by omega)
    refine ⟨L,hL,.inl ⟨?_,by rw [he,ha,eL]⟩⟩
    let t := (z+1)/3
    let s := (z+1)%3-1
    have hs : -1 ≤ s := by dsimp [s]; omega
    have hs' : s ≤ 1 := by dsimp [s]; omega
    have hz : z = 3*t+s := by dsimp [s,t]; omega
    have hg : z^3+3*z = s^3+3*s+9*(3*t^3+3*s*t^2+(s^2+1)*t) := by
      rw [hz]; ring
    have em : m = s^3+3*s+9*(3*t^3+3*s*t^2+(s^2+1)*t+A y b) := by
      linear_combination he + ha + hg
    exact flexible m s _ hs hs' em
  · obtain ⟨L,hL,eL,mL⟩ := factorPos (3*y) x hp
    refine ⟨L,hL,.inr ⟨?_,he.trans eL.symm,mL hx⟩⟩
    rw [he,show A (3*y) x = x^2+3*(3*y^2+y*x+x^2) by unfold A; ring]
    rw [Int.add_emod,Int.mul_emod (3 : ℤ)]
    have hsq : x^2 % 3 = 1 := by
      have h₀ : x^2 % 3 = (x%3)^2 % 3 := by rw [sq,Int.mul_emod,sq]
      rw [h₀]
      have hl : 1 ≤ x%3 := by omega
      have hu : x%3 ≤ 2 := by omega
      generalize x%3 = i at hl hu ⊢
      interval_cases i <;> decide
    simp [hsq]

private theorem parent_iff_children : OMA.R_mo_185469_R1.H2 ↔ (H1 ∧ H2) := by
  constructor
  · intro parent
    constructor
    · intro m _ _ hp hc
      obtain ⟨x,y,z,hf⟩ := parent m hp hc
      obtain ⟨L,hL,hr⟩ := reverseWitness m z x y hf hc
      refine ⟨z,L,hL,?_⟩
      exact hr.imp (fun h => h.2) id
    · intro m _ h₀ h₄ h₅ hp hc
      obtain ⟨x,y,z,hf⟩ := parent m hp hc
      obtain ⟨L,hL,hr⟩ := reverseWitness m z x y hf hc
      rcases hr with ⟨hd,_⟩ | ⟨hu,he,hm⟩
      · omega
      let t := (z+1)/3
      let s := (z+1)%3-1
      have hz : 3*t+s = z := by dsimp [t,s]; omega
      exact ⟨t,s,L,⟨by dsimp [s]; omega,by dsimp [s]; omega,
        by rw [← shift m t s,hz]; exact hu⟩,hL,by rw [hz]; exact he,hm⟩
  · exact fun h => forward h.1 h.2

end Helpers

theorem main : H1 → H2 → OMA.R_mo_185469_R1.H2 :=
  fun h₁ h₂ => parent_iff_children.mpr ⟨h₁,h₂⟩

end OMA.R_mo_185469_R1_H2_R1

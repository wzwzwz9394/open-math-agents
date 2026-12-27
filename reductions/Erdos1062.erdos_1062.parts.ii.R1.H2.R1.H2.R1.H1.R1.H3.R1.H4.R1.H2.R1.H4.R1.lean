import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Reduction Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1 of Erdős Problem 1062 (Part ii)
-- Credit: @wojcik-kacper
-- Proof architecture: Liam Kruer and Jensen Kohlmeyer, hexagon:2611.00774v1 (CC BY 4.0)
-- Lean 4 formalization source: miraleung/formal-conjectures-proofs/erdos-1062 (Apache-2.0)

namespace OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1

open scoped Classical

def H1 : Prop :=
  let sc (x y : ℚ) (p : Bool) (d : ℤ) (w : ℚ) : Prop :=
    ∃ a b : ℤ, a + b + (if p then 1 else 0) = d ∧
      let t := if p then w / 2 else w
      4 ^ a * x ≤ t ∧ t < 4 ^ (a + 1) * x ∧ 3 ^ b * y ≤ t ∧ t < 3 ^ (b + 1) * y
  let tg (x y : ℚ) (e : Bool) (v : ℚ) (d : ℤ) (p4 : Bool) : Prop :=
    ∃ a b : ℤ, 4 ^ a * x ≤ v ∧ v < 4 ^ (a + 1) * x ∧ 3 ^ b * y ≤ v ∧ v < 3 ^ (b + 1) * y ∧
      p4 = decide (2 * 4 ^ a * x ≤ v) ∧
      d = a + b + (if 2 * 4 ^ a * x ≤ v ∧ 2 * 3 ^ b * y ≤ v then 1 else 0) -
        (if e = true ∧ (∃ i : ℤ, 4 ^ i * x ≤ 5 * v ∧ 4 * v < 4 ^ i * x) ∧
          (∃ j : ℤ, 2 * 3 ^ j * y ≤ v ∧ 5 * v < 12 * 3 ^ j * y) then 1 else 0)
  let lb (v : ℚ) (q : Bool) (a b : Bool × ℚ) : ℚ :=
    max (3 / 4 * v) (max ((if q = a.1 then 4 else 6) * a.2) ((if q = b.1 then 4 else 6) * b.2))
  let sol (e : Bool) (x y : ℚ) : Prop :=
    ∃ s : ℕ × ℕ → Bool × ℚ,
      (∀ i j, 1 ≤ i + j → i + j ≤ 5 →
        let v : ℚ := 1 / (5 ^ i * 7 ^ j); ∃ d p4, tg x y (if i = 0 then e else true) v d p4 ∧
        3 / 4 * v ≤ (s (i, j)).2 ∧ (s (i, j)).2 ≤ v ∧ sc x y (s (i, j)).1 d (s (i, j)).2 ∧
        (i + j < 5 → let a := s (i + 1, j); let b := s (i, j + 1); let r := s (i, j)
          lb v r.1 a b ≤ r.2 ∧ (∀ w, lb v r.1 a b ≤ w → sc x y r.1 d w → r.2 ≤ w) ∧
          (r.1 ≠ p4 → ∀ w, lb v p4 a b ≤ w → w ≤ v → ¬ sc x y p4 d w))) ∧
      ∃ d p4, tg x y e 1 d p4 ∧ ∀ q w, lb 1 q (s (1, 0)) (s (0, 1)) ≤ w → w ≤ 1 → ¬ sc x y q d w
  ∀ e x y, 2048 / 2401 < x → x ≤ 320 / 343 → 27 / 50 < y → y ≤ 2187 / 3500 → ¬ sol e x y

def H2 : Prop :=
  let sc (x y : ℚ) (p : Bool) (d : ℤ) (w : ℚ) : Prop :=
    ∃ a b : ℤ, a + b + (if p then 1 else 0) = d ∧
      let t := if p then w / 2 else w
      4 ^ a * x ≤ t ∧ t < 4 ^ (a + 1) * x ∧ 3 ^ b * y ≤ t ∧ t < 3 ^ (b + 1) * y
  let tg (x y : ℚ) (e : Bool) (v : ℚ) (d : ℤ) (p4 : Bool) : Prop :=
    ∃ a b : ℤ, 4 ^ a * x ≤ v ∧ v < 4 ^ (a + 1) * x ∧ 3 ^ b * y ≤ v ∧ v < 3 ^ (b + 1) * y ∧
      p4 = decide (2 * 4 ^ a * x ≤ v) ∧
      d = a + b + (if 2 * 4 ^ a * x ≤ v ∧ 2 * 3 ^ b * y ≤ v then 1 else 0) -
        (if e = true ∧ (∃ i : ℤ, 4 ^ i * x ≤ 5 * v ∧ 4 * v < 4 ^ i * x) ∧
          (∃ j : ℤ, 2 * 3 ^ j * y ≤ v ∧ 5 * v < 12 * 3 ^ j * y) then 1 else 0)
  let lb (v : ℚ) (q : Bool) (a b : Bool × ℚ) : ℚ :=
    max (3 / 4 * v) (max ((if q = a.1 then 4 else 6) * a.2) ((if q = b.1 then 4 else 6) * b.2))
  let sol (e : Bool) (x y : ℚ) : Prop :=
    ∃ s : ℕ × ℕ → Bool × ℚ,
      (∀ i j, 1 ≤ i + j → i + j ≤ 5 →
        let v : ℚ := 1 / (5 ^ i * 7 ^ j); ∃ d p4, tg x y (if i = 0 then e else true) v d p4 ∧
        3 / 4 * v ≤ (s (i, j)).2 ∧ (s (i, j)).2 ≤ v ∧ sc x y (s (i, j)).1 d (s (i, j)).2 ∧
        (i + j < 5 → let a := s (i + 1, j); let b := s (i, j + 1); let r := s (i, j)
          lb v r.1 a b ≤ r.2 ∧ (∀ w, lb v r.1 a b ≤ w → sc x y r.1 d w → r.2 ≤ w) ∧
          (r.1 ≠ p4 → ∀ w, lb v p4 a b ≤ w → w ≤ v → ¬ sc x y p4 d w))) ∧
      ∃ d p4, tg x y e 1 d p4 ∧ ∀ q w, lb 1 q (s (1, 0)) (s (0, 1)) ≤ w → w ≤ 1 → ¬ sc x y q d w
  ∀ e x y, 320 / 343 < x → x ≤ 4096 / 4375 → 27 / 50 < y → y ≤ 2187 / 3500 → ¬ sol e x y

def H3 : Prop :=
  let sc (x y : ℚ) (p : Bool) (d : ℤ) (w : ℚ) : Prop :=
    ∃ a b : ℤ, a + b + (if p then 1 else 0) = d ∧
      let t := if p then w / 2 else w
      4 ^ a * x ≤ t ∧ t < 4 ^ (a + 1) * x ∧ 3 ^ b * y ≤ t ∧ t < 3 ^ (b + 1) * y
  let tg (x y : ℚ) (e : Bool) (v : ℚ) (d : ℤ) (p4 : Bool) : Prop :=
    ∃ a b : ℤ, 4 ^ a * x ≤ v ∧ v < 4 ^ (a + 1) * x ∧ 3 ^ b * y ≤ v ∧ v < 3 ^ (b + 1) * y ∧
      p4 = decide (2 * 4 ^ a * x ≤ v) ∧
      d = a + b + (if 2 * 4 ^ a * x ≤ v ∧ 2 * 3 ^ b * y ≤ v then 1 else 0) -
        (if e = true ∧ (∃ i : ℤ, 4 ^ i * x ≤ 5 * v ∧ 4 * v < 4 ^ i * x) ∧
          (∃ j : ℤ, 2 * 3 ^ j * y ≤ v ∧ 5 * v < 12 * 3 ^ j * y) then 1 else 0)
  let lb (v : ℚ) (q : Bool) (a b : Bool × ℚ) : ℚ :=
    max (3 / 4 * v) (max ((if q = a.1 then 4 else 6) * a.2) ((if q = b.1 then 4 else 6) * b.2))
  let sol (e : Bool) (x y : ℚ) : Prop :=
    ∃ s : ℕ × ℕ → Bool × ℚ,
      (∀ i j, 1 ≤ i + j → i + j ≤ 5 →
        let v : ℚ := 1 / (5 ^ i * 7 ^ j); ∃ d p4, tg x y (if i = 0 then e else true) v d p4 ∧
        3 / 4 * v ≤ (s (i, j)).2 ∧ (s (i, j)).2 ≤ v ∧ sc x y (s (i, j)).1 d (s (i, j)).2 ∧
        (i + j < 5 → let a := s (i + 1, j); let b := s (i, j + 1); let r := s (i, j)
          lb v r.1 a b ≤ r.2 ∧ (∀ w, lb v r.1 a b ≤ w → sc x y r.1 d w → r.2 ≤ w) ∧
          (r.1 ≠ p4 → ∀ w, lb v p4 a b ≤ w → w ≤ v → ¬ sc x y p4 d w))) ∧
      ∃ d p4, tg x y e 1 d p4 ∧ ∀ q w, lb 1 q (s (1, 0)) (s (0, 1)) ≤ w → w ≤ 1 → ¬ sc x y q d w
  ∀ e x y, 4096 / 4375 < x → x ≤ 8192 / 8575 → 27 / 50 < y → y ≤ 2187 / 3500 → ¬ sol e x y

def H4 : Prop :=
  let sc (x y : ℚ) (p : Bool) (d : ℤ) (w : ℚ) : Prop :=
    ∃ a b : ℤ, a + b + (if p then 1 else 0) = d ∧
      let t := if p then w / 2 else w
      4 ^ a * x ≤ t ∧ t < 4 ^ (a + 1) * x ∧ 3 ^ b * y ≤ t ∧ t < 3 ^ (b + 1) * y
  let tg (x y : ℚ) (e : Bool) (v : ℚ) (d : ℤ) (p4 : Bool) : Prop :=
    ∃ a b : ℤ, 4 ^ a * x ≤ v ∧ v < 4 ^ (a + 1) * x ∧ 3 ^ b * y ≤ v ∧ v < 3 ^ (b + 1) * y ∧
      p4 = decide (2 * 4 ^ a * x ≤ v) ∧
      d = a + b + (if 2 * 4 ^ a * x ≤ v ∧ 2 * 3 ^ b * y ≤ v then 1 else 0) -
        (if e = true ∧ (∃ i : ℤ, 4 ^ i * x ≤ 5 * v ∧ 4 * v < 4 ^ i * x) ∧
          (∃ j : ℤ, 2 * 3 ^ j * y ≤ v ∧ 5 * v < 12 * 3 ^ j * y) then 1 else 0)
  let lb (v : ℚ) (q : Bool) (a b : Bool × ℚ) : ℚ :=
    max (3 / 4 * v) (max ((if q = a.1 then 4 else 6) * a.2) ((if q = b.1 then 4 else 6) * b.2))
  let sol (e : Bool) (x y : ℚ) : Prop :=
    ∃ s : ℕ × ℕ → Bool × ℚ,
      (∀ i j, 1 ≤ i + j → i + j ≤ 5 →
        let v : ℚ := 1 / (5 ^ i * 7 ^ j); ∃ d p4, tg x y (if i = 0 then e else true) v d p4 ∧
        3 / 4 * v ≤ (s (i, j)).2 ∧ (s (i, j)).2 ≤ v ∧ sc x y (s (i, j)).1 d (s (i, j)).2 ∧
        (i + j < 5 → let a := s (i + 1, j); let b := s (i, j + 1); let r := s (i, j)
          lb v r.1 a b ≤ r.2 ∧ (∀ w, lb v r.1 a b ≤ w → sc x y r.1 d w → r.2 ≤ w) ∧
          (r.1 ≠ p4 → ∀ w, lb v p4 a b ≤ w → w ≤ v → ¬ sc x y p4 d w))) ∧
      ∃ d p4, tg x y e 1 d p4 ∧ ∀ q w, lb 1 q (s (1, 0)) (s (0, 1)) ≤ w → w ≤ 1 → ¬ sc x y q d w
  ∀ e x y, 8192 / 8575 < x → x ≤ 1 → 27 / 50 < y → y ≤ 2187 / 3500 → ¬ sol e x y

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 e x y hxlo hxhi hylo hyhi hsol
  by_cases hcx1 : x ≤ 320 / 343
  · exact h1 e x y hxlo hcx1 hylo hyhi hsol
  · have hcx1' : 320 / 343 < x := lt_of_not_ge hcx1
    by_cases hcx2 : x ≤ 4096 / 4375
    · exact h2 e x y hcx1' hcx2 hylo hyhi hsol
    · have hcx2' : 4096 / 4375 < x := lt_of_not_ge hcx2
      by_cases hcx3 : x ≤ 8192 / 8575
      · exact h3 e x y hcx2' hcx3 hylo hyhi hsol
      · have hcx3' : 8192 / 8575 < x := lt_of_not_ge hcx3
        exact h4 e x y hcx3' hxhi hylo hyhi hsol

end OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1

import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3.R1
-- Credit: @benfavre
-- H2 := ∀ a b : ℚ[X],     (let K := AlgebraicClosure ℚ      ∃ α β γ δ : K, α * δ - β * γ ≠ 0 ∧        let n := C α + C β * X        let d := C γ + C δ * X        let H := n ^ 20 - 228 * n ^ 15 * d ^ 5 + 494 * n ^ 10 * d ^ 10 + 228 * n ^ 5 * d ^ 15 + d ^ 20        let T := n ^ 30 + 522 * n ^ 25 * d ^ 5 - 10005 * n ^ 20 * d ^ 10 -          10005 * n ^ 10 * d ^ 20 - 522 * n ^ 5 * d ^ 25 + d ^ 30        a.map (algebraMap ℚ K) = C (-1 / 48) * H ∧ b.map (algebraMap ℚ K) = C (1 / 864) * T) →     let K := AlgebraicClosure ℚ     ∃ x y z w : K[X], ∀ t : ℚ, 4 * a.eval t ^ 3 + 27 * b.eval t ^ 2 ≠ 0 →       let E : WeierstrassCurve ℚ := ⟨0,0,0,a.eval t,b.eval t⟩       let V := (E.baseChange K).toAffine       let u := algebraMap ℚ K t       ∃ (h : V.Nonsingular (x.eval u) (y.eval u)) (k : V.Nonsingular (z.eval u) (w.eval u)),         (5 : ℕ) • Affine.Point.some _ _ h = 0 ∧ (5 : ℕ) • Affine.Point.some _ _ k = 0 ∧           ∀ n : ℕ, n • Affine.Point.some _ _ h ≠ Affine.Point.some _ _ k

open Polynomial WeierstrassCurve
open scoped Classical

namespace HasseWeilKleinSections

section Polys

variable {R : Type} [CommRing R]

private def Hnum (u v : R) : R :=
  u ^ 20 - 228 * u ^ 15 * v ^ 5 + 494 * u ^ 10 * v ^ 10 + 228 * u ^ 5 * v ^ 15 + v ^ 20

private def Tnum (u v : R) : R :=
  u ^ 30 + 522 * u ^ 25 * v ^ 5 - 10005 * u ^ 20 * v ^ 10 -
    10005 * u ^ 10 * v ^ 20 - 522 * u ^ 5 * v ^ 25 + v ^ 30

private def Fnum (u v : R) : R :=
  u * v * (u ^ 10 + 11 * u ^ 5 * v ^ 5 - v ^ 10)

private def X1num (u v : R) : R :=
  v ^ 10 + 12 * u * v ^ 9 + 24 * u ^ 2 * v ^ 8 + 36 * u ^ 3 * v ^ 7 + 60 * u ^ 4 * v ^ 6 +
    30 * u ^ 5 * v ^ 5 + 24 * u ^ 6 * v ^ 4 - 12 * u ^ 7 * v ^ 3 + 12 * u ^ 8 * v ^ 2 + u ^ 10

private def Y1num (u v : R) : R :=
  u * v ^ 14 + 4 * u ^ 2 * v ^ 13 + 9 * u ^ 3 * v ^ 12 + 15 * u ^ 4 * v ^ 11 +
    25 * u ^ 5 * v ^ 10 + 29 * u ^ 6 * v ^ 9 + 21 * u ^ 7 * v ^ 8 + 6 * u ^ 8 * v ^ 7 +
    5 * u ^ 9 * v ^ 6 + 4 * u ^ 11 * v ^ 4 + u ^ 12 * v ^ 3 + u ^ 13 * v ^ 2

private def X2num (u v : R) : R :=
  v ^ 10 + 12 * u ^ 2 * v ^ 8 + 12 * u ^ 3 * v ^ 7 + 24 * u ^ 4 * v ^ 6 - 30 * u ^ 5 * v ^ 5 +
    60 * u ^ 6 * v ^ 4 - 36 * u ^ 7 * v ^ 3 + 24 * u ^ 8 * v ^ 2 - 12 * u ^ 9 * v + u ^ 10

private def Y2num (u v : R) : R :=
  u ^ 2 * v ^ 13 - u ^ 3 * v ^ 12 + 4 * u ^ 4 * v ^ 11 + 5 * u ^ 6 * v ^ 9 -
    6 * u ^ 7 * v ^ 8 + 21 * u ^ 8 * v ^ 7 - 29 * u ^ 9 * v ^ 6 + 25 * u ^ 10 * v ^ 5 -
    15 * u ^ 11 * v ^ 4 + 9 * u ^ 12 * v ^ 3 - 4 * u ^ 13 * v ^ 2 + u ^ 14 * v

private lemma id_disc (u v : R) : Hnum u v ^ 3 - Tnum u v ^ 2 = -1728 * Fnum u v ^ 5 := by
  simp only [Hnum, Tnum, Fnum]
  ring

private lemma id_eq1 (u v : R) :
    432 * Y1num u v ^ 2 = X1num u v ^ 3 - 3 * Hnum u v * X1num u v + 2 * Tnum u v := by
  simp only [Hnum, Tnum, X1num, Y1num]
  ring

private lemma id_eq2 (u v : R) :
    432 * Y2num u v ^ 2 = X2num u v ^ 3 - 3 * Hnum u v * X2num u v + 2 * Tnum u v := by
  simp only [Hnum, Tnum, X2num, Y2num]
  ring

private lemma id_dbl1X (u v : R) :
    (X1num u v ^ 2 - Hnum u v) ^ 2 = 192 * Y1num u v ^ 2 * (X2num u v + 2 * X1num u v) := by
  simp only [Hnum, X1num, Y1num, X2num]
  ring

private lemma id_dbl1Y (u v : R) :
    (X1num u v ^ 2 - Hnum u v) * (X2num u v - X1num u v) + 288 * Y1num u v ^ 2 =
      -288 * Y1num u v * Y2num u v := by
  simp only [Hnum, X1num, Y1num, X2num, Y2num]
  ring

private lemma id_dbl2X (u v : R) :
    (X2num u v ^ 2 - Hnum u v) ^ 2 = 192 * Y2num u v ^ 2 * (X1num u v + 2 * X2num u v) := by
  simp only [Hnum, X1num, X2num, Y2num]
  ring

private lemma id_dbl2Y (u v : R) :
    (X2num u v ^ 2 - Hnum u v) * (X1num u v - X2num u v) + 288 * Y2num u v ^ 2 =
      288 * Y2num u v * Y1num u v := by
  simp only [Hnum, X1num, Y1num, X2num, Y2num]
  ring

private lemma id_Y1_dvd (u v : R) :
    Fnum u v ^ 2 = Y1num u v *
      (u * v ^ 8 - 4 * u ^ 2 * v ^ 7 + 7 * u ^ 3 * v ^ 6 - 7 * u ^ 4 * v ^ 5 +
        7 * u ^ 6 * v ^ 3 - 3 * u ^ 7 * v ^ 2 - u ^ 8 * v + u ^ 9) := by
  simp only [Fnum, Y1num]
  ring

private lemma id_Y2_dvd (u v : R) :
    Fnum u v ^ 2 = Y2num u v *
      (v ^ 9 + u * v ^ 8 - 3 * u ^ 2 * v ^ 7 - 7 * u ^ 3 * v ^ 6 +
        7 * u ^ 5 * v ^ 4 + 7 * u ^ 6 * v ^ 3 + 4 * u ^ 7 * v ^ 2 + u ^ 8 * v) := by
  simp only [Fnum, Y2num]
  ring

private lemma id_D1_dvd (ζ u v : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    60 * Fnum u v ^ 2 = (X1num (ζ * u) v - X1num u v) *
      ((-4 - 3 * ζ - 2 * ζ ^ 2 - ζ ^ 3) * u * v ^ 13 +
       (6 + 12 * ζ + 8 * ζ ^ 2 + 4 * ζ ^ 3) * u ^ 2 * v ^ 12 +
       (2 - 16 * ζ - 14 * ζ ^ 2 - 7 * ζ ^ 3) * u ^ 3 * v ^ 11 +
       (-7 + 6 * ζ + 19 * ζ ^ 2 + 12 * ζ ^ 3) * u ^ 4 * v ^ 10 +
       (20 + 15 * ζ - 15 * ζ ^ 2 - 20 * ζ ^ 3) * u ^ 5 * v ^ 9 +
       (4 - 22 * ζ + 2 * ζ ^ 2 + 26 * ζ ^ 3) * u ^ 6 * v ^ 8 +
       (-11 - 22 * ζ + 2 * ζ ^ 2 - 24 * ζ ^ 3) * u ^ 7 * v ^ 7 +
       (-57 + 31 * ζ - 26 * ζ ^ 2 - 13 * ζ ^ 3) * u ^ 8 * v ^ 6 +
       (22 + 24 * ζ + 26 * ζ ^ 2 + 48 * ζ ^ 3) * u ^ 9 * v ^ 5 +
       (15 - 20 * ζ + 20 * ζ ^ 2 - 15 * ζ ^ 3) * u ^ 10 * v ^ 4 +
       (-26 - 7 * ζ - 13 * ζ ^ 2 - 19 * ζ ^ 3) * u ^ 11 * v ^ 3 +
       (4 + 8 * ζ - 3 * ζ ^ 2 + 11 * ζ ^ 3) * u ^ 12 * v ^ 2 +
       (3 + ζ + 4 * ζ ^ 2 + 2 * ζ ^ 3) * u ^ 13 * v +
       (-3 - ζ + ζ ^ 2 - 2 * ζ ^ 3) * u ^ 14) := by
  simp only [Fnum, X1num]
  linear_combination
    (12 * u ^ 2 * v ^ 22 + (-24 + 24 * ζ) * u ^ 3 * v ^ 21 +
     (24 - 60 * ζ + 36 * ζ ^ 2) * u ^ 4 * v ^ 20 +
     (-60 + 84 * ζ - 84 * ζ ^ 2 + 60 * ζ ^ 3) * u ^ 5 * v ^ 19 +
     (384 - 246 * ζ + 42 * ζ ^ 2 - 210 * ζ ^ 3 + 30 * ζ ^ 4) * u ^ 6 * v ^ 18 +
     (-840 + 432 * ζ - 108 * ζ ^ 2 + 324 * ζ ^ 3 - 96 * ζ ^ 4 + 24 * ζ ^ 5) * u ^ 7 * v ^ 17 +
     (516 - 432 * ζ + 552 * ζ ^ 2 - 618 * ζ ^ 3 + 102 * ζ ^ 4 - 108 * ζ ^ 5 - 12 * ζ ^ 6) * u ^ 8 * v ^ 16 +
     (114 + 138 * ζ - 1338 * ζ ^ 2 + 918 * ζ ^ 3 - 132 * ζ ^ 4 + 228 * ζ ^ 5 + 60 * ζ ^ 6 + 12 * ζ ^ 7) * u ^ 9 * v ^ 15 +
     (-780 + 366 * ζ + 1644 * ζ ^ 2 - 1110 * ζ ^ 3 + 480 * ζ ^ 4 - 420 * ζ ^ 5 - 132 * ζ ^ 6 - 48 * ζ ^ 7) * u ^ 10 * v ^ 14 +
     (-1300 + 685 * ζ - 323 * ζ ^ 2 + 1309 * ζ ^ 3 - 1271 * ζ ^ 4 + 584 * ζ ^ 5 + 229 * ζ ^ 6 + 85 * ζ ^ 7 + ζ ^ 8 + ζ ^ 9) * u ^ 11 * v ^ 13 +
     (4008 - 2820 * ζ - 1240 * ζ ^ 2 + 548 * ζ ^ 3 + 1808 * ζ ^ 4 - 402 * ζ ^ 5 - 318 * ζ ^ 6 - 148 * ζ ^ 7 - 4 * ζ ^ 8 - 4 * ζ ^ 9) * u ^ 12 * v ^ 12 +
     (-496 + 1926 * ζ + 80 * ζ ^ 2 - 1355 * ζ ^ 3 - 575 * ζ ^ 4 - 70 * ζ ^ 5 + 234 * ζ ^ 6 + 242 * ζ ^ 7 + 7 * ζ ^ 8 + 7 * ζ ^ 9) * u ^ 13 * v ^ 11 +
     (-439 + 625 * ζ + 589 * ζ ^ 2 + 365 * ζ ^ 3 - 1740 * ζ ^ 4 + 905 * ζ ^ 5 + 13 * ζ ^ 6 - 299 * ζ ^ 7 - 7 * ζ ^ 8 - 12 * ζ ^ 9) * u ^ 14 * v ^ 10 +
     (170 - 899 * ζ + 1434 * ζ ^ 2 - 1055 * ζ ^ 3 + 1550 * ζ ^ 4 - 1000 * ζ ^ 5 - 473 * ζ ^ 6 + 258 * ζ ^ 7 - 5 * ζ ^ 8 + 20 * ζ ^ 9) * u ^ 15 * v ^ 9 +
     (-1088 + 952 * ζ - 336 * ζ ^ 2 - 564 * ζ ^ 3 + 736 * ζ ^ 4 - 584 * ζ ^ 5 + 706 * ζ ^ 6 + 180 * ζ ^ 7 + 24 * ζ ^ 8 - 26 * ζ ^ 9) * u ^ 16 * v ^ 8 +
     (961 - 359 * ζ - 654 * ζ ^ 2 + 814 * ζ ^ 3 - 906 * ζ ^ 4 + 889 * ζ ^ 5 + 73 * ζ ^ 6 - 552 * ζ ^ 7 - 26 * ζ ^ 8 + 24 * ζ ^ 9) * u ^ 17 * v ^ 7 +
     (441 - 404 * ζ + 441 * ζ ^ 2 - 239 * ζ ^ 3 - 59 * ζ ^ 4 + 231 * ζ ^ 5 - 560 * ζ ^ 6 + 123 * ζ ^ 7 + 13 * ζ ^ 8 + 13 * ζ ^ 9) * u ^ 18 * v ^ 6 +
     (-356 + 194 * ζ + 194 * ζ ^ 2 - 356 * ζ ^ 3 + 324 * ζ ^ 4 - 266 * ζ ^ 5 + 62 * ζ ^ 6 + 230 * ζ ^ 7 + 22 * ζ ^ 8 - 48 * ζ ^ 9) * u ^ 19 * v ^ 5 +
     (-45 + 85 * ζ - 80 * ζ ^ 2 + 85 * ζ ^ 3 - 45 * ζ ^ 4 - 45 * ζ ^ 5 + 157 * ζ ^ 6 - 92 * ζ ^ 7 - 35 * ζ ^ 8 + 15 * ζ ^ 9) * u ^ 20 * v ^ 4 +
     (46 - 29 * ζ + 6 * ζ ^ 2 + 6 * ζ ^ 3 - 29 * ζ ^ 4 + 46 * ζ ^ 5 - 29 * ζ ^ 6 - 30 * ζ ^ 7 - 6 * ζ ^ 8 + 19 * ζ ^ 9) * u ^ 21 * v ^ 3 +
     (28 - 32 * ζ + 13 * ζ ^ 2 - 22 * ζ ^ 3 + 13 * ζ ^ 4 + 28 * ζ ^ 5 - 32 * ζ ^ 6 + 13 * ζ ^ 7 + 14 * ζ ^ 8 - 11 * ζ ^ 9) * u ^ 22 * v ^ 2 +
     (3 - 2 * ζ + 3 * ζ ^ 2 - 2 * ζ ^ 3 - 2 * ζ ^ 4 + 3 * ζ ^ 5 - 2 * ζ ^ 6 + 3 * ζ ^ 7 - 2 * ζ ^ 8 - 2 * ζ ^ 9) * u ^ 23 * v +
     (-3 + 2 * ζ + 2 * ζ ^ 2 - 3 * ζ ^ 3 + 2 * ζ ^ 4 - 3 * ζ ^ 5 + 2 * ζ ^ 6 + 2 * ζ ^ 7 - 3 * ζ ^ 8 + 2 * ζ ^ 9) * u ^ 24) * hζ

private lemma id_D2_dvd (ζ u v : R) (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    12 * Fnum u v ^ 2 = (X1num (ζ * u) v - X2num u v) *
      ((-1 - ζ - ζ ^ 2 - ζ ^ 3) * u * v ^ 13 +
       (-2 + ζ ^ 3) * u ^ 2 * v ^ 12 +
       (4 + 5 * ζ + 5 * ζ ^ 2 + 5 * ζ ^ 3) * u ^ 3 * v ^ 11 +
       (10 + 5 * ζ + 5 * ζ ^ 2) * u ^ 4 * v ^ 10 +
       (-10 * ζ - 10 * ζ ^ 2 - 15 * ζ ^ 3) * u ^ 5 * v ^ 9 +
       (-14 - 14 * ζ - 14 * ζ ^ 2 - 4 * ζ ^ 3) * u ^ 6 * v ^ 8 +
       (-3 + 14 * ζ ^ 3) * u ^ 7 * v ^ 7 +
       (-4 + 10 * ζ + 10 * ζ ^ 2 + 10 * ζ ^ 3) * u ^ 8 * v ^ 6 +
       (-5 + 10 * ζ + 10 * ζ ^ 2) * u ^ 9 * v ^ 5 +
       (5 * ζ + 5 * ζ ^ 2 - 5 * ζ ^ 3) * u ^ 10 * v ^ 4 +
       (1 + ζ + ζ ^ 2 - 4 * ζ ^ 3) * u ^ 11 * v ^ 3 +
       (2 - ζ ^ 3) * u ^ 12 * v ^ 2 + u ^ 13 * v) := by
  simp only [Fnum, X1num, X2num]
  linear_combination
    (12 * u ^ 2 * v ^ 22 + (-12 + 24 * ζ) * u ^ 3 * v ^ 21 +
     (-36 - 24 * ζ + 36 * ζ ^ 2) * u ^ 4 * v ^ 20 +
     (-84 * ζ - 36 * ζ ^ 2 + 60 * ζ ^ 3) * u ^ 5 * v ^ 19 +
     (150 - 120 * ζ ^ 2 - 60 * ζ ^ 3 + 30 * ζ ^ 4) * u ^ 6 * v ^ 18 +
     (-48 + 216 * ζ - 270 * ζ ^ 3 - 30 * ζ ^ 4 + 24 * ζ ^ 5) * u ^ 7 * v ^ 17 +
     (-132 - 114 * ζ + 300 * ζ ^ 2 - 126 * ζ ^ 4 - 24 * ζ ^ 5 - 12 * ζ ^ 6) * u ^ 8 * v ^ 16 +
     (-216 - 18 * ζ - 96 * ζ ^ 2 + 714 * ζ ^ 3 - 132 * ζ ^ 5 + 12 * ζ ^ 6 + 12 * ζ ^ 7) * u ^ 9 * v ^ 15 +
     (276 * ζ - 84 * ζ ^ 2 + 54 * ζ ^ 3 + 354 * ζ ^ 4 + 72 * ζ ^ 6 - 12 * ζ ^ 7) * u ^ 10 * v ^ 14 +
     (-1 + 60 * ζ ^ 2 - 432 * ζ ^ 3 + 13 * ζ ^ 4 + 419 * ζ ^ 5 - 60 * ζ ^ 7 + ζ ^ 9) * u ^ 11 * v ^ 13 +
     (712 - 724 * ζ + 61 * ζ ^ 3 - 241 * ζ ^ 4 + 154 * ζ ^ 5 - 238 * ζ ^ 6 + ζ ^ 8 - ζ ^ 9) * u ^ 12 * v ^ 12 +
     (220 - 23 * ζ - 89 * ζ ^ 4 - 452 * ζ ^ 5 - 107 * ζ ^ 6 + 180 * ζ ^ 7 - 5 * ζ ^ 9) * u ^ 13 * v ^ 11 +
     (-272 + 481 * ζ - 36 * ζ ^ 2 - 209 * ζ ^ 3 - 398 * ζ ^ 5 + 283 * ζ ^ 6 + 48 * ζ ^ 7 - 5 * ζ ^ 8) * u ^ 14 * v ^ 10 +
     (272 * ζ - 24 * ζ ^ 2 - 269 * ζ ^ 3 - 39 * ζ ^ 4 + 278 * ζ ^ 6 - 168 * ζ ^ 7 - 5 * ζ ^ 8 + 15 * ζ ^ 9) * u ^ 15 * v ^ 9 +
     (136 - 308 * ζ ^ 3 + 52 * ζ ^ 4 + 226 * ζ ^ 5 - 120 * ζ ^ 7 + 10 * ζ ^ 8 + 4 * ζ ^ 9) * u ^ 16 * v ^ 8 +
     (213 - 213 * ζ - 136 * ζ ^ 3 + 76 * ζ ^ 4 + 213 * ζ ^ 5 - 177 * ζ ^ 6 + 14 * ζ ^ 8 - 14 * ζ ^ 9) * u ^ 17 * v ^ 7 +
     (110 - 136 * ζ + 26 * ζ ^ 4 + 80 * ζ ^ 5 - 154 * ζ ^ 6 + 60 * ζ ^ 7 - 10 * ζ ^ 9) * u ^ 18 * v ^ 6 +
     (7 - 33 * ζ + 26 * ζ ^ 3 + 7 * ζ ^ 5 - 57 * ζ ^ 6 + 48 * ζ ^ 7 - 10 * ζ ^ 8) * u ^ 19 * v ^ 5 +
     (-7 * ζ + 26 * ζ ^ 3 - 19 * ζ ^ 4 - 7 * ζ ^ 6 + 12 * ζ ^ 7 - 10 * ζ ^ 8 + 5 * ζ ^ 9) * u ^ 20 * v ^ 4 +
     (1 + 7 * ζ ^ 3 - 8 * ζ ^ 4 + ζ ^ 5 - 5 * ζ ^ 8 + 4 * ζ ^ 9) * u ^ 21 * v ^ 3 +
     (2 - 2 * ζ - ζ ^ 3 + ζ ^ 4 + 2 * ζ ^ 5 - 2 * ζ ^ 6 - ζ ^ 8 + ζ ^ 9) * u ^ 22 * v ^ 2 +
     (1 - ζ + ζ ^ 5 - ζ ^ 6) * u ^ 23 * v) * hζ

end Polys

section Fiber

variable {K : Type} [Field K]

private lemma eval_X1num (p q : K[X]) (r : K) :
    (X1num p q).eval r = X1num (p.eval r) (q.eval r) := by
  simp only [X1num, eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat]

private lemma eval_Y1num (p q : K[X]) (r : K) :
    (Y1num p q).eval r = Y1num (p.eval r) (q.eval r) := by
  simp only [Y1num, eval_add, eval_mul, eval_pow, eval_ofNat]

private lemma eval_Hnum (p q : K[X]) (r : K) :
    (Hnum p q).eval r = Hnum (p.eval r) (q.eval r) := by
  simp only [Hnum, eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat]

private lemma eval_Tnum (p q : K[X]) (r : K) :
    (Tnum p q).eval r = Tnum (p.eval r) (q.eval r) := by
  simp only [Tnum, eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat]

private lemma five_torsion_on_short [CharZero K] {V : WeierstrassCurve.Affine K} {u v : K}
    (ha1 : V.a₁ = 0) (ha2 : V.a₂ = 0) (ha3 : V.a₃ = 0)
    (ha4 : V.a₄ = (-1 / 48 : K) * Hnum u v) (ha6 : V.a₆ = (1 / 864 : K) * Tnum u v)
    (hf : Fnum u v ≠ 0) :
    ∃ (h1 : V.Nonsingular (X1num u v / 12) (Y1num u v / 2))
      (h2 : V.Nonsingular (X2num u v / 12) (Y2num u v / 2)),
      Affine.Point.some _ _ h1 + Affine.Point.some _ _ h1 = Affine.Point.some _ _ h2 ∧
      Affine.Point.some _ _ h2 + Affine.Point.some _ _ h2 = -Affine.Point.some _ _ h1 ∧
      (5 : ℕ) • Affine.Point.some _ _ h1 = 0 := by
  have hy1_ne : Y1num u v ≠ 0 := by
    intro h0
    have := id_Y1_dvd u v
    rw [h0, zero_mul] at this
    exact pow_ne_zero 2 hf this
  have hy2_ne : Y2num u v ≠ 0 := by
    intro h0
    have := id_Y2_dvd u v
    rw [h0, zero_mul] at this
    exact pow_ne_zero 2 hf this
  have heq1 : V.Equation (X1num u v / 12) (Y1num u v / 2) := by
    rw [Affine.equation_iff, ha1, ha2, ha3, ha4, ha6]
    have h := id_eq1 u v
    linear_combination h / 1728
  have heq2 : V.Equation (X2num u v / 12) (Y2num u v / 2) := by
    rw [Affine.equation_iff, ha1, ha2, ha3, ha4, ha6]
    have h := id_eq2 u v
    linear_combination h / 1728
  have h1 : V.Nonsingular (X1num u v / 12) (Y1num u v / 2) := by
    rw [Affine.nonsingular_iff', ha1, ha3]
    refine ⟨heq1, Or.inr ?_⟩
    simpa using hy1_ne
  have h2 : V.Nonsingular (X2num u v / 12) (Y2num u v / 2) := by
    rw [Affine.nonsingular_iff', ha1, ha3]
    refine ⟨heq2, Or.inr ?_⟩
    simpa using hy2_ne
  have hny1 : Y1num u v / 2 ≠ V.negY (X1num u v / 12) (Y1num u v / 2) := by
    simp only [Affine.negY, ha1, ha3]
    intro h0
    apply hy1_ne
    linear_combination h0
  have hny2 : Y2num u v / 2 ≠ V.negY (X2num u v / 12) (Y2num u v / 2) := by
    simp only [Affine.negY, ha1, ha3]
    intro h0
    apply hy2_ne
    linear_combination h0
  have hsl1 : V.slope (X1num u v / 12) (X1num u v / 12) (Y1num u v / 2) (Y1num u v / 2) =
      (X1num u v ^ 2 - Hnum u v) / (48 * Y1num u v) := by
    rw [Affine.slope_of_Y_ne rfl hny1]
    simp only [Affine.negY, ha1, ha2, ha3, ha4]
    have hden : Y1num u v / 2 - (-(Y1num u v / 2) - 0 * (X1num u v / 12) - 0) = Y1num u v := by ring
    rw [hden]
    field_simp [hy1_ne]
    ring
  have hsl2 : V.slope (X2num u v / 12) (X2num u v / 12) (Y2num u v / 2) (Y2num u v / 2) =
      (X2num u v ^ 2 - Hnum u v) / (48 * Y2num u v) := by
    rw [Affine.slope_of_Y_ne rfl hny2]
    simp only [Affine.negY, ha1, ha2, ha3, ha4]
    have hden : Y2num u v / 2 - (-(Y2num u v / 2) - 0 * (X2num u v / 12) - 0) = Y2num u v := by ring
    rw [hden]
    field_simp [hy2_ne]
    ring
  have hdbl1 : Affine.Point.some _ _ h1 + Affine.Point.some _ _ h1 = Affine.Point.some _ _ h2 := by
    rw [Affine.Point.add_self_of_Y_ne hny1, Affine.Point.some.injEq]
    constructor
    · rw [hsl1, Affine.addX, ha1, ha2]
      field_simp [hy1_ne]
      linear_combination 12 * id_dbl1X u v
    · rw [Affine.addY, Affine.negY, Affine.negAddY, hsl1, Affine.addX, ha1, ha2, ha3]
      have hx : ((X1num u v ^ 2 - Hnum u v) / (48 * Y1num u v)) ^ 2 +
          0 * ((X1num u v ^ 2 - Hnum u v) / (48 * Y1num u v)) - 0 -
          X1num u v / 12 - X1num u v / 12 = X2num u v / 12 := by
        field_simp [hy1_ne]
        linear_combination 12 * id_dbl1X u v
      rw [hx]
      field_simp [hy1_ne]
      linear_combination -2 * id_dbl1Y u v
  have hdbl2 : Affine.Point.some _ _ h2 + Affine.Point.some _ _ h2 = -Affine.Point.some _ _ h1 := by
    rw [Affine.Point.add_self_of_Y_ne hny2, Affine.Point.neg_some, Affine.Point.some.injEq]
    constructor
    · rw [hsl2, Affine.addX, ha1, ha2]
      field_simp [hy2_ne]
      linear_combination 12 * id_dbl2X u v
    · rw [Affine.addY, Affine.negY, Affine.negAddY, hsl2, Affine.addX, Affine.negY, ha1, ha2, ha3]
      have hx : ((X2num u v ^ 2 - Hnum u v) / (48 * Y2num u v)) ^ 2 +
          0 * ((X2num u v ^ 2 - Hnum u v) / (48 * Y2num u v)) - 0 -
          X2num u v / 12 - X2num u v / 12 = X1num u v / 12 := by
        field_simp [hy2_ne]
        linear_combination 12 * id_dbl2X u v
      rw [hx]
      field_simp [hy2_ne]
      linear_combination -2 * id_dbl2Y u v
  have h5 : (5 : ℕ) • Affine.Point.some _ _ h1 = 0 := by
    set P := Affine.Point.some _ _ h1
    set Q := Affine.Point.some _ _ h2
    calc
      (5 : ℕ) • P = ((P + P) + (P + P)) + P := by
        rw [show (5 : ℕ) = 4 + 1 by norm_num, add_nsmul, one_nsmul,
          show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul, two_nsmul, two_nsmul]
      _ = (Q + Q) + P := by rw [hdbl1]
      _ = (-P) + P := by rw [hdbl2]
      _ = 0 := neg_add_cancel P
  exact ⟨h1, h2, hdbl1, hdbl2, h5⟩

end Fiber

end HasseWeilKleinSections

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro a b hklein K
  obtain ⟨α, β, γ, δ, _, ha, hb⟩ := hklein
  let n : K[X] := C α + C β * X
  let d : K[X] := C γ + C δ * X
  have hp5_deg : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : K[X]).degree ≠ 0 := by
    have hnd : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : K[X]).natDegree = 4 := by compute_degree!
    have hne : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : K[X]) ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hnd
      omega
    rw [Polynomial.degree_eq_natDegree hne, hnd]
    decide
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : K[X]) hp5_deg
  have hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    simpa [Polynomial.IsRoot.def] using hζ_root
  have hζ5 : ζ ^ 5 = 1 := by linear_combination (ζ - 1) * hζ
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    rw [h0] at hζ
    norm_num at hζ
  let x : K[X] := C (1 / 12 : K) * HasseWeilKleinSections.X1num n d
  let y : K[X] := C (1 / 2 : K) * HasseWeilKleinSections.Y1num n d
  let z : K[X] := C (1 / 12 : K) * HasseWeilKleinSections.X1num (C ζ * n) d
  let w : K[X] := C (1 / 2 : K) * HasseWeilKleinSections.Y1num (C ζ * n) d
  refine ⟨x, y, z, w, ?_⟩
  intro t hΔ E V u
  set u0 : K := n.eval u
  set v0 : K := d.eval u
  have ha_eval : algebraMap ℚ K (a.eval t) = (-1 / 48 : K) * HasseWeilKleinSections.Hnum u0 v0 := by
    have h1 : algebraMap ℚ K (a.eval t) = (a.map (algebraMap ℚ K)).eval u :=
      (Polynomial.eval_map_apply (f := algebraMap ℚ K) (x := t) (p := a)).symm
    rw [h1, ha]
    change (C (-1 / 48 : K) * HasseWeilKleinSections.Hnum n d).eval u = _
    rw [eval_mul, eval_C, HasseWeilKleinSections.eval_Hnum]
  have hb_eval : algebraMap ℚ K (b.eval t) = (1 / 864 : K) * HasseWeilKleinSections.Tnum u0 v0 := by
    have h1 : algebraMap ℚ K (b.eval t) = (b.map (algebraMap ℚ K)).eval u :=
      (Polynomial.eval_map_apply (f := algebraMap ℚ K) (x := t) (p := b)).symm
    rw [h1, hb]
    change (C (1 / 864 : K) * HasseWeilKleinSections.Tnum n d).eval u = _
    rw [eval_mul, eval_C, HasseWeilKleinSections.eval_Tnum]
  have hF_ne : HasseWeilKleinSections.Fnum u0 v0 ≠ 0 := by
    intro h0
    have hΔK : (4 : K) * (algebraMap ℚ K (a.eval t)) ^ 3 +
        27 * (algebraMap ℚ K (b.eval t)) ^ 2 ≠ 0 := by
      have hcast : algebraMap ℚ K (4 * a.eval t ^ 3 + 27 * b.eval t ^ 2) ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mpr hΔ
      simpa [map_add, map_mul, map_pow, map_ofNat] using hcast
    apply hΔK
    rw [ha_eval, hb_eval]
    have hd := HasseWeilKleinSections.id_disc u0 v0
    rw [h0, zero_pow (by norm_num : 5 ≠ 0), mul_zero] at hd
    linear_combination -hd / 27648
  have ha1 : V.a₁ = 0 := by simp [V, E, WeierstrassCurve.baseChange]
  have ha2 : V.a₂ = 0 := by simp [V, E, WeierstrassCurve.baseChange]
  have ha3 : V.a₃ = 0 := by simp [V, E, WeierstrassCurve.baseChange]
  have ha4 : V.a₄ = (-1 / 48 : K) * HasseWeilKleinSections.Hnum u0 v0 := by
    change algebraMap ℚ K (a.eval t) = _
    exact ha_eval
  have ha6 : V.a₆ = (1 / 864 : K) * HasseWeilKleinSections.Tnum u0 v0 := by
    change algebraMap ℚ K (b.eval t) = _
    exact hb_eval
  obtain ⟨h1, h2, hdbl1, hdbl2, h5_1⟩ :=
    HasseWeilKleinSections.five_torsion_on_short ha1 ha2 ha3 ha4 ha6 hF_ne
  have hHζ : HasseWeilKleinSections.Hnum (ζ * u0) v0 = HasseWeilKleinSections.Hnum u0 v0 := by
    simp only [HasseWeilKleinSections.Hnum]
    have h5 : (ζ * u0) ^ 5 = u0 ^ 5 := by rw [mul_pow, hζ5, one_mul]
    have h10 : (ζ * u0) ^ 10 = u0 ^ 10 := by
      rw [show (10 : ℕ) = 5 * 2 by norm_num, pow_mul, pow_mul, h5]
    have h15 : (ζ * u0) ^ 15 = u0 ^ 15 := by
      rw [show (15 : ℕ) = 5 * 3 by norm_num, pow_mul, pow_mul, h5]
    have h20 : (ζ * u0) ^ 20 = u0 ^ 20 := by
      rw [show (20 : ℕ) = 5 * 4 by norm_num, pow_mul, pow_mul, h5]
    rw [h5, h10, h15, h20]
  have hTζ : HasseWeilKleinSections.Tnum (ζ * u0) v0 = HasseWeilKleinSections.Tnum u0 v0 := by
    simp only [HasseWeilKleinSections.Tnum]
    have h5 : (ζ * u0) ^ 5 = u0 ^ 5 := by rw [mul_pow, hζ5, one_mul]
    have h10 : (ζ * u0) ^ 10 = u0 ^ 10 := by
      rw [show (10 : ℕ) = 5 * 2 by norm_num, pow_mul, pow_mul, h5]
    have h20 : (ζ * u0) ^ 20 = u0 ^ 20 := by
      rw [show (20 : ℕ) = 5 * 4 by norm_num, pow_mul, pow_mul, h5]
    have h25 : (ζ * u0) ^ 25 = u0 ^ 25 := by
      rw [show (25 : ℕ) = 5 * 5 by norm_num, pow_mul, pow_mul, h5]
    have h30 : (ζ * u0) ^ 30 = u0 ^ 30 := by
      rw [show (30 : ℕ) = 5 * 6 by norm_num, pow_mul, pow_mul, h5]
    rw [h5, h10, h20, h25, h30]
  have hFζ_ne : HasseWeilKleinSections.Fnum (ζ * u0) v0 ≠ 0 := by
    have hFeq : HasseWeilKleinSections.Fnum (ζ * u0) v0 = ζ * HasseWeilKleinSections.Fnum u0 v0 := by
      simp only [HasseWeilKleinSections.Fnum]
      have h5 : (ζ * u0) ^ 5 = u0 ^ 5 := by rw [mul_pow, hζ5, one_mul]
      have h10 : (ζ * u0) ^ 10 = u0 ^ 10 := by
        rw [show (10 : ℕ) = 5 * 2 by norm_num, pow_mul, pow_mul, h5]
      rw [h5, h10]
      ring
    rw [hFeq]
    exact mul_ne_zero hζ_ne hF_ne
  obtain ⟨k1, _, _, _, h5_2⟩ :=
    HasseWeilKleinSections.five_torsion_on_short ha1 ha2 ha3
      (ha4.trans (by rw [← hHζ])) (ha6.trans (by rw [← hTζ])) hFζ_ne
  have hx_ev : x.eval u = HasseWeilKleinSections.X1num u0 v0 / 12 := by
    simp only [x, eval_mul, eval_C, HasseWeilKleinSections.eval_X1num]
    ring
  have hy_ev : y.eval u = HasseWeilKleinSections.Y1num u0 v0 / 2 := by
    simp only [y, eval_mul, eval_C, HasseWeilKleinSections.eval_Y1num]
    ring
  have hz_ev : z.eval u = HasseWeilKleinSections.X1num (ζ * u0) v0 / 12 := by
    simp only [z, eval_mul, eval_C, HasseWeilKleinSections.eval_X1num]
    ring
  have hw_ev : w.eval u = HasseWeilKleinSections.Y1num (ζ * u0) v0 / 2 := by
    simp only [w, eval_mul, eval_C, HasseWeilKleinSections.eval_Y1num]
    ring
  have h1' : V.Nonsingular (x.eval u) (y.eval u) := by rwa [hx_ev, hy_ev]
  have k1' : V.Nonsingular (z.eval u) (w.eval u) := by rwa [hz_ev, hw_ev]
  have hPeq : Affine.Point.some _ _ h1' = Affine.Point.some _ _ h1 := by
    rw [Affine.Point.some.injEq]
    exact ⟨hx_ev, hy_ev⟩
  have hQeq : Affine.Point.some _ _ k1' = Affine.Point.some _ _ k1 := by
    rw [Affine.Point.some.injEq]
    exact ⟨hz_ev, hw_ev⟩
  refine ⟨h1', k1', ?_, ?_, ?_⟩
  · rw [hPeq]
    exact h5_1
  · rw [hQeq]
    exact h5_2
  · intro m hm
    rw [hPeq, hQeq] at hm
    set P := Affine.Point.some _ _ h1
    set Q := Affine.Point.some _ _ h2
    set P' := Affine.Point.some _ _ k1
    have hD1_ne : HasseWeilKleinSections.X1num (ζ * u0) v0 ≠ HasseWeilKleinSections.X1num u0 v0 := by
      intro h0
      have hd := HasseWeilKleinSections.id_D1_dvd ζ u0 v0 hζ
      rw [h0, sub_self, zero_mul] at hd
      exact mul_ne_zero (by norm_num : (60 : K) ≠ 0) (pow_ne_zero 2 hF_ne) hd
    have hD2_ne : HasseWeilKleinSections.X1num (ζ * u0) v0 ≠ HasseWeilKleinSections.X2num u0 v0 := by
      intro h0
      have hd := HasseWeilKleinSections.id_D2_dvd ζ u0 v0 hζ
      rw [h0, sub_self, zero_mul] at hd
      exact mul_ne_zero (by norm_num : (12 : K) ≠ 0) (pow_ne_zero 2 hF_ne) hd
    have hm_red : m • P = (m % 5) • P := by
      conv_lhs => rw [← Nat.div_add_mod m 5]
      rw [add_nsmul, mul_nsmul, h5_1, smul_zero, zero_add]
    rw [hm_red] at hm
    have hlt : m % 5 < 5 := Nat.mod_lt m (by norm_num)
    interval_cases hmod : m % 5
    · simp only [zero_nsmul] at hm
      exact Affine.Point.some_ne_zero k1 hm.symm
    · simp only [one_nsmul] at hm
      have hx := (Affine.Point.some.injEq ..).mp hm
      apply hD1_ne
      linear_combination -12 * hx.1
    · rw [two_nsmul, hdbl1] at hm
      have hx := (Affine.Point.some.injEq ..).mp hm
      apply hD2_ne
      linear_combination -12 * hx.1
    · have h3P : (3 : ℕ) • P = -Q := by
        apply eq_neg_of_add_eq_zero_left
        rw [← hdbl1, ← two_nsmul, ← add_nsmul]
        exact h5_1
      rw [h3P, Affine.Point.neg_some] at hm
      have hx := (Affine.Point.some.injEq ..).mp hm
      apply hD2_ne
      linear_combination -12 * hx.1
    · have h4P : (4 : ℕ) • P = -P := by
        apply eq_neg_of_add_eq_zero_left
        rwa [← succ_nsmul]
      rw [h4P, Affine.Point.neg_some] at hm
      have hx := (Affine.Point.some.injEq ..).mp hm
      apply hD1_ne
      linear_combination -12 * hx.1

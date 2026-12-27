import OMAStatements.S_mo_508118
import Mathlib

/-!
Proof. No classification of alternative division rings is used. The first Moufang reductions bring
the isotopy to the form `b g(xy) = (b g(x)) g(y)`. If the target is associative, or if `b` commutes
with everything, then `g` itself is multiplicative. Otherwise take `y` with `c = b y - y b` not zero.
Identities of Kleinfeld for the associator show that the square of any nonzero commutator lies in the
nucleus, and the nucleus is the center. Both `c` and `c b`, which is the commutator of `b` with `y b`,
have central squares. Conjugation by an element `u` with central square satisfies
`u s(xy) = (u s(x)) s(y)`, and composing two such conjugations gives an additive bijection with
companion `b`. Composing its inverse with `g` gives the isomorphism of rings.
-/

namespace OMA.mo_508118_proof

universe u

/-- The associator. -/
def aso {A : Type u} [NonAssocRing A] (x y z : A) : A := x * y * z - x * (y * z)

/-- The two alternative laws. -/
structure Alt (A : Type u) [NonAssocRing A] : Prop where
  l : ∀ x y : A, x * x * y = x * (x * y)
  r : ∀ x y : A, y * x * x = y * (x * x)

section
variable {A : Type u} [NonAssocRing A]

theorem aso_add1 (x x' y z : A) : aso (x + x') y z = aso x y z + aso x' y z := by
  simp only [aso, add_mul]; abel
theorem aso_add2 (x y y' z : A) : aso x (y + y') z = aso x y z + aso x y' z := by
  simp only [aso, add_mul, mul_add]; abel
theorem aso_add3 (x y z z' : A) : aso x y (z + z') = aso x y z + aso x y z' := by
  simp only [aso, mul_add]; abel
theorem aso_sub1 (x x' y z : A) : aso (x - x') y z = aso x y z - aso x' y z := by
  simp only [aso, sub_mul]; abel
theorem aso_sub3 (x y z z' : A) : aso x y (z - z') = aso x y z - aso x y z' := by
  simp only [aso, mul_sub]; abel

theorem aso_eq {x y z : A} (h : aso x y z = 0) : x * y * z = x * (y * z) := sub_eq_zero.mp h
theorem aso_of {x y z : A} (h : x * y * z = x * (y * z)) : aso x y z = 0 := sub_eq_zero.mpr h
theorem aso_split (x y z : A) : x * y * z = x * (y * z) + aso x y z := by
  simp only [aso]; abel

theorem Alt.xx (H : Alt A) (x z : A) : aso x x z = 0 := aso_of (H.l x z)
theorem Alt.yy (H : Alt A) (x y : A) : aso x y y = 0 := aso_of (H.r y x)

theorem Alt.s12 (H : Alt A) (x y z : A) : aso x y z = -aso y x z := by
  have h := H.xx (x + y) z
  rw [aso_add1, aso_add2, aso_add2, H.xx, H.xx] at h
  calc aso x y z = (0 + aso x y z + (aso y x z + 0)) - aso y x z := by abel
    _ = -aso y x z := by rw [h]; abel

theorem Alt.s23 (H : Alt A) (x y z : A) : aso x y z = -aso x z y := by
  have h := H.yy x (y + z)
  rw [aso_add3, aso_add2, aso_add2, H.yy, H.yy] at h
  calc aso x y z = (0 + aso x z y + (aso x y z + 0)) - aso x z y := by abel
    _ = -aso x z y := by rw [h]; abel

theorem Alt.cyc (H : Alt A) (x y z : A) : aso x y z = aso y z x := by
  rw [H.s12 x y z, H.s23 y x z, neg_neg]

theorem Alt.xyx (H : Alt A) (x y : A) : aso x y x = 0 := by
  rw [H.s23, H.xx, neg_zero]

theorem pent (w x y z : A) : aso (w * x) y z - aso w (x * y) z + aso w x (y * z) =
    w * aso x y z + aso w x y * z := by
  simp only [aso, mul_sub, sub_mul]; abel

/-- The function of Kleinfeld. -/
def kf (w x y z : A) : A := aso (w * x) y z - x * aso w y z - aso x y z * w

theorem Alt.kf_cyc (H : Alt A) (w x y z : A) : kf w x y z = -kf z w x y := by
  have h0 := pent w x y z
  have h1 := pent x y z w
  rw [H.cyc w (x * y) z, ← H.cyc (y * z) w x] at h0
  rw [H.cyc x (y * z) w, ← H.cyc (z * w) x y] at h1
  simp only [kf]
  rw [H.cyc w y z, H.cyc z x y]
  calc aso (w * x) y z - x * aso y z w - aso x y z * w
      = (aso (w * x) y z - aso (x * y) z w + aso (y * z) w x) +
        (aso (x * y) z w - aso (y * z) w x + aso (z * w) x y) - aso (z * w) x y -
        x * aso y z w - aso x y z * w := by abel
    _ = (w * aso x y z + aso w x y * z) + (x * aso y z w + aso x y z * w) - aso (z * w) x y -
        x * aso y z w - aso x y z * w := by rw [h0, h1]
    _ = -(aso (z * w) x y - w * aso x y z - aso w x y * z) := by abel

theorem Alt.kf_s34 (H : Alt A) (w x y z : A) : kf w x y z = -kf w x z y := by
  simp only [kf]
  rw [H.s23 (w * x) y z, H.s23 w y z, H.s23 x y z]
  simp only [mul_neg, neg_mul]; abel

/-- Transposition of the first two entries. -/
theorem Alt.kf_s12 (H : Alt A) (w x y z : A) : kf w x y z = -kf x w y z := by
  rw [H.kf_cyc w x y z, H.kf_cyc z w x y, H.kf_s34 y z w x, H.kf_cyc x w y z, H.kf_cyc z x w y]

/-- Transposition of the two middle entries. -/
theorem Alt.kf_s23 (H : Alt A) (w x y z : A) : kf w x y z = -kf w y x z := by
  rw [H.kf_cyc w x y z, H.kf_s34 z w x y, H.kf_cyc w y x z]

theorem Alt.kf_yy (H : Alt A) (w x y : A) : kf w x y y = 0 := by
  simp only [kf]; rw [H.yy, H.yy, H.yy, mul_zero, zero_mul]; abel

theorem kf_split (w x y z : A) :
    aso (w * x) y z = kf w x y z + x * aso w y z + aso x y z * w := by
  simp only [kf]; abel

theorem Alt.kf_ww (H : Alt A) (w y z : A) : kf w w y z = 0 := by
  rw [H.kf_cyc, H.kf_cyc, H.kf_yy, neg_zero, neg_zero]

theorem Alt.kf_xx (H : Alt A) (w x z : A) : kf w x x z = 0 := by
  rw [H.kf_cyc, H.kf_yy, neg_zero]

/-- `(x, y, x z) = (x, y, z) x`. -/
theorem Alt.p1 (H : Alt A) (x y z : A) : aso x y (x * z) = aso x y z * x := by
  rw [H.cyc x y (x * z), H.cyc y (x * z) x, kf_split, H.kf_s23, H.kf_ww, H.xx, H.cyc z x y,
    neg_zero, mul_zero, add_zero, zero_add]

/-- `(x, y, z x) = x (x, y, z)`. -/
theorem Alt.p2 (H : Alt A) (x y z : A) : aso x y (z * x) = x * aso x y z := by
  rw [H.cyc x y (z * x), H.cyc y (z * x) x, kf_split, H.kf_xx, H.xx, H.cyc z x y,
    zero_mul, add_zero, zero_add]

theorem Alt.p3 (H : Alt A) (x y z : A) : aso x y (y * z) = aso x y z * y := by
  rw [H.s12, H.p1, H.s12 x y z, neg_mul]

theorem Alt.p4 (H : Alt A) (x y z : A) : aso x y (z * y) = y * aso x y z := by
  rw [H.s12, H.p2, H.s12 x y z, mul_neg]

/-- Right Moufang identity. -/
theorem Alt.rm (H : Alt A) (x a y : A) : x * a * y * a = x * (a * (y * a)) := by
  have h1 : aso (x * a) y a = a * aso y a x := by rw [H.cyc (x * a) y a, H.p4]
  have h2 : aso x a (y * a) = -(a * aso y a x) := by
    rw [H.p4, H.s23 x a y, H.s12 x y a, H.s23 y x a]; simp only [mul_neg, neg_neg]
  rw [aso_split (x * a) y a, aso_split x a (y * a), h1, h2]; abel

/-- Left Moufang identity. -/
theorem Alt.lm (H : Alt A) (a x y : A) : a * (x * (a * y)) = a * x * a * y := by
  have h1 : aso (a * x) a y = -(aso a x y * a) := by
    rw [H.cyc (a * x) a y, H.p1, H.s23 a y x, neg_mul]
  rw [aso_split (a * x) a y, aso_split a x (a * y), h1, H.p1]; abel

theorem Alt.keyA (H : Alt A) (x y z : A) :
    aso x y z * (x * y - y * x) = aso (aso x y z) y x := by
  have h1 : aso x y (aso x z y) = y * (aso x y z * x) - y * aso x y z * x := by
    rw [show aso x z y = x * z * y - x * (z * y) from rfl, aso_sub3, H.p4, H.p1, H.p1, H.p4]
  have h2 : aso (x * y) x y = 0 := by rw [H.cyc, H.p1, H.yy, zero_mul]
  have h3 : kf (x * y) z x y = y * aso x y z * x - y * (aso x y z * x) := by
    rw [H.kf_cyc, H.kf_cyc y, neg_neg]
    simp only [kf]
    rw [H.xx, H.s23 x (x * y) z, H.p1, H.s23 y (x * y) z, H.p2, H.s23 x z y, ← H.cyc x y z]
    simp only [neg_mul, mul_neg]; abel
  have h4 : aso x y (x * y * z) = y * aso x y z * x - y * (aso x y z * x) +
      aso x y z * (x * y) := by
    rw [H.cyc x y (x * y * z), H.cyc y (x * y * z) x, kf_split, h3, h2, H.cyc z x y, mul_zero]
    abel
  have h5 : aso x y (aso x y z) = y * aso x y z * x - y * (aso x y z * x) +
      aso x y z * (x * y) - aso x y z * y * x := by
    rw [show aso x y z = x * y * z - x * (y * z) from rfl, aso_sub3, ← show aso x y z =
      x * y * z - x * (y * z) from rfl, h4, H.p1, H.p3]
  have h6 : aso x y (aso x z y) = -aso x y (aso x y z) := by
    have : aso x z y = 0 - aso x y z := by rw [H.s23 x z y]; abel
    rw [this, aso_sub3]
    have h0 : aso x y (0 : A) = 0 := by simp only [aso, mul_zero, sub_self]
    rw [h0]; abel
  have h7 : aso x y z * (x * y) = aso x y z * y * x := by
    rw [h1, h5] at h6
    calc aso x y z * (x * y) = aso x y z * y * x + (y * (aso x y z * x) - y * aso x y z * x) +
          (y * aso x y z * x - y * (aso x y z * x) + aso x y z * (x * y) - aso x y z * y * x) := by
            abel
      _ = aso x y z * y * x := by rw [h6]; abel
  rw [mul_sub, h7]; rfl

theorem Alt.keyB (H : Alt A) (x y z : A) :
    (x * y - y * x) * aso x y z = -aso (aso x y z) y x := by
  have h2 : aso (x * y) x y = 0 := by rw [H.cyc, H.p1, H.yy, zero_mul]
  have h3 : kf z (x * y) x y = y * (aso x y z * x) - y * aso x y z * x := by
    rw [H.kf_cyc, H.kf_cyc y, neg_neg]
    simp only [kf]
    rw [H.xyx, H.p1, H.p2, H.s23 x z y, ← H.cyc x y z]
    simp only [neg_mul, mul_neg]; abel
  have h4 : aso x y (z * (x * y)) = y * (aso x y z * x) - y * aso x y z * x +
      x * y * aso x y z := by
    rw [H.cyc x y (z * (x * y)), H.cyc y (z * (x * y)) x, kf_split, h3, h2, H.cyc z x y,
      zero_mul]
    abel
  have h5 : aso x y (aso z x y) = y * (x * aso x y z) - (y * (aso x y z * x) -
      y * aso x y z * x + x * y * aso x y z) := by
    rw [show aso z x y = z * x * y - z * (x * y) from rfl, aso_sub3, h4, H.p4, H.p2]
  have h6 : aso x y (aso z x y) = -(y * (aso x y z * x) - y * aso x y z * x) := by
    rw [H.cyc z x y, H.cyc x y (aso x y z)]; simp only [aso]; abel
  have h7 : x * y * aso x y z = y * (x * aso x y z) := by
    rw [h5] at h6
    calc x * y * aso x y z = y * (x * aso x y z) - (y * (aso x y z * x) - y * aso x y z * x) -
          (y * (x * aso x y z) - (y * (aso x y z * x) - y * aso x y z * x + x * y * aso x y z)) := by
            abel
      _ = y * (x * aso x y z) := by rw [h6]; abel
  have h8 : aso (aso x y z) y x = aso y x (aso x y z) := H.cyc _ _ _
  rw [sub_mul, h7, h8]; simp only [aso]; abel

/-- A commutator anticommutes with the associators through its two entries. -/
theorem Alt.key (H : Alt A) (x y z : A) :
    (x * y - y * x) * aso x y z + aso x y z * (x * y - y * x) = 0 := by
  rw [H.keyA, H.keyB]; abel

theorem Alt.sq1 (H : Alt A) (x y z : A) :
    aso ((x * y - y * x) * (x * y - y * x)) x z = 0 := by
  have h : aso (x * y - y * x) x z = aso x y (z * x - x * z) := by
    rw [aso_sub1, aso_sub3, H.cyc (x * y) x z, H.cyc (y * x) x z, H.p1, H.p2, H.p1, H.p2,
      H.s23 x z y]
    simp only [neg_mul, mul_neg]; abel
  rw [kf_split, H.kf_ww, h, zero_add]
  exact H.key x y _

theorem Alt.sq2 (H : Alt A) (x y z : A) :
    aso ((x * y - y * x) * (x * y - y * x)) y z = 0 := by
  have h : (x * y - y * x) * (x * y - y * x) = (y * x - x * y) * (y * x - x * y) := by
    simp only [mul_sub, sub_mul]; abel
  rw [h]; exact H.sq1 y x z

/-- No zero divisors. -/
def Nz (A : Type u) [NonAssocRing A] : Prop := ∀ x y : A, x * y = 0 → x = 0 ∨ y = 0

theorem Alt.e1 (H : Alt A) (n s w z : A) (hs : ∀ t, aso n s t = 0) :
    aso (s * w) z n = aso w z n * s := by
  have h : ∀ t, aso t n s = 0 := fun t => by rw [H.cyc]; exact hs t
  have k : kf s w z n = 0 := by
    rw [H.kf_cyc, H.kf_cyc, H.kf_cyc]
    simp only [kf]
    rw [h, h, h]; simp only [mul_zero, zero_mul]; abel
  have h2 : aso s z n = 0 := by rw [← H.cyc n s z]; exact hs z
  rw [kf_split, k, h2, mul_zero]; abel

theorem Alt.e2 (H : Alt A) (n s w z : A) (hs : ∀ t, aso n s t = 0) :
    aso (w * s) z n = s * aso w z n := by
  have h : ∀ t, aso t n s = 0 := fun t => by rw [H.cyc]; exact hs t
  have k : kf w s z n = 0 := by
    rw [H.kf_s12, H.kf_cyc, H.kf_cyc, H.kf_cyc]
    simp only [kf]
    rw [h, h, h]; simp only [mul_zero, zero_mul]; abel
  have h2 : aso s z n = 0 := by rw [← H.cyc n s z]; exact hs z
  rw [kf_split, k, h2, zero_mul]; abel

theorem Alt.e3 (H : Alt A) (n s w z : A) (hs : ∀ t, aso n s t = 0) :
    aso w (s * z) n = aso w z n * s := by
  rw [H.s12, H.e1 n s z w hs, H.s12 w z n, neg_mul]

theorem Alt.e4 (H : Alt A) (n s w z : A) (hs : ∀ t, aso n s t = 0) :
    aso w (z * s) n = s * aso w z n := by
  rw [H.s12, H.e2 n s z w hs, H.s12 w z n, mul_neg]

/-- An element associating with two noncommuting elements associates with everything. -/
theorem Alt.nuc (H : Alt A) (hz : Nz A) (n x y : A) (hx : ∀ t, aso n x t = 0)
    (hy : ∀ t, aso n y t = 0) (hc : x * y - y * x ≠ 0) (w z : A) : aso n w z = 0 := by
  rw [H.cyc]
  have h1 : y * aso w z n * x = y * (aso w z n * x) := by
    rw [← H.e4 n y w z hy, ← H.e1 n x w (z * y) hx, H.e4 n y (x * w) z hy, H.e1 n x w z hx]
  have h2 : aso w z n * y * x = aso w z n * x * y := by
    rw [← H.e3 n y w z hy, ← H.e1 n x w (y * z) hx, H.e3 n y (x * w) z hy, H.e1 n x w z hx]
  have h3 : aso (aso w z n) x y = 0 := by rw [← H.cyc]; exact aso_of h1
  have h4 : aso (aso w z n) y x = 0 := by rw [H.s23, h3, neg_zero]
  have h5 : aso w z n * (x * y - y * x) = 0 := by
    rw [mul_sub, ← aso_eq h3, ← aso_eq h4, h2, sub_self]
  rcases hz _ _ h5 with h | h
  · exact h
  · exact absurd h hc

theorem nuc_mul (n x y z : A) (hn : ∀ w z, aso n w z = 0) :
    aso (n * x) y z = n * aso x y z := by
  have h := pent n x y z
  rw [hn, hn, hn, zero_mul] at h
  calc aso (n * x) y z = aso (n * x) y z - 0 + 0 := by abel
    _ = n * aso x y z := by rw [h]; abel

theorem Alt.mul_nuc (H : Alt A) (n x y z : A) (hn : ∀ w z, aso n w z = 0) :
    aso (x * n) y z = n * aso x y z := by
  have k : kf x n y z = 0 := by
    rw [H.kf_cyc, H.kf_cyc]
    simp only [kf]
    rw [H.cyc (y * z) x n, H.cyc x n (y * z), H.cyc y x n, H.cyc x n y, H.cyc z x n,
      H.cyc x n z, hn, hn, hn]
    simp only [mul_zero, zero_mul]; abel
  rw [kf_split, k, hn, zero_mul]; abel

/-- Outside the associative case, elements of the nucleus are central. -/
theorem Alt.cen (H : Alt A) (hz : Nz A) (hne : ∃ u v w : A, aso u v w ≠ 0) (n : A)
    (hn : ∀ w z, aso n w z = 0) (x : A) : n * x = x * n := by
  have hm : ∀ x w z, aso (n * x - x * n) w z = 0 := fun x w z => by
    rw [aso_sub1, nuc_mul n x w z hn, H.mul_nuc n x w z hn, sub_self]
  have hl : ∀ x y, n * x * y = n * (x * y) := fun x y => aso_eq (hn x y)
  have hr : ∀ x y, x * y * n = x * (y * n) := fun x y => aso_eq (by rw [← H.cyc]; exact hn x y)
  have hs : ∀ x y, x * n * y = x * (n * y) := fun x y =>
    aso_eq (by rw [H.s12, hn, neg_zero])
  have hd : ∀ x w, n * (x * w) - x * w * n = (n * x - x * n) * w + x * (n * w - w * n) := by
    intro x w
    rw [sub_mul, mul_sub, hl, hs, hr]; abel
  have hk : ∀ x w z, (n * w - w * n) * aso x w z = 0 := by
    intro x w z
    have h := hm (x * w) w z
    rw [hd] at h
    rw [show (n * x - x * n) * w + x * (n * w - w * n) = (n * x - x * n) * w -
      (0 - x * (n * w - w * n)) by abel, aso_sub1, aso_sub1, nuc_mul _ _ _ _ (hm x),
      H.mul_nuc _ _ _ _ (hm w), H.xx, mul_zero] at h
    have h0 : aso (0 : A) w z = 0 := by simp only [aso, zero_mul, sub_self]
    rw [h0] at h
    calc (n * w - w * n) * aso x w z = 0 - (0 - (n * w - w * n) * aso x w z) := by abel
      _ = 0 := h
  refine sub_eq_zero.mp ?_
  rcases Classical.em (n * x - x * n = 0) with h | h
  · exact h
  · have hall : ∀ u z, aso u x z = 0 := fun u z => (hz _ _ (hk u x z)).resolve_left h
    obtain ⟨u, v, w, ha⟩ := hne
    have h1 := hm (u * x) v w
    rw [hd, show (n * u - u * n) * x + u * (n * x - x * n) = (n * u - u * n) * x -
      (0 - u * (n * x - x * n)) by abel, aso_sub1, aso_sub1, nuc_mul _ _ _ _ (hm u),
      H.mul_nuc _ _ _ _ (hm x), H.s12 x v w, hall, neg_zero, mul_zero] at h1
    have h0 : aso (0 : A) v w = 0 := by simp only [aso, zero_mul, sub_self]
    rw [h0] at h1
    have h2 : (n * x - x * n) * aso u v w = 0 := by
      calc (n * x - x * n) * aso u v w = 0 - (0 - (n * x - x * n) * aso u v w) := by abel
        _ = 0 := h1
    exact (hz _ _ h2).resolve_right ha

end
section
variable {A : Type u} [NonAssocRing A]

/-- Division properties used below. -/
structure Dv (A : Type u) [NonAssocRing A] : Prop where
  nz : Nz A
  one : (1 : A) ≠ 0
  inv : ∀ a : A, a ≠ 0 → ∃ b, a * b = 1

theorem Dv.can (D : Dv A) {n x y : A} (hn : n ≠ 0) (h : n * x = n * y) : x = y := by
  have h1 : n * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((D.nz _ _ h1).resolve_left hn)

theorem Alt.one1 (x y : A) : aso (1 : A) x y = 0 := by
  simp only [aso, one_mul, sub_self]

/-- Left inverse property. -/
theorem Dv.lip (D : Dv A) (H : Alt A) {a b : A} (ha : a ≠ 0) (h : a * b = 1) (x : A) :
    a * (b * x) = x := by
  have h1 : aso a x b * a = 0 := by rw [← H.p1, h, ← H.cyc, Alt.one1]
  have h2 : aso a x b = 0 := (D.nz _ _ h1).resolve_right ha
  have h3 : aso a b x = 0 := by rw [H.s23, h2, neg_zero]
  rw [← aso_eq h3, h, one_mul]

theorem Dv.linv (D : Dv A) (H : Alt A) {a b : A} (ha : a ≠ 0) (h : a * b = 1) : b * a = 1 :=
  D.can ha (by rw [D.lip H ha h, mul_one])

theorem Dv.rip (D : Dv A) (H : Alt A) {a b : A} (ha : a ≠ 0) (h : a * b = 1) (x : A) :
    b * (a * x) = x := D.can ha (D.lip H ha h _)

/-- Central elements. -/
structure Cen (n : A) : Prop where
  c : ∀ x, x * n = n * x
  l : ∀ x y, n * x * y = n * (x * y)
  r : ∀ x y, x * (n * y) = n * (x * y)

theorem Alt.toCen (H : Alt A) (hz : Nz A) (hne : ∃ u v w : A, aso u v w ≠ 0) (n : A)
    (hn : ∀ w z, aso n w z = 0) : Cen n := by
  have hc : ∀ x, n * x = x * n := fun x => H.cen hz hne n hn x
  refine ⟨fun x => (hc x).symm, fun x y => aso_eq (hn x y), fun x y => ?_⟩
  have h1 : aso x n y = 0 := by rw [H.s12, hn, neg_zero]
  rw [← aso_eq h1, ← hc, aso_eq (hn x y)]

theorem Dv.cenInv (D : Dv A) {n m : A} (hn : n ≠ 0) (C : Cen n) (h : n * m = 1) : Cen m := by
  have k : ∀ x, n * (m * x) = x := fun x => by rw [← C.l, h, one_mul]
  refine ⟨fun x => D.can hn ?_, fun x y => D.can hn ?_, fun x y => D.can hn ?_⟩
  · rw [k, ← C.r, h, mul_one]
  · rw [k, ← C.l, k]
  · rw [k, ← C.r, k]

/-- Conjugation by `u`, where `u * u` is central with inverse `m`. -/
def sg (u m x : A) : A := m * (u * (x * u))

/-- The data used for a conjugation. -/
structure Cj (u n m : A) : Prop where
  sq : u * u = n
  cn : Cen n
  cm : Cen m
  nm : n * m = 1

theorem Cj.mn {u n m : A} (J : Cj u n m) (x : A) : m * (n * x) = x := by
  rw [← J.cm.l, ← J.cm.c, J.nm, one_mul]

theorem Cj.k1 {u n m : A} (J : Cj u n m) (H : Alt A) (x : A) : u * sg u m x = x * u := by
  simp only [sg]
  rw [J.cm.r, ← H.l, J.sq, J.mn]

theorem Cj.inv {u n m : A} (J : Cj u n m) (H : Alt A) (x : A) : sg u m (sg u m x) = x := by
  have h : u * sg u m x * u = n * x := by
    rw [J.k1 H, H.r, J.sq, J.cn.c]
  have h2 : u * (sg u m x * u) = u * sg u m x * u := (aso_eq (H.xyx u _)).symm
  show m * (u * (sg u m x * u)) = x
  rw [h2, h, J.mn]

theorem Cj.comp {u n m : A} (J : Cj u n m) (H : Alt A) (x y : A) :
    u * sg u m (x * y) = u * sg u m x * sg u m y := by
  rw [J.k1 H, J.k1 H]
  show x * y * u = x * u * (m * (u * (y * u)))
  have h : x * u * u = n * x := by rw [H.r, J.sq, J.cn.c]
  rw [J.cm.r, ← H.rm (x * u) u y, h, J.cn.l, J.cn.l, J.mn]

theorem sg_add (u m x y : A) : sg u m (x + y) = sg u m x + sg u m y := by
  simp only [sg, mul_add, add_mul]

/-- The main construction: the element `b` is the companion of an additive bijection. -/
theorem Dv.comp (D : Dv A) (H : Alt A) (h2 : ∀ x : A, x + x = 0) (b : A) (hb : b ≠ 0) :
    ∃ T S : A → A, (∀ x, S (T x) = x) ∧ (∀ x, T (S x) = x) ∧ (∀ x y, S (x + y) = S x + S y) ∧
      ∀ x y, b * T (x * y) = b * T x * T y := by
  have triv : (∀ x y, aso b x y = 0) → ∃ T S : A → A, (∀ x, S (T x) = x) ∧ (∀ x, T (S x) = x) ∧
      (∀ x y, S (x + y) = S x + S y) ∧ ∀ x y, b * T (x * y) = b * T x * T y := fun h =>
    ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun x y => (aso_eq (h x y)).symm⟩
  rcases Classical.em (∃ u v w : A, aso u v w ≠ 0) with hne | hne
  · rcases Classical.em (∃ y, b * y - y * b ≠ 0) with ⟨y, hy⟩ | hy
    · -- the two commutators
      have hq : (b * y - y * b) * b = b * (y * b) - y * b * b := by
        rw [sub_mul, aso_eq (H.xyx b y)]
      have hq0 : b * (y * b) - y * b * b ≠ 0 := by
        rw [← hq]; exact fun h => ((D.nz _ _ h).elim hy hb)
      have mk : ∀ v : A, b * v - v * b ≠ 0 →
          ∃ n m : A, n ≠ 0 ∧ Cj (b * v - v * b) n m := by
        intro v hv
        have hn0 : (b * v - v * b) * (b * v - v * b) ≠ 0 := fun h => (D.nz _ _ h).elim hv hv
        have hcn : Cen ((b * v - v * b) * (b * v - v * b)) :=
          H.toCen D.nz hne _ (H.nuc D.nz _ b v (H.sq1 b v) (H.sq2 b v) hv)
        obtain ⟨m, hm⟩ := D.inv _ hn0
        exact ⟨_, m, hn0, rfl, hcn, D.cenInv hn0 hcn hm, hm⟩
      obtain ⟨n, m, hn0, J⟩ := mk y hy
      obtain ⟨n', m', hn0', J'⟩ := mk (y * b) hq0
      rw [← hq] at J'
      generalize hc : b * y - y * b = c at *
      -- the second conjugating element
      have hsq : sg c m (c * b) * sg c m (c * b) = n' := by
        have hc0 : c ≠ 0 := hy
        have e1 : c * sg c m (c * b * (c * b)) = c * (sg c m (c * b) * sg c m (c * b)) := by
          rw [J.comp H, H.r]
        have e2 : sg c m n' = n' := by
          show m * (c * (n' * c)) = n'
          rw [J'.cn.r, J.sq, J.cn.c, J.mn]
        rw [← D.can hc0 e1, J'.sq, e2]
      have K : Cj (sg c m (c * b)) n' m' := ⟨hsq, J'.cn, J'.cm, J'.nm⟩
      generalize hd : sg c m (c * b) = d at *
      have hcd : c * sg c m d = n * b := by rw [← hd, J.inv H, ← H.l, J.sq]
      refine ⟨fun x => sg c m (sg d m' x), fun x => sg d m' (sg c m x), fun x => ?_, fun x => ?_,
        fun x y => ?_, fun x y => ?_⟩
      · show sg d m' (sg c m (sg c m (sg d m' x))) = x
        rw [J.inv H, K.inv H]
      · show sg c m (sg d m' (sg d m' (sg c m x))) = x
        rw [K.inv H, J.inv H]
      · show sg d m' (sg c m (x + y)) = sg d m' (sg c m x) + sg d m' (sg c m y)
        rw [sg_add, sg_add]
      · show b * sg c m (sg d m' (x * y)) = b * sg c m (sg d m' x) * sg c m (sg d m' y)
        refine D.can hn0 ?_
        rw [← J.cn.l, ← hcd, ← J.comp H, K.comp H, J.comp H, J.comp H, hcd, J.cn.l, J.cn.l]
    · refine triv fun x z => ?_
      have hk : ∀ w, b * w = w * b := fun w =>
        sub_eq_zero.mp (Classical.byContradiction fun h => hy ⟨w, h⟩)
      have h3 : aso x z b - aso x b z + aso b x z = 0 := by
        simp only [aso]
        rw [hk (x * z), ← hk z, hk x]; abel
      rw [H.cyc x z b |>.trans (H.cyc z b x), H.s12 x b z] at h3
      calc aso b x z = (aso b x z - -aso b x z + aso b x z) - (aso b x z + aso b x z) := by abel
        _ = 0 := by rw [h3, h2, sub_self]
  · exact triv fun x y => Classical.byContradiction fun h => hne ⟨_, _, _, h⟩
end

theorem schafer (R R' : Type u) [NonAssocRing R] [NonAssocRing R']
    (hone : (1 : R) ≠ 0) (D : Dv R') (H : Alt R') (h2 : ∀ x : R', x + x = 0)
    (f g h : R ≃+ R') (hfg : ∀ x y : R, f x * g y = h (x * y))
    (inj : ∀ (e : R ≃+ R') (x : R), e x = 0 → x = 0) : Nonempty (R ≃+* R') := by
  have ha : g 1 ≠ 0 := fun e => hone (inj g 1 e)
  have hf : f 1 ≠ 0 := fun e => hone (inj f 1 e)
  obtain ⟨a', haa⟩ := D.inv _ ha
  have hF : ∀ x y : R, g 1 * f x * g 1 * (a' * g y) = g 1 * h (x * y) := fun x y => by
    rw [← H.lm, D.lip H ha haa, hfg]
  have hP : ∀ x : R, g 1 * f x * g 1 = g 1 * h x := fun x => by
    have e := hF x 1
    rwa [D.linv H ha haa, mul_one, mul_one] at e
  have hb : g 1 * f 1 * g 1 ≠ 0 := fun e =>
    (D.nz _ _ e).elim (fun e => (D.nz _ _ e).elim ha hf) ha
  have hG : ∀ x y : R, g 1 * f 1 * g 1 * (a' * g (x * y)) =
      g 1 * f 1 * g 1 * (a' * g x) * (a' * g y) := fun x y => by
    rw [hF 1 (x * y), hF 1 x, one_mul, one_mul, ← hP x, hF x y]
  obtain ⟨T, S, hST, hTS, hSa, hT⟩ := D.comp H h2 _ hb
  have hmul : ∀ x y : R, S (a' * g (x * y)) = S (a' * g x) * S (a' * g y) := fun x y => by
    have e : a' * g (x * y) = T (S (a' * g x) * S (a' * g y)) := by
      refine D.can hb ?_
      rw [hT, hTS, hTS, hG]
    rw [e, hST]
  exact ⟨{ toFun := fun x => S (a' * g x)
           invFun := fun y => g.symm (g 1 * T y)
           left_inv := fun x => by
             show g.symm (g 1 * T (S (a' * g x))) = x
             rw [hTS, D.lip H ha haa, AddEquiv.symm_apply_apply]
           right_inv := fun y => by
             show S (a' * g (g.symm (g 1 * T y))) = y
             rw [AddEquiv.apply_symm_apply, D.rip H ha haa, hST]
           map_mul' := hmul
           map_add' := fun x y => by
             show S (a' * g (x + y)) = S (a' * g x) + S (a' * g y)
             rw [map_add, mul_add, hSa] }⟩

theorem solve (R R' : Type u) [NonAssocRing R] [NonAssocRing R']
    (h1 : (1 : R) ≠ 0)
    (_ : ∀ x y : R, x * x * y = x * (x * y))
    (_ : ∀ x y : R, y * x * x = y * (x * x))
    (_ : ∀ a b : R, a ≠ 0 → (∃! x : R, a * x = b) ∧ ∃! y : R, y * a = b)
    (h1' : (1 : R') ≠ 0)
    (hl : ∀ x y : R', x * x * y = x * (x * y))
    (hr : ∀ x y : R', y * x * x = y * (x * x))
    (hd : ∀ a b : R', a ≠ 0 → (∃! x : R', a * x = b) ∧ ∃! y : R', y * a = b)
    (h2 : (2 : R) = 0)
    (f g h : R ≃+ R') (hfg : ∀ x y : R, f x * g y = h (x * y)) : Nonempty (R ≃+* R') := by
  have H : Alt R' := ⟨hl, hr⟩
  have D : Dv R' := by
    refine ⟨fun x y hxy => ?_, h1', fun a ha => ?_⟩
    · rcases Classical.em (x = 0) with hx | hx
      · exact Or.inl hx
      · obtain ⟨_, _, hu⟩ := (hd x 0 hx).1
        exact Or.inr ((hu y hxy).trans (hu 0 (mul_zero x)).symm)
    · obtain ⟨b, hb, _⟩ := (hd a 1 ha).1
      exact ⟨b, hb⟩
  have hR : ∀ x : R, x + x = 0 := fun x => by rw [← two_mul, h2, zero_mul]
  have hR' : ∀ x : R', x + x = 0 := fun x => by
    rw [← f.apply_symm_apply x, ← map_add, hR, map_zero]
  exact schafer R R' h1 D H hR' f g h hfg fun e x hx => by
    rw [← e.symm_apply_apply x, hx, map_zero]

end OMA.mo_508118_proof

theorem OMA.solution : type_of% @OMA.S_mo_508118.main := by
  intro R R' _ _ h1 hl hr hd h1' hl' hr' hd' h2 f g h hfg
  exact OMA.mo_508118_proof.solve R R' h1 hl hr hd h1' hl' hr' hd' h2 f g h hfg

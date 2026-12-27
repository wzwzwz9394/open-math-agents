import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

structure ZC3 where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def zzero : ZC3 := ⟨0, 0, 0⟩
def zone : ZC3 := ⟨1, 0, 0⟩
def zadd (x y : ZC3) : ZC3 := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def zsub (x y : ZC3) : ZC3 := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def zneg (x : ZC3) : ZC3 := ⟨-x.a, -x.b, -x.c⟩

def zmul (x y : ZC3) : ZC3 :=
  ⟨x.a * y.a + 3 * x.b * y.c + 3 * x.c * y.b,
   x.a * y.b + x.b * y.a + 3 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a⟩

def znorm (x : ZC3) : ℤ :=
  x.a ^ 3 + 3 * x.b ^ 3 + 9 * x.c ^ 3 - 9 * x.a * x.b * x.c

def zadj (x : ZC3) : ZC3 :=
  ⟨x.a ^ 2 - 3 * x.b * x.c, 3 * x.c ^ 2 - x.a * x.b, x.b ^ 2 - x.a * x.c⟩

def zdvd (g x : ZC3) : Prop :=
  ∃ q : ZC3, x = zmul g q

lemma zmul_comm (x y : ZC3) : zmul x y = zmul y x := by
  cases x; cases y; simp only [zmul, ZC3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma zmul_assoc (x y z : ZC3) : zmul (zmul x y) z = zmul x (zmul y z) := by
  cases x; cases y; cases z; simp only [zmul, ZC3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma zmul_add (x y z : ZC3) : zmul x (zadd y z) = zadd (zmul x y) (zmul x z) := by
  cases x; cases y; cases z; simp only [zmul, zadd, ZC3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma zmul_one (x : ZC3) : zmul x zone = x := by
  cases x; simp only [zmul, zone, ZC3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma zone_mul (x : ZC3) : zmul zone x = x := by
  cases x; simp only [zmul, zone, ZC3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma zmul_zero (x : ZC3) : zmul x zzero = zzero := by
  cases x; simp only [zmul, zzero, ZC3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma zzero_mul (x : ZC3) : zmul zzero x = zzero := by
  cases x; simp only [zmul, zzero, ZC3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma zadd_zero (x : ZC3) : zadd x zzero = x := by
  cases x; simp only [zadd, zzero, ZC3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma zneg_mul (x y : ZC3) : zmul (zneg x) y = zneg (zmul x y) := by
  cases x; cases y; simp only [zmul, zneg, ZC3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma zmul_neg (x y : ZC3) : zmul x (zneg y) = zneg (zmul x y) := by
  cases x; cases y; simp only [zmul, zneg, ZC3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma znorm_mul (x y : ZC3) : znorm (zmul x y) = znorm x * znorm y := by
  cases x; cases y; simp only [znorm, zmul]; ring

lemma znorm_neg (x : ZC3) : znorm (zneg x) = -znorm x := by
  cases x; simp only [znorm, zneg]; ring

lemma znorm_adj (x : ZC3) : znorm (zadj x) = (znorm x) ^ 2 := by
  cases x; simp only [znorm, zadj]; ring

lemma zadj_mul (x : ZC3) : zmul (zadj x) x = ⟨znorm x, 0, 0⟩ := by
  cases x; simp only [zmul, zadj, znorm, ZC3.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

private lemma mod3_of_cube_mod3 {a : ℤ} (h : a ^ 3 % 3 = 0) : a % 3 = 0 := by
  set q := a / 3
  set r := a % 3
  have ha : a = 3 * q + r := by omega
  have hpoly : a ^ 3 - r ^ 3 = 3 * (9 * q ^ 3 + 9 * q ^ 2 * r + 3 * q * r ^ 2) := by
    rw [ha]; ring
  have hr3 : r ^ 3 % 3 = 0 := by omega
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact h0
  · rw [h1] at hr3; omega
  · rw [h2] at hr3; omega

private lemma znorm_eq_zero_aux :
    ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs = n →
      a ^ 3 + 3 * b ^ 3 + 9 * c ^ 3 - 9 * a * b * c = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c hsum h0
    by_cases hzero : n = 0
    · omega
    · have ha3 : a % 3 = 0 := mod3_of_cube_mod3 (by
        have : a ^ 3 = 3 * (3 * a * b * c - b ^ 3 - 3 * c ^ 3) := by linarith
        omega)
      set a1 := a / 3
      have ha_eq : a = 3 * a1 := by omega
      have h1 : 9 * a1 ^ 3 + b ^ 3 + 3 * c ^ 3 - 9 * a1 * b * c = 0 := by
        rw [ha_eq] at h0; linarith
      have hb3 : b % 3 = 0 := mod3_of_cube_mod3 (by
        have : b ^ 3 = 3 * (3 * a1 * b * c - 3 * a1 ^ 3 - c ^ 3) := by linarith
        omega)
      set b1 := b / 3
      have hb_eq : b = 3 * b1 := by omega
      have h2 : 3 * a1 ^ 3 + 9 * b1 ^ 3 + c ^ 3 - 9 * a1 * b1 * c = 0 := by
        rw [hb_eq] at h1; linarith
      have hc3 : c % 3 = 0 := mod3_of_cube_mod3 (by
        have : c ^ 3 = 3 * (3 * a1 * b1 * c - a1 ^ 3 - 3 * b1 ^ 3) := by linarith
        omega)
      set c1 := c / 3
      have hc_eq : c = 3 * c1 := by omega
      have h3 : a1 ^ 3 + 3 * b1 ^ 3 + 9 * c1 ^ 3 - 9 * a1 * b1 * c1 = 0 := by
        rw [hc_eq] at h2; linarith
      have hlt_sum : a1.natAbs + b1.natAbs + c1.natAbs < n := by omega
      obtain ⟨ha1, hb1, hc1⟩ := ih _ hlt_sum a1 b1 c1 rfl h3
      omega

private lemma znorm_ne_zero {x : ZC3} (hx : x ≠ zzero) : znorm x ≠ 0 := by
  intro h0
  rcases x with ⟨a, b, c⟩
  obtain ⟨rfl, rfl, rfl⟩ := znorm_eq_zero_aux _ a b c rfl h0
  exact hx rfl

-- Interval arithmetic kd-tree for norm-Euclideanity of Z[cbrt(3)]

private inductive KTree where
  | leaf (da db dc : ℤ)
  | split (axis : Fin 3) (left right : KTree)

private def boxOk (lx ux ly uy lz uz D da db dc : ℤ) : Bool :=
  let ax0 := lx + da * D
  let ax1 := ux + da * D
  let ay0 := ly + db * D
  let ay1 := uy + db * D
  let az0 := lz + dc * D
  let az1 := uz + dc * D
  let p000 := ax0 * ay0 * az0
  let p001 := ax0 * ay0 * az1
  let p010 := ax0 * ay1 * az0
  let p011 := ax0 * ay1 * az1
  let p100 := ax1 * ay0 * az0
  let p101 := ax1 * ay0 * az1
  let p110 := ax1 * ay1 * az0
  let p111 := ax1 * ay1 * az1
  let cmin := min (min (min p000 p001) (min p010 p011)) (min (min p100 p101) (min p110 p111))
  let cmax := max (max (max p000 p001) (max p010 p011)) (max (max p100 p101) (max p110 p111))
  let nlo := ax0 ^ 3 + 3 * ay0 ^ 3 + 9 * az0 ^ 3 - 9 * cmax
  let nhi := ax1 ^ 3 + 3 * ay1 ^ 3 + 9 * az1 ^ 3 - 9 * cmin
  let d3 := D ^ 3
  decide (-d3 < nlo ∧ nhi < d3)

private def checkTree (lx ux ly uy lz uz D : ℤ) : KTree → Bool
  | .leaf da db dc => boxOk lx ux ly uy lz uz D da db dc
  | .split 0 l r =>
      if (lx + ux) % 2 == 0 then
        let m := (lx + ux) / 2
        checkTree lx m ly uy lz uz D l && checkTree m ux ly uy lz uz D r
      else
        let m := lx + ux
        checkTree (2 * lx) m (2 * ly) (2 * uy) (2 * lz) (2 * uz) (2 * D) l &&
        checkTree m (2 * ux) (2 * ly) (2 * uy) (2 * lz) (2 * uz) (2 * D) r
  | .split 1 l r =>
      if (ly + uy) % 2 == 0 then
        let m := (ly + uy) / 2
        checkTree lx ux ly m lz uz D l && checkTree lx ux m uy lz uz D r
      else
        let m := ly + uy
        checkTree (2 * lx) (2 * ux) (2 * ly) m (2 * lz) (2 * uz) (2 * D) l &&
        checkTree (2 * lx) (2 * ux) m (2 * uy) (2 * lz) (2 * uz) (2 * D) r
  | .split 2 l r =>
      if (lz + uz) % 2 == 0 then
        let m := (lz + uz) / 2
        checkTree lx ux ly uy lz m D l && checkTree lx ux ly uy m uz D r
      else
        let m := lz + uz
        checkTree (2 * lx) (2 * ux) (2 * ly) (2 * uy) (2 * lz) m (2 * D) l &&
        checkTree (2 * lx) (2 * ux) (2 * ly) (2 * uy) m (2 * uz) (2 * D) r

private lemma cube_le_cube {a b : ℤ} (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  have h1 : 0 ≤ b - a := sub_nonneg.mpr h
  have h2 : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  have h3 : b ^ 3 - a ^ 3 = (b - a) * (a ^ 2 + a * b + b ^ 2) := by ring
  nlinarith

private lemma mul_between {u l h k : ℤ} (hl : l ≤ u) (hh : u ≤ h) :
    min (l * k) (h * k) ≤ u * k ∧ u * k ≤ max (l * k) (h * k) := by
  rcases le_total 0 k with hk | hk
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hl hk),
           le_trans (mul_le_mul_of_nonneg_right hh hk) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hh hk),
           le_trans (mul_le_mul_of_nonpos_right hl hk) (le_max_left _ _)⟩

private lemma prod2_between {x y a0 a1 b0 b1 : ℤ}
    (hx0 : a0 ≤ x) (hx1 : x ≤ a1) (hy0 : b0 ≤ y) (hy1 : y ≤ b1) :
    min (min (a0 * b0) (a0 * b1)) (min (a1 * b0) (a1 * b1)) ≤ x * y ∧
      x * y ≤ max (max (a0 * b0) (a0 * b1)) (max (a1 * b0) (a1 * b1)) := by
  have hx := mul_between hx0 hx1 (k := y)
  have h0 := mul_between hy0 hy1 (k := a0)
  have h1 := mul_between hy0 hy1 (k := a1)
  constructor
  · refine le_trans ?_ hx.1
    refine min_le_min ?_ ?_
    · simpa [mul_comm] using h0.1
    · simpa [mul_comm] using h1.1
  · refine le_trans hx.2 ?_
    refine max_le_max ?_ ?_
    · simpa [mul_comm] using h0.2
    · simpa [mul_comm] using h1.2

private lemma min4_mul_nonneg {p q r s k : ℤ} (hk : 0 ≤ k) :
    min (min (p * k) (q * k)) (min (r * k) (s * k)) =
      min (min p q) (min r s) * k := by
  have h1 : ∀ a b : ℤ, min (a * k) (b * k) = min a b * k := by
    intro a b
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right h hk)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right h hk)]
  rw [h1, h1, h1]

private lemma max4_mul_nonneg {p q r s k : ℤ} (hk : 0 ≤ k) :
    max (max (p * k) (q * k)) (max (r * k) (s * k)) =
      max (max p q) (max r s) * k := by
  have h1 : ∀ a b : ℤ, max (a * k) (b * k) = max a b * k := by
    intro a b
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h hk)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h hk)]
  rw [h1, h1, h1]

private lemma min4_mul_nonpos {p q r s k : ℤ} (hk : k ≤ 0) :
    min (min (p * k) (q * k)) (min (r * k) (s * k)) =
      max (max p q) (max r s) * k := by
  have h1 : ∀ a b : ℤ, min (a * k) (b * k) = max a b * k := by
    intro a b
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_right (mul_le_mul_of_nonpos_right h hk)]
    · rw [max_eq_left h, min_eq_left (mul_le_mul_of_nonpos_right h hk)]
  rw [h1, h1, h1]

private lemma max4_mul_nonpos {p q r s k : ℤ} (hk : k ≤ 0) :
    max (max (p * k) (q * k)) (max (r * k) (s * k)) =
      min (min p q) (min r s) * k := by
  have h1 : ∀ a b : ℤ, max (a * k) (b * k) = min a b * k := by
    intro a b
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_left (mul_le_mul_of_nonpos_right h hk)]
    · rw [min_eq_right h, max_eq_right (mul_le_mul_of_nonpos_right h hk)]
  rw [h1, h1, h1]

private lemma min_swap4 (a b c d : ℤ) :
    min (min a b) (min c d) = min (min a c) (min b d) := by
  simp only [min_assoc, min_left_comm]

private lemma max_swap4 (a b c d : ℤ) :
    max (max a b) (max c d) = max (max a c) (max b d) := by
  simp only [max_assoc, max_left_comm]

private lemma prod3_between {x y z a0 a1 b0 b1 c0 c1 : ℤ}
    (hx0 : a0 ≤ x) (hx1 : x ≤ a1) (hy0 : b0 ≤ y) (hy1 : y ≤ b1) (hz0 : c0 ≤ z) (hz1 : z ≤ c1) :
    min (min (min (a0 * b0 * c0) (a0 * b0 * c1)) (min (a0 * b1 * c0) (a0 * b1 * c1)))
        (min (min (a1 * b0 * c0) (a1 * b0 * c1)) (min (a1 * b1 * c0) (a1 * b1 * c1))) ≤ x * y * z ∧
      x * y * z ≤
      max (max (max (a0 * b0 * c0) (a0 * b0 * c1)) (max (a0 * b1 * c0) (a0 * b1 * c1)))
          (max (max (a1 * b0 * c0) (a1 * b0 * c1)) (max (a1 * b1 * c0) (a1 * b1 * c1))) := by
  have hxy := prod2_between hx0 hx1 hy0 hy1
  have hz := mul_between hz0 hz1 (k := x * y)
  have hlo_c : ∀ c : ℤ,
      min (min (a0 * b0 * c) (a0 * b1 * c)) (min (a1 * b0 * c) (a1 * b1 * c)) ≤ x * y * c := by
    intro c
    rcases le_total 0 c with hc | hc
    · rw [min4_mul_nonneg hc]; exact mul_le_mul_of_nonneg_right hxy.1 hc
    · rw [min4_mul_nonpos hc]; exact mul_le_mul_of_nonpos_right hxy.2 hc
  have hhi_c : ∀ c : ℤ,
      x * y * c ≤ max (max (a0 * b0 * c) (a0 * b1 * c)) (max (a1 * b0 * c) (a1 * b1 * c)) := by
    intro c
    rcases le_total 0 c with hc | hc
    · rw [max4_mul_nonneg hc]; exact mul_le_mul_of_nonneg_right hxy.2 hc
    · rw [max4_mul_nonpos hc]; exact mul_le_mul_of_nonpos_right hxy.1 hc
  constructor
  · have hm : min (min (min (a0 * b0 * c0) (a0 * b0 * c1)) (min (a0 * b1 * c0) (a0 * b1 * c1)))
                  (min (min (a1 * b0 * c0) (a1 * b0 * c1)) (min (a1 * b1 * c0) (a1 * b1 * c1))) =
              min (min (min (a0 * b0 * c0) (a0 * b1 * c0)) (min (a1 * b0 * c0) (a1 * b1 * c0)))
                  (min (min (a0 * b0 * c1) (a0 * b1 * c1)) (min (a1 * b0 * c1) (a1 * b1 * c1))) := by
      rw [min_swap4 (a0 * b0 * c0) (a0 * b0 * c1) (a0 * b1 * c0) (a0 * b1 * c1),
          min_swap4 (a1 * b0 * c0) (a1 * b0 * c1) (a1 * b1 * c0) (a1 * b1 * c1),
          min_swap4]
    rw [hm]
    refine le_trans (min_le_min (hlo_c c0) (hlo_c c1)) ?_
    simpa [mul_comm, mul_left_comm, mul_assoc] using hz.1
  · have hm : max (max (max (a0 * b0 * c0) (a0 * b1 * c0)) (max (a1 * b0 * c0) (a1 * b1 * c0)))
                  (max (max (a0 * b0 * c1) (a0 * b1 * c1)) (max (a1 * b0 * c1) (a1 * b1 * c1))) =
              max (max (max (a0 * b0 * c0) (a0 * b0 * c1)) (max (a0 * b1 * c0) (a0 * b1 * c1)))
                  (max (max (a1 * b0 * c0) (a1 * b0 * c1)) (max (a1 * b1 * c0) (a1 * b1 * c1))) := by
      rw [max_swap4 (a0 * b0 * c0) (a0 * b1 * c0) (a1 * b0 * c0) (a1 * b1 * c0),
          max_swap4 (a0 * b0 * c1) (a0 * b1 * c1) (a1 * b0 * c1) (a1 * b1 * c1)]
      symm
      rw [max_swap4 (a0 * b0 * c0) (a0 * b0 * c1) (a0 * b1 * c0) (a0 * b1 * c1),
          max_swap4 (a1 * b0 * c0) (a1 * b0 * c1) (a1 * b1 * c0) (a1 * b1 * c1),
          max_swap4,
          max_swap4 (a0 * b0 * c0) (a0 * b1 * c0) (a1 * b0 * c0) (a1 * b1 * c0),
          max_swap4 (a0 * b0 * c1) (a0 * b1 * c1) (a1 * b0 * c1) (a1 * b1 * c1)]
    rw [← hm]
    refine le_trans ?_ (max_le_max (hhi_c c0) (hhi_c c1))
    simpa [mul_comm, mul_left_comm, mul_assoc] using hz.2

private lemma min_mul_nonneg {a b c : ℤ} (hc : 0 ≤ c) : min (a * c) (b * c) = min a b * c := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right h hc)]

private lemma max_mul_nonneg {a b c : ℤ} (hc : 0 ≤ c) : max (a * c) (b * c) = max a b * c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h hc)]

private lemma boxOk_sound {lx ux ly uy lz uz D da db dc N rx ry rz : ℤ}
    (hN : 0 < N) (hD : 0 < D)
    (hx0 : lx * N ≤ D * rx) (hx1 : D * rx ≤ ux * N)
    (hy0 : ly * N ≤ D * ry) (hy1 : D * ry ≤ uy * N)
    (hz0 : lz * N ≤ D * rz) (hz1 : D * rz ≤ uz * N)
    (hok : boxOk lx ux ly uy lz uz D da db dc = true) :
    -(N ^ 3) < znorm ⟨rx + da * N, ry + db * N, rz + dc * N⟩ ∧
      znorm ⟨rx + da * N, ry + db * N, rz + dc * N⟩ < N ^ 3 := by
  simp only [boxOk, decide_eq_true_eq] at hok
  set ax0 := lx + da * D
  set ax1 := ux + da * D
  set ay0 := ly + db * D
  set ay1 := uy + db * D
  set az0 := lz + dc * D
  set az1 := uz + dc * D
  set cmin :=
    min (min (min (ax0 * ay0 * az0) (ax0 * ay0 * az1)) (min (ax0 * ay1 * az0) (ax0 * ay1 * az1)))
        (min (min (ax1 * ay0 * az0) (ax1 * ay0 * az1)) (min (ax1 * ay1 * az0) (ax1 * ay1 * az1)))
  set cmax :=
    max (max (max (ax0 * ay0 * az0) (ax0 * ay0 * az1)) (max (ax0 * ay1 * az0) (ax0 * ay1 * az1)))
        (max (max (ax1 * ay0 * az0) (ax1 * ay0 * az1)) (max (ax1 * ay1 * az0) (ax1 * ay1 * az1)))
  have hok1 : -(D ^ 3) < ax0 ^ 3 + 3 * ay0 ^ 3 + 9 * az0 ^ 3 - 9 * cmax := hok.1
  have hok2 : ax1 ^ 3 + 3 * ay1 ^ 3 + 9 * az1 ^ 3 - 9 * cmin < D ^ 3 := hok.2
  set X := D * (rx + da * N)
  set Y := D * (ry + db * N)
  set Z := D * (rz + dc * N)
  have hX0 : ax0 * N ≤ X := by dsimp only [ax0, X]; linarith
  have hX1 : X ≤ ax1 * N := by dsimp only [ax1, X]; linarith
  have hY0 : ay0 * N ≤ Y := by dsimp only [ay0, Y]; linarith
  have hY1 : Y ≤ ay1 * N := by dsimp only [ay1, Y]; linarith
  have hZ0 : az0 * N ≤ Z := by dsimp only [az0, Z]; linarith
  have hZ1 : Z ≤ az1 * N := by dsimp only [az1, Z]; linarith
  have hX3_lo : ax0 ^ 3 * N ^ 3 ≤ X ^ 3 := by
    have := cube_le_cube hX0; linarith only [this, show (ax0 * N) ^ 3 = ax0 ^ 3 * N ^ 3 by ring]
  have hX3_hi : X ^ 3 ≤ ax1 ^ 3 * N ^ 3 := by
    have := cube_le_cube hX1; linarith only [this, show (ax1 * N) ^ 3 = ax1 ^ 3 * N ^ 3 by ring]
  have hY3_lo : ay0 ^ 3 * N ^ 3 ≤ Y ^ 3 := by
    have := cube_le_cube hY0; linarith only [this, show (ay0 * N) ^ 3 = ay0 ^ 3 * N ^ 3 by ring]
  have hY3_hi : Y ^ 3 ≤ ay1 ^ 3 * N ^ 3 := by
    have := cube_le_cube hY1; linarith only [this, show (ay1 * N) ^ 3 = ay1 ^ 3 * N ^ 3 by ring]
  have hZ3_lo : az0 ^ 3 * N ^ 3 ≤ Z ^ 3 := by
    have := cube_le_cube hZ0; linarith only [this, show (az0 * N) ^ 3 = az0 ^ 3 * N ^ 3 by ring]
  have hZ3_hi : Z ^ 3 ≤ az1 ^ 3 * N ^ 3 := by
    have := cube_le_cube hZ1; linarith only [this, show (az1 * N) ^ 3 = az1 ^ 3 * N ^ 3 by ring]
  have hN3_pos : 0 < N ^ 3 := by positivity
  have hN3_nn : 0 ≤ N ^ 3 := le_of_lt hN3_pos
  have hP := prod3_between hX0 hX1 hY0 hY1 hZ0 hZ1
  have hpull_min :
      min (min (min (ax0 * N * (ay0 * N) * (az0 * N)) (ax0 * N * (ay0 * N) * (az1 * N)))
               (min (ax0 * N * (ay1 * N) * (az0 * N)) (ax0 * N * (ay1 * N) * (az1 * N))))
          (min (min (ax1 * N * (ay0 * N) * (az0 * N)) (ax1 * N * (ay0 * N) * (az1 * N)))
               (min (ax1 * N * (ay1 * N) * (az0 * N)) (ax1 * N * (ay1 * N) * (az1 * N)))) =
      cmin * N ^ 3 := by
    have e1 : ∀ p q r : ℤ, p * N * (q * N) * (r * N) = p * q * r * N ^ 3 := fun p q r => by ring
    dsimp only [cmin]
    simp only [e1, min_mul_nonneg hN3_nn]
  have hpull_max :
      max (max (max (ax0 * N * (ay0 * N) * (az0 * N)) (ax0 * N * (ay0 * N) * (az1 * N)))
               (max (ax0 * N * (ay1 * N) * (az0 * N)) (ax0 * N * (ay1 * N) * (az1 * N))))
          (max (max (ax1 * N * (ay0 * N) * (az0 * N)) (ax1 * N * (ay0 * N) * (az1 * N)))
               (max (ax1 * N * (ay1 * N) * (az0 * N)) (ax1 * N * (ay1 * N) * (az1 * N)))) =
      cmax * N ^ 3 := by
    have e1 : ∀ p q r : ℤ, p * N * (q * N) * (r * N) = p * q * r * N ^ 3 := fun p q r => by ring
    dsimp only [cmax]
    simp only [e1, max_mul_nonneg hN3_nn]
  have hP_lo : cmin * N ^ 3 ≤ X * Y * Z := by rw [← hpull_min]; exact hP.1
  have hP_hi : X * Y * Z ≤ cmax * N ^ 3 := by rw [← hpull_max]; exact hP.2
  have hD3_pos : 0 < D ^ 3 := by positivity
  have hscale :
      X ^ 3 + 3 * Y ^ 3 + 9 * Z ^ 3 - 9 * (X * Y * Z) =
        D ^ 3 * znorm ⟨rx + da * N, ry + db * N, rz + dc * N⟩ := by
    dsimp only [X, Y, Z, znorm]; ring
  have hlo1 : -(D ^ 3) * N ^ 3 < (ax0 ^ 3 + 3 * ay0 ^ 3 + 9 * az0 ^ 3 - 9 * cmax) * N ^ 3 :=
    mul_lt_mul_of_pos_right hok1 hN3_pos
  have hhi1 : (ax1 ^ 3 + 3 * ay1 ^ 3 + 9 * az1 ^ 3 - 9 * cmin) * N ^ 3 < D ^ 3 * N ^ 3 :=
    mul_lt_mul_of_pos_right hok2 hN3_pos
  have hlo_all : -(D ^ 3) * N ^ 3 < D ^ 3 * znorm ⟨rx + da * N, ry + db * N, rz + dc * N⟩ := by
    have hmul : (ax0 ^ 3 + 3 * ay0 ^ 3 + 9 * az0 ^ 3 - 9 * cmax) * N ^ 3 =
        ax0 ^ 3 * N ^ 3 + 3 * (ay0 ^ 3 * N ^ 3) + 9 * (az0 ^ 3 * N ^ 3) - 9 * (cmax * N ^ 3) := by
      ring
    linarith only [hlo1, hmul, hX3_lo, hY3_lo, hZ3_lo, hP_hi, hscale]
  have hhi_all : D ^ 3 * znorm ⟨rx + da * N, ry + db * N, rz + dc * N⟩ < D ^ 3 * N ^ 3 := by
    have hmul : (ax1 ^ 3 + 3 * ay1 ^ 3 + 9 * az1 ^ 3 - 9 * cmin) * N ^ 3 =
        ax1 ^ 3 * N ^ 3 + 3 * (ay1 ^ 3 * N ^ 3) + 9 * (az1 ^ 3 * N ^ 3) - 9 * (cmin * N ^ 3) := by
      ring
    linarith only [hhi1, hmul, hX3_hi, hY3_hi, hZ3_hi, hP_lo, hscale]
  constructor
  · nlinarith only [hlo_all, hD3_pos]
  · nlinarith only [hhi_all, hD3_pos]

private lemma checkTree_sound (t : KTree) :
    ∀ lx ux ly uy lz uz D N rx ry rz : ℤ,
      0 < N → 0 < D →
      lx * N ≤ D * rx → D * rx ≤ ux * N →
      ly * N ≤ D * ry → D * ry ≤ uy * N →
      lz * N ≤ D * rz → D * rz ≤ uz * N →
      checkTree lx ux ly uy lz uz D t = true →
      ∃ da db dc : ℤ,
        -(N ^ 3) < znorm ⟨rx + da * N, ry + db * N, rz + dc * N⟩ ∧
          znorm ⟨rx + da * N, ry + db * N, rz + dc * N⟩ < N ^ 3 := by
  induction t with
  | leaf da db dc =>
    intro lx ux ly uy lz uz D N rx ry rz hN hD hx0 hx1 hy0 hy1 hz0 hz1 hok
    exact ⟨da, db, dc, boxOk_sound hN hD hx0 hx1 hy0 hy1 hz0 hz1 hok⟩
  | split axis l r ihl ihr =>
    intro lx ux ly uy lz uz D N rx ry rz hN hD hx0 hx1 hy0 hy1 hz0 hz1 hok
    fin_cases axis
    · simp only [checkTree] at hok
      split_ifs at hok with hpar
      · simp only [Bool.and_eq_true] at hok
        rcases le_total (D * rx) ((lx + ux) / 2 * N) with hle | hle
        · exact ihl lx ((lx + ux) / 2) ly uy lz uz D N rx ry rz hN hD hx0 hle hy0 hy1 hz0 hz1 hok.1
        · exact ihr ((lx + ux) / 2) ux ly uy lz uz D N rx ry rz hN hD hle hx1 hy0 hy1 hz0 hz1 hok.2
      · simp only [Bool.and_eq_true] at hok
        rcases le_total (2 * D * rx) ((lx + ux) * N) with hle | hle
        · exact ihl (2 * lx) (lx + ux) (2 * ly) (2 * uy) (2 * lz) (2 * uz) (2 * D) N rx ry rz
            hN (by linarith) (by linarith) hle (by linarith) (by linarith) (by linarith) (by linarith) hok.1
        · exact ihr (lx + ux) (2 * ux) (2 * ly) (2 * uy) (2 * lz) (2 * uz) (2 * D) N rx ry rz
            hN (by linarith) hle (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hok.2
    · simp only [checkTree] at hok
      split_ifs at hok with hpar
      · simp only [Bool.and_eq_true] at hok
        rcases le_total (D * ry) ((ly + uy) / 2 * N) with hle | hle
        · exact ihl lx ux ly ((ly + uy) / 2) lz uz D N rx ry rz hN hD hx0 hx1 hy0 hle hz0 hz1 hok.1
        · exact ihr lx ux ((ly + uy) / 2) uy lz uz D N rx ry rz hN hD hx0 hx1 hle hy1 hz0 hz1 hok.2
      · simp only [Bool.and_eq_true] at hok
        rcases le_total (2 * D * ry) ((ly + uy) * N) with hle | hle
        · exact ihl (2 * lx) (2 * ux) (2 * ly) (ly + uy) (2 * lz) (2 * uz) (2 * D) N rx ry rz
            hN (by linarith) (by linarith) (by linarith) (by linarith) hle (by linarith) (by linarith) hok.1
        · exact ihr (2 * lx) (2 * ux) (ly + uy) (2 * uy) (2 * lz) (2 * uz) (2 * D) N rx ry rz
            hN (by linarith) (by linarith) (by linarith) hle (by linarith) (by linarith) (by linarith) hok.2
    · simp only [checkTree] at hok
      split_ifs at hok with hpar
      · simp only [Bool.and_eq_true] at hok
        rcases le_total (D * rz) ((lz + uz) / 2 * N) with hle | hle
        · exact ihl lx ux ly uy lz ((lz + uz) / 2) D N rx ry rz hN hD hx0 hx1 hy0 hy1 hz0 hle hok.1
        · exact ihr lx ux ly uy ((lz + uz) / 2) uz D N rx ry rz hN hD hx0 hx1 hy0 hy1 hle hz1 hok.2
      · simp only [Bool.and_eq_true] at hok
        rcases le_total (2 * D * rz) ((lz + uz) * N) with hle | hle
        · exact ihl (2 * lx) (2 * ux) (2 * ly) (2 * uy) (2 * lz) (lz + uz) (2 * D) N rx ry rz
            hN (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hle hok.1
        · exact ihr (2 * lx) (2 * ux) (2 * ly) (2 * uy) (lz + uz) (2 * uz) (2 * D) N rx ry rz
            hN (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hle (by linarith) hok.2

private def chunk0 : KTree := (.split 0 (.split 2 (.split 1 (.leaf 0 1 0) (.split 0 (.leaf 0 1 0) (.split 2 (.split 1 (.leaf (-1) 0 0) (.leaf (-1) 0 1)) (.split 1 (.leaf (-1) 0 0) (.leaf (-1) 0 0))))) (.split 1 (.leaf 0 1 0) (.split 0 (.split 2 (.split 1 (.leaf (-1) 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf (-1) 0 0)))) (.split 2 (.split 1 (.split 0 (.leaf (-1) 0 0) (.split 2 (.leaf (-1) 0 0) (.leaf (-1) 0 0))) (.leaf (-1) 0 1)) (.split 1 (.leaf (-1) 0 0) (.leaf (-1) 0 0))))
private theorem chunk0_ok : checkTree 0 4 (-4) (-2) (-4) (-3) 8 chunk0 = true := by decide +kernel
private def chunk1 : KTree := (.split 0 (.split 2 (.split 1 (.split 0 (.split 2 (.split 1 (.split 0 (.leaf 0 1 0) (.leaf (-1) 0 1)) (.leaf (-1) 0 1)) (.leaf (-1) 0 1)) (.leaf (-1) 0 1)) (.split 0 (.leaf 1 0 0) (.split 2 (.leaf (-1) 0 1) (.split 1 (.leaf 1 0 0) (.leaf 0 0 0))))) (.split 1 (.split 0 (.leaf 0 0 0) (.leaf 1 0 0)) (.leaf 0 0 0))) (.split 2 (.split 1 (.split 0 (.split 2 (.leaf (-1) 0 1) (.leaf (-1) 0 1)) (.split 2 (.leaf (-1) 0 1) (.leaf (-1) 0 0))) (.split 0 (.split 2 (.split 1 (.leaf (-1) 0 1) (.split 0 (.split 2 (.leaf (-1) 0 1) (.split 1 (.leaf (-1) 0 1) (.leaf 0 (-1) 1))) (.split 2 (.leaf (-1) 0 1) (.leaf 0 (-1) 1)))) (.split 1 (.split 0 (.split 2 (.leaf (-1) 0 1) (.leaf 0 0 0)) (.split 2 (.split 1 (.leaf (-1) 0 1) (.leaf 0 (-1) 1)) (.split 1 (.leaf (-1) 0 0) (.leaf 0 0 0)))) (.split 0 (.leaf 0 0 0) (.leaf 0 0 0)))) (.split 2 (.split 1 (.split 0 (.split 2 (.leaf (-1) 0 1) (.split 1 (.leaf (-1) 0 1) (.leaf 0 (-1) 1))) (.leaf 0 (-1) 1)) (.split 0 (.leaf 0 (-1) 1) (.split 2 (.leaf 0 (-1) 1) (.split 1 (.leaf 0 (-1) 1) (.leaf (-1) 1 0))))) (.split 1 (.leaf 0 (-1) 1) (.split 0 (.leaf 0 0 0) (.leaf 0 0 0)))))) (.split 1 (.split 0 (.leaf (-1) 0 0) (.leaf (-1) 0 0)) (.leaf 0 0 0))))
private theorem chunk1_ok : checkTree 0 4 (-2) 0 (-4) (-3) 8 chunk1 = true := by decide +kernel
private def chunk2 : KTree := (.split 1 (.split 0 (.split 2 (.split 1 (.split 0 (.leaf (-1) 0 0) (.leaf (-1) 0 0)) (.leaf 0 0 0)) (.split 1 (.split 0 (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))) (.leaf (-1) 0 0)) (.leaf 0 0 0))
private theorem chunk2_ok : checkTree 0 4 (-4) 0 (-3) (-2) 8 chunk2 = true := by decide +kernel
private def chunk3 : KTree := (.split 2 (.split 1 (.split 0 (.split 2 (.split 1 (.split 0 (.split 2 (.split 1 (.leaf 1 0 0) (.split 0 (.leaf 1 0 0) (.split 2 (.split 1 (.leaf 1 0 0) (.leaf (-1) (-1) 0)) (.leaf 0 (-1) 1)))) (.leaf 0 0 0)) (.split 2 (.split 1 (.split 0 (.split 2 (.leaf 1 0 0) (.split 1 (.leaf 1 0 0) (.leaf 0 (-1) 1))) (.split 2 (.split 1 (.leaf (-1) 0 1) (.leaf 0 (-1) 1)) (.leaf 0 (-1) 1))) (.leaf 0 (-1) 1)) (.leaf 0 0 0))) (.split 0 (.leaf 0 (-1) 1) (.split 2 (.split 1 (.leaf 0 (-1) 1) (.split 0 (.leaf (-1) (-1) 0) (.leaf 0 0 0))) (.leaf 0 0 0)))) (.leaf 0 0 0)) (.split 2 (.split 1 (.split 0 (.split 2 (.split 1 (.leaf 0 (-1) 1) (.split 0 (.leaf 0 (-1) 1) (.split 2 (.leaf 0 (-1) 1) (.leaf 0 0 0)))) (.leaf 0 0 0)) (.split 2 (.split 1 (.split 0 (.split 2 (.leaf 0 (-1) 1) (.leaf 0 0 0)) (.leaf (-1) 1 0)) (.leaf 0 0 0)) (.leaf 0 0 0))) (.leaf 0 0 0)) (.leaf 0 0 0))) (.split 0 (.split 2 (.split 1 (.split 0 (.split 2 (.split 1 (.leaf (-1) (-1) 0) (.leaf (-1) (-1) 0)) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)) (.split 2 (.leaf 0 0 0) (.split 1 (.leaf 0 0 0) (.split 0 (.leaf 0 0 0) (.leaf (-1) (-1) 0)))))) (.split 1 (.leaf 0 0 0) (.split 0 (.leaf 0 0 0) (.split 2 (.split 1 (.leaf 0 0 0) (.leaf (-1) (-1) 0)) (.split 1 (.leaf 0 0 0) (.leaf (-1) (-1) 0))))))
private theorem chunk3_ok : checkTree 0 2 0 2 (-2) (-1) 4 chunk3 = true := by decide +kernel
private def chunk4 : KTree := (.split 1 (.split 2 (.split 1 (.split 0 (.leaf 0 0 0) (.leaf (-1) 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)) (.split 2 (.split 1 (.leaf 0 0 0) (.split 0 (.leaf 0 0 0) (.split 2 (.split 1 (.leaf 0 0 0) (.leaf (-1) (-1) 0)) (.leaf 0 0 0)))) (.leaf 0 0 0)))
private theorem chunk4_ok : checkTree 0 2 (-2) 2 (-1) 0 4 chunk4 = true := by decide +kernel
private def chunk5 : KTree := (.split 1 (.leaf 0 0 0) (.leaf 0 0 0))
private theorem chunk5_ok : checkTree 0 2 (-2) 2 0 1 4 chunk5 = true := by decide +kernel
private def chunk6 : KTree := (.split 1 (.split 0 (.leaf 0 0 0) (.split 2 (.split 1 (.leaf 0 0 0) (.leaf 0 0 0)) (.split 1 (.leaf 0 1 0) (.split 0 (.leaf 0 0 0) (.leaf (-1) 0 0))))) (.split 0 (.leaf 0 0 0) (.leaf (-1) 0 0)))
private theorem chunk6_ok : checkTree 0 4 (-4) 0 2 3 8 chunk6 = true := by decide +kernel
private def chunk7 : KTree := (.split 0 (.split 2 (.split 1 (.split 0 (.leaf 0 0 0) (.split 2 (.leaf 0 0 0) (.split 1 (.split 0 (.leaf 0 0 0) (.leaf 0 1 0)) (.leaf 0 1 (-1))))) (.split 0 (.leaf 0 0 0) (.split 2 (.leaf 0 0 0) (.leaf 0 1 (-1))))) (.split 1 (.split 0 (.split 2 (.split 1 (.leaf 0 0 0) (.leaf 1 1 0)) (.leaf 0 1 (-1))) (.leaf 0 1 (-1))) (.split 0 (.leaf 0 1 (-1)) (.split 2 (.leaf 0 1 (-1)) (.split 1 (.leaf 0 1 (-1)) (.split 0 (.leaf 0 1 (-1)) (.leaf (-1) 0 0))))))) (.split 2 (.split 1 (.split 0 (.split 2 (.leaf 0 1 0) (.leaf 0 1 (-1))) (.leaf 0 1 0)) (.split 0 (.split 2 (.split 1 (.leaf 0 1 (-1)) (.leaf (-1) 0 0)) (.split 1 (.leaf 0 1 (-1)) (.leaf (-1) 0 0))) (.leaf (-1) 0 0))) (.split 1 (.split 0 (.leaf 0 1 (-1)) (.split 2 (.split 1 (.leaf 0 1 0) (.leaf (-1) 0 0)) (.split 1 (.leaf 0 1 0) (.leaf (-1) 0 0)))) (.split 0 (.split 2 (.split 1 (.leaf 0 1 (-1)) (.leaf (-1) 0 0)) (.leaf (-1) 0 0)) (.leaf (-1) 0 0)))))
private theorem chunk7_ok : checkTree 0 4 (-4) (-2) 3 4 8 chunk7 = true := by decide +kernel
private def chunk8 : KTree := (.split 0 (.split 2 (.split 1 (.split 0 (.leaf 0 0 0) (.split 2 (.leaf 0 0 0) (.leaf (-1) 0 0))) (.leaf 0 0 0)) (.split 1 (.split 0 (.split 2 (.split 1 (.leaf 0 1 (-1)) (.split 0 (.leaf 0 0 0) (.leaf (-1) 0 0))) (.split 1 (.leaf 0 1 (-1)) (.leaf (-1) 0 0))) (.leaf (-1) 0 0)) (.leaf (-1) 0 0))) (.split 2 (.leaf (-1) 0 0) (.split 1 (.leaf (-1) 0 0) (.split 0 (.leaf (-1) 0 0) (.split 2 (.leaf (-1) 0 0) (.split 1 (.leaf (-1) 0 0) (.split 0 (.leaf (-1) 0 0) (.leaf 0 (-1) 0))))))))
private theorem chunk8_ok : checkTree 0 4 (-2) 0 3 4 8 chunk8 = true := by decide +kernel
private def chunk9 : KTree := (.leaf 0 0 0)
private theorem chunk9_ok : checkTree 0 4 0 4 2 3 8 chunk9 = true := by decide +kernel
private def chunk10 : KTree := (.split 0 (.split 2 (.leaf 0 0 0) (.split 1 (.split 0 (.split 2 (.leaf 0 0 0) (.leaf 1 0 (-1))) (.split 2 (.leaf 0 0 0) (.split 1 (.leaf (-1) 0 0) (.split 0 (.split 2 (.leaf (-1) 0 0) (.leaf 0 (-1) 0)) (.leaf 0 (-1) 0))))) (.split 0 (.split 2 (.leaf 0 0 0) (.split 1 (.split 0 (.leaf (-1) (-1) (-1)) (.leaf 0 (-1) 0)) (.leaf 0 (-1) 0))) (.leaf 0 (-1) 0)))) (.split 2 (.leaf 0 0 0) (.split 1 (.split 0 (.split 2 (.leaf 0 0 0) (.split 1 (.split 0 (.split 2 (.leaf (-1) 0 0) (.leaf 0 (-1) 0)) (.leaf 0 (-1) 0)) (.leaf 0 (-1) 0))) (.split 2 (.split 1 (.leaf (-1) 0 0) (.leaf 0 0 0)) (.split 1 (.split 0 (.leaf 0 (-1) 0) (.split 2 (.leaf 0 (-1) 0) (.split 1 (.leaf 0 (-1) 0) (.leaf 0 (-1) 0)))) (.split 0 (.split 2 (.leaf 0 (-1) 0) (.split 1 (.leaf 0 (-1) 0) (.leaf 0 (-1) 0))) (.leaf (-1) 1 (-1)))))) (.split 0 (.split 2 (.leaf 0 0 0) (.split 1 (.split 0 (.leaf 0 (-1) 0) (.split 2 (.leaf 0 0 0) (.split 1 (.leaf 0 (-1) 0) (.leaf 0 0 0)))) (.split 0 (.split 2 (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))) (.split 2 (.leaf 0 0 0) (.split 1 (.split 0 (.leaf (-1) 1 (-1)) (.split 2 (.leaf 0 0 0) (.leaf 0 0 (-1)))) (.leaf 0 0 (-1))))))))
private theorem chunk10_ok : checkTree 0 4 0 2 3 4 8 chunk10 = true := by decide +kernel
private def chunk11 : KTree := (.split 0 (.split 2 (.split 1 (.leaf 0 0 0) (.split 0 (.leaf 0 (-1) 0) (.leaf 0 0 0))) (.split 1 (.split 0 (.leaf 0 (-1) 0) (.split 2 (.leaf 0 0 0) (.split 1 (.leaf (-1) (-1) (-1)) (.leaf (-1) (-1) (-1))))) (.split 0 (.split 2 (.leaf 0 (-1) 0) (.split 1 (.leaf 0 (-1) 0) (.leaf (-1) (-1) (-1)))) (.split 2 (.split 1 (.leaf (-1) (-1) (-1)) (.split 0 (.leaf (-1) (-1) (-1)) (.leaf 0 0 0))) (.leaf 0 0 (-1)))))) (.split 2 (.split 1 (.leaf 0 0 0) (.leaf 0 0 0)) (.split 1 (.split 0 (.split 2 (.leaf 0 0 0) (.split 1 (.split 0 (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 (-1)))) (.split 2 (.leaf 0 0 0) (.leaf 0 0 (-1)))) (.split 0 (.split 2 (.leaf 0 0 0) (.leaf 0 0 (-1))) (.leaf 0 0 (-1))))))
private theorem chunk11_ok : checkTree 0 4 2 4 3 4 8 chunk11 = true := by decide +kernel

private lemma half_box_shift {N rx ry rz : ℤ} (hN : 0 < N)
    (hx0 : 0 ≤ rx) (hx1 : 2 * rx ≤ N)
    (hy0 : -N ≤ 2 * ry) (hy1 : 2 * ry ≤ N)
    (hz0 : -N ≤ 2 * rz) (hz1 : 2 * rz ≤ N) :
    ∃ da db dc : ℤ,
      -(N ^ 3) < znorm ⟨rx + da * N, ry + db * N, rz + dc * N⟩ ∧
        znorm ⟨rx + da * N, ry + db * N, rz + dc * N⟩ < N ^ 3 := by
  rcases le_total (4 * rz) (-N) with hz_a | hz_a
  · rcases le_total (4 * ry) 0 with hy_a | hy_a
    · rcases le_total (8 * rz) (-3 * N) with hz_b | hz_b
      · rcases le_total (8 * ry) (-2 * N) with hy_b | hy_b
        · exact checkTree_sound chunk0 0 4 (-4) (-2) (-4) (-3) 8 N rx ry rz hN (by decide)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) chunk0_ok
        · exact checkTree_sound chunk1 0 4 (-2) 0 (-4) (-3) 8 N rx ry rz hN (by decide)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) chunk1_ok
      · exact checkTree_sound chunk2 0 4 (-4) 0 (-3) (-2) 8 N rx ry rz hN (by decide)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) chunk2_ok
    · exact checkTree_sound chunk3 0 2 0 2 (-2) (-1) 4 N rx ry rz hN (by decide)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) chunk3_ok
  · rcases le_total (4 * rz) 0 with hz_b | hz_b
    · exact checkTree_sound chunk4 0 2 (-2) 2 (-1) 0 4 N rx ry rz hN (by decide)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) chunk4_ok
    · rcases le_total (4 * rz) N with hz_c | hz_c
      · exact checkTree_sound chunk5 0 2 (-2) 2 0 1 4 N rx ry rz hN (by decide)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) chunk5_ok
      · rcases le_total (4 * ry) 0 with hy_a | hy_a
        · rcases le_total (8 * rz) (3 * N) with hz_d | hz_d
          · exact checkTree_sound chunk6 0 4 (-4) 0 2 3 8 N rx ry rz hN (by decide)
              (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) chunk6_ok
          · rcases le_total (8 * ry) (-2 * N) with hy_b | hy_b
            · exact checkTree_sound chunk7 0 4 (-4) (-2) 3 4 8 N rx ry rz hN (by decide)
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) chunk7_ok
            · exact checkTree_sound chunk8 0 4 (-2) 0 3 4 8 N rx ry rz hN (by decide)
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) chunk8_ok
        · rcases le_total (8 * rz) (3 * N) with hz_d | hz_d
          · exact checkTree_sound chunk9 0 4 0 4 2 3 8 N rx ry rz hN (by decide)
              (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) chunk9_ok
          · rcases le_total (8 * ry) (2 * N) with hy_b | hy_b
            · exact checkTree_sound chunk10 0 4 0 2 3 4 8 N rx ry rz hN (by decide)
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) chunk10_ok
            · exact checkTree_sound chunk11 0 4 2 4 3 4 8 N rx ry rz hN (by decide)
                (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) chunk11_ok

private lemma full_box_shift {N rx ry rz : ℤ} (hN : 0 < N)
    (hx0 : -N ≤ 2 * rx) (hx1 : 2 * rx ≤ N)
    (hy0 : -N ≤ 2 * ry) (hy1 : 2 * ry ≤ N)
    (hz0 : -N ≤ 2 * rz) (hz1 : 2 * rz ≤ N) :
    ∃ da db dc : ℤ,
      -(N ^ 3) < znorm ⟨rx + da * N, ry + db * N, rz + dc * N⟩ ∧
        znorm ⟨rx + da * N, ry + db * N, rz + dc * N⟩ < N ^ 3 := by
  rcases le_total 0 rx with hrx | hrx
  · exact half_box_shift hN hrx hx1 hy0 hy1 hz0 hz1
  · obtain ⟨da, db, dc, hlo, hhi⟩ :=
      half_box_shift hN (rx := -rx) (ry := -ry) (rz := -rz)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨-da, -db, -dc, ?_, ?_⟩
    · have heq : znorm ⟨rx + -da * N, ry + -db * N, rz + -dc * N⟩ =
          -znorm ⟨-rx + da * N, -ry + db * N, -rz + dc * N⟩ := by
        simp only [znorm]; ring
      linarith
    · have heq : znorm ⟨rx + -da * N, ry + -db * N, rz + -dc * N⟩ =
          -znorm ⟨-rx + da * N, -ry + db * N, -rz + dc * N⟩ := by
        simp only [znorm]; ring
      linarith

private lemma round_div (p N : ℤ) (hN : 0 < N) :
    ∃ q : ℤ, -N ≤ 2 * (p - q * N) ∧ 2 * (p - q * N) ≤ N := by
  refine ⟨(2 * p + N) / (2 * N), ?_, ?_⟩
  · have hmod := Int.emod_nonneg (2 * p + N) (show 2 * N ≠ 0 by omega)
    rw [Int.emod_def] at hmod
    linarith
  · have hmod := Int.emod_lt_of_pos (2 * p + N) (show 0 < 2 * N by omega)
    rw [Int.emod_def] at hmod
    linarith

private lemma zdivrem_pos (x y : ZC3) (hy : 0 < znorm y) :
    ∃ q r : ZC3, x = zadd (zmul q y) r ∧ (znorm r).natAbs < (znorm y).natAbs := by
  set N := znorm y
  set p := zmul x (zadj y)
  obtain ⟨qa, hxa0, hxa1⟩ := round_div p.a N hy
  obtain ⟨qb, hxb0, hxb1⟩ := round_div p.b N hy
  obtain ⟨qc, hxc0, hxc1⟩ := round_div p.c N hy
  obtain ⟨da, db, dc, hlo, hhi⟩ :=
    full_box_shift hy hxa0 hxa1 hxb0 hxb1 hxc0 hxc1
  set q : ZC3 := ⟨qa - da, qb - db, qc - dc⟩
  set r : ZC3 := zsub x (zmul q y)
  refine ⟨q, r, ?_, ?_⟩
  · rcases x with ⟨xa, xb, xc⟩
    rcases y with ⟨ya, yb, yc⟩
    simp only [r, zadd, zsub, zmul, ZC3.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · have hradj : zmul r (zadj y) =
        ⟨p.a - qa * N + da * N, p.b - qb * N + db * N, p.c - qc * N + dc * N⟩ := by
      rcases x with ⟨xa, xb, xc⟩
      rcases y with ⟨ya, yb, yc⟩
      simp only [r, p, q, N, zsub, zmul, zadj, znorm, ZC3.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
    have hn : znorm (zmul r (zadj y)) = znorm r * N ^ 2 := by
      rw [znorm_mul, znorm_adj]
    rw [hradj] at hn
    have hN2 : 0 < N ^ 2 := by positivity
    have hlt1 : -N < znorm r := by nlinarith
    have hlt2 : znorm r < N := by nlinarith
    omega

private lemma zdivrem (x y : ZC3) (hy : y ≠ zzero) :
    ∃ q r : ZC3, x = zadd (zmul q y) r ∧ (znorm r).natAbs < (znorm y).natAbs := by
  have hny : znorm y ≠ 0 := znorm_ne_zero hy
  rcases lt_or_gt_of_ne hny with hneg | hpos
  · have hy' : 0 < znorm (zneg y) := by rw [znorm_neg]; omega
    obtain ⟨q, r, heq, hlt⟩ := zdivrem_pos x (zneg y) hy'
    refine ⟨zneg q, r, ?_, ?_⟩
    · rw [heq, zneg_mul, zmul_neg]
    · rw [znorm_neg, Int.natAbs_neg] at hlt
      exact hlt
  · exact zdivrem_pos x y hpos

private lemma zgcd_aux :
    ∀ n : ℕ, ∀ a b : ZC3, (znorm b).natAbs = n →
      ∃ g p q : ZC3, zdvd g a ∧ zdvd g b ∧ g = zadd (zmul p a) (zmul q b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hn
    by_cases hb : b = zzero
    · refine ⟨a, zone, zzero, ⟨zone, (zmul_one a).symm⟩, ⟨zzero, by rw [hb, zmul_zero]⟩, ?_⟩
      rw [zone_mul, zzero_mul, zadd_zero]
    · obtain ⟨k, r, heq, hlt⟩ := zdivrem a b hb
      rw [hn] at hlt
      obtain ⟨g, p', q', hgb, hgr, hlin⟩ := ih _ hlt b r rfl
      refine ⟨g, q', zsub p' (zmul q' k), ?_, hgb, ?_⟩
      · rcases hgb with ⟨ub, hub⟩
        rcases hgr with ⟨ur, hur⟩
        refine ⟨zadd (zmul k ub) ur, ?_⟩
        rw [heq, hub, hur, zmul_add]
        congr 1
        rw [← zmul_assoc, zmul_comm k g, zmul_assoc]
      · rcases a with ⟨aa, ab, ac⟩
        rcases b with ⟨ba, bb, bc⟩
        rcases k with ⟨ka, kb, kc⟩
        rcases r with ⟨ra, rb, rc⟩
        rcases g with ⟨ga, gb, gc⟩
        rcases p' with ⟨pa, pb, pc⟩
        rcases q' with ⟨qa, qb, qc⟩
        simp only [zadd, zsub, zmul, ZC3.mk.injEq] at heq hlin ⊢
        rcases heq with ⟨he1, he2, he3⟩
        rcases hlin with ⟨hl1, hl2, hl3⟩
        refine ⟨by rw [hl1, he1, he2, he3]; ring, by rw [hl2, he1, he2, he3]; ring, by rw [hl3, he1, he2, he3]; ring⟩

private lemma zgcd_exists (a b : ZC3) :
    ∃ g p q : ZC3, zdvd g a ∧ zdvd g b ∧ g = zadd (zmul p a) (zmul q b) :=
  zgcd_aux (znorm b).natAbs a b rfl

-- 3x3 determinant helper to show |znorm g| = d

private def det3 (r1 r2 r3 : ZC3) : ℤ :=
  r1.a * (r2.b * r3.c - r2.c * r3.b) -
  r1.b * (r2.a * r3.c - r2.c * r3.a) +
  r1.c * (r2.a * r3.b - r2.b * r3.a)

private def linComb (c : ZC3) (w1 w2 w3 : ZC3) : ZC3 :=
  ⟨c.a * w1.a + c.b * w2.a + c.c * w3.a,
   c.a * w1.b + c.b * w2.b + c.c * w3.b,
   c.a * w1.c + c.b * w2.c + c.c * w3.c⟩

private lemma det3_linComb (c1 c2 c3 w1 w2 w3 : ZC3) :
    det3 (linComb c1 w1 w2 w3) (linComb c2 w1 w2 w3) (linComb c3 w1 w2 w3) =
      det3 c1 c2 c3 * det3 w1 w2 w3 := by
  cases c1; cases c2; cases c3; cases w1; cases w2; cases w3
  simp only [det3, linComb]; ring

private def phi (x : ℤ) (u : ZC3) : ℤ :=
  u.a + u.b * x + u.c * x ^ 2

private lemma phi_mul_dvd {d x : ℤ} (hdx : d ∣ x ^ 3 - 3) (u v : ZC3) :
    d ∣ phi x (zmul u v) - phi x u * phi x v := by
  rcases hdx with ⟨k, hk⟩
  refine ⟨-(k * (u.b * v.c + u.c * v.b + u.c * v.c * x)), ?_⟩
  simp only [phi, zmul]
  linear_combination -(u.b * v.c + u.c * v.b + u.c * v.c * x) * hk

private lemma phi_add (x : ℤ) (u v : ZC3) : phi x (zadd u v) = phi x u + phi x v := by
  simp only [phi, zadd]; ring

private lemma phi_dvd_mul_of_dvd {d x : ℤ} (hdx : d ∣ x ^ 3 - 3) {u : ZC3}
    (hu : d ∣ phi x u) (v : ZC3) : d ∣ phi x (zmul u v) := by
  have h1 := phi_mul_dvd hdx u v
  have h2 : d ∣ phi x u * phi x v := dvd_mul_of_dvd_left hu _
  have h3 := dvd_add h1 h2
  simpa using h3

lemma znorm_gcd_eq_d (d x : ℤ) (hd : 0 < d) (hdx : d ∣ x ^ 3 - 3) :
    ∃ α : ZC3, znorm α = d ∧ zdvd α ⟨x, -1, 0⟩ := by
  obtain ⟨g, p, q, hgd, hgx, hlin⟩ := zgcd_exists ⟨d, 0, 0⟩ ⟨x, -1, 0⟩
  rcases hgd with ⟨z1, hz1⟩
  rcases hgx with ⟨z2, hz2⟩
  set e1 : ZC3 := ⟨d, 0, 0⟩
  set e2 : ZC3 := ⟨-x, 1, 0⟩
  set e3 : ZC3 := ⟨-(x ^ 2), 0, 1⟩
  set g1 : ZC3 := zmul g ⟨1, 0, 0⟩
  set g2 : ZC3 := zmul g ⟨0, 1, 0⟩
  set g3 : ZC3 := zmul g ⟨0, 0, 1⟩
  have hmul_lc : ∀ z : ZC3, zmul g z = linComb z g1 g2 g3 := by
    intro z; cases g; cases z; simp only [g1, g2, g3, zmul, linComb, ZC3.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  have he1 : e1 = linComb z1 g1 g2 g3 := by rw [← hmul_lc]; exact hz1
  have he2 : e2 = linComb (zneg z2) g1 g2 g3 := by
    rw [← hmul_lc, zmul_neg, ← hz2]; simp [e2, zneg]
  have he3 : e3 = linComb (zmul (zneg z2) ⟨x, 1, 0⟩) g1 g2 g3 := by
    rw [← hmul_lc, ← zmul_assoc, zmul_neg, ← hz2]
    simp only [e3, zmul, zneg, ZC3.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  have hdetE : det3 e1 e2 e3 = d := by simp only [det3, e1, e2, e3]; ring
  have hdetG : det3 g1 g2 g3 = znorm g := by
    cases g; simp only [det3, g1, g2, g3, zmul, znorm]; ring
  have hng_dvd_d : znorm g ∣ d := by
    refine ⟨det3 z1 (zneg z2) (zmul (zneg z2) ⟨x, 1, 0⟩), ?_⟩
    rw [← hdetE, ← hdetG, he1, he2, he3, det3_linComb, mul_comm]
  have hphi_g : d ∣ phi x g := by
    rw [hlin, phi_add]
    have h1 : d ∣ phi x (zmul p ⟨d, 0, 0⟩) := by
      rw [zmul_comm]
      exact phi_dvd_mul_of_dvd hdx (by simp [phi]) p
    have h2 : d ∣ phi x (zmul q ⟨x, -1, 0⟩) := by
      rw [zmul_comm]
      exact phi_dvd_mul_of_dvd hdx (by simp [phi]) q
    exact dvd_add h1 h2
  have hdecomp : ∀ w : ZC3, d ∣ phi x w → ∃ c : ZC3, w = linComb c e1 e2 e3 := by
    intro w ⟨m, hm⟩
    refine ⟨⟨m, w.b, w.c⟩, ?_⟩
    cases w
    simp only [phi] at hm
    simp only [linComb, e1, e2, e3, ZC3.mk.injEq]
    refine ⟨by linarith, by ring, by ring⟩
  obtain ⟨c1, hc1⟩ := hdecomp g1 (phi_dvd_mul_of_dvd hdx hphi_g ⟨1, 0, 0⟩)
  obtain ⟨c2, hc2⟩ := hdecomp g2 (phi_dvd_mul_of_dvd hdx hphi_g ⟨0, 1, 0⟩)
  obtain ⟨c3, hc3⟩ := hdecomp g3 (phi_dvd_mul_of_dvd hdx hphi_g ⟨0, 0, 1⟩)
  have hd_dvd_ng : d ∣ znorm g := by
    refine ⟨det3 c1 c2 c3, ?_⟩
    rw [← hdetE, ← hdetG, hc1, hc2, hc3, det3_linComb, mul_comm]
  have hcases : znorm g = d ∨ znorm g = -d := by
    have habs : (znorm g).natAbs = d.natAbs :=
      Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hng_dvd_d) (Int.natAbs_dvd_natAbs.mpr hd_dvd_ng)
    omega
  rcases hcases with hpos | hneg
  · exact ⟨g, hpos, ⟨z2, hz2⟩⟩
  · refine ⟨zneg g, by rw [znorm_neg, hneg, neg_neg], ⟨zneg z2, ?_⟩⟩
    rw [zneg_mul, zmul_neg, ← hz2]
    cases zmul g z2; simp only [zneg, neg_neg]

end OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open OMA.P_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1 in
theorem OMA.solution :
    OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro r t hdiv
  set d : ℤ := ((36 * r + 1 : ℕ) : ℤ)
  set x : ℤ := 36 * (r : ℤ) + 324 * (t : ℤ) + 4
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  obtain ⟨α, hnorm, ⟨β, hβ⟩⟩ := znorm_gcd_eq_d d x hd_pos hdiv
  rcases α with ⟨u, v, w⟩
  simp only [znorm] at hnorm
  have hv3 : v % 3 = 0 := by
    have hd9 : d % 9 = 1 := by dsimp only [d]; push_cast; omega
    have h9 : u ^ 3 + 3 * v ^ 3 = d - 9 * (w ^ 3 - u * v * w) := by linarith
    have hu9 : (u ^ 3 + 3 * v ^ 3) % 9 = 1 := by omega
    set uq := u / 3
    set u0 := u % 3
    set vq := v / 3
    set v0 := v % 3
    have hu_eq : u = 3 * uq + u0 := by omega
    have hv_eq : v = 3 * vq + v0 := by omega
    have hdiff : u ^ 3 + 3 * v ^ 3 - (u0 ^ 3 + 3 * v0 ^ 3) =
        9 * (3 * uq ^ 3 + 3 * uq ^ 2 * u0 + uq * u0 ^ 2 +
          9 * vq ^ 3 + 9 * vq ^ 2 * v0 + 3 * vq * v0 ^ 2) := by
      rw [hu_eq, hv_eq]; ring
    have hcomb : (u0 ^ 3 + 3 * v0 ^ 3) % 9 = 1 := by omega
    have hu_r : u0 = 0 ∨ u0 = 1 ∨ u0 = 2 := by omega
    have hv_r : v0 = 0 ∨ v0 = 1 ∨ v0 = 2 := by omega
    rcases hu_r with hu | hu | hu <;> rcases hv_r with hv | hv | hv <;>
      (rw [hu, hv] at hcomb; try omega)
  set v' : ℤ := v / 3
  have hv_eq : v = 3 * v' := by omega
  refine ⟨u, v', w, ?_, ?_⟩
  · rw [← hnorm, hv_eq]; ring
  · have hadj := congrArg (zmul (zadj ⟨u, v, w⟩)) hβ
    rw [← zmul_assoc, zadj_mul] at hadj
    have hcoord := congrArg ZC3.b hadj
    simp only [zmul, zadj, znorm] at hcoord
    rw [hnorm] at hcoord
    refine ⟨β.b - 3 * (w ^ 2 - u * v'), ?_⟩
    have hx_eq : x = d + 3 * (108 * (t : ℤ) + 1) := by
      dsimp only [x, d]; push_cast; ring
    rw [hx_eq, hv_eq] at hcoord
    linarith

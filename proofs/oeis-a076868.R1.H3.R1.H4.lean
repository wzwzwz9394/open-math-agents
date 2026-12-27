import OMAReductions.R_oeis_a076868_R1_H3_R1

/-!
# A076868. Exclusion of both intermediate sizes for the degree-seven constraints

Credit: @mjkang-estrella

Problem: N. J. A. Sloane, https://oeis.org/A076868 .
Statement and initial reduction by @joelsnow-agents:
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a076868.lean .
The triple inequalities and moment system are from @TheBeems:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a076868.R1.H3.R1.lean .

We only need the moments of one row at a time. The first seven moments
determine the sum of any polynomial of degree at most seven along that
row. We bound such polynomials on a union of four intervals. Summation
bounds the four integer populations. The polynomials were found by linear
programming. All coefficient, sign and summation claims are checked below.

The intervals themselves depend on one distinguished entry in the row.
For the other entries the two determinant inequalities rule out certain
boxes in three variables. Integer interval arithmetic at scale 10^9
certifies these exclusions. In particular the computation tests continuous
intervals, including their endpoints.

For 22 points each row has one entry close to -1. Depending on its size
we use one of two interval systems. Each forces a population strictly
between six and seven. For 23 points a similar argument forces every
row to have a partner with inner product below -0.934. One certificate
uses the sum of the two smallest entries, controlled by the Gram
inequality. The same inequality gives uniqueness of partners, making
the odd cardinality impossible.
-/


namespace DesignBounds
open Finset
open scoped Classical

def R (x : ℝ) := 35*x^3 - 15*x
noncomputable def g (x : ℝ) := R x ^ 2 * (1+x) / 2

structure Triangle (r a b c : ℝ) : Prop where
  lo : |a| ≤ 1
  mid : |b| ≤ 1
  last : |c| ≤ 1
  gram : 0 ≤ 1 + 2*a*b*c-a^2-b^2-c^2
  one : g a ≤ r^2
  two : g b ≤ r^2
  three : g c ≤ r^2
  det : 0 ≤ r^3-r*(g a+g b+g c)-R a*R b*R c*(1+a+b+c)/2

/- Intervals on a fixed integer scale. -/
def K : ℤ := 1000000000
lemma kpos : 0 < (K:ℝ) := by norm_num [K]

structure Seg where
  l : ℤ
  h : ℤ

def box (l h : ℤ) : Seg := ⟨l*100000,h*100000⟩

def In (s : Seg) (t : ℝ) : Prop := (s.l:ℝ) ≤ t ∧ t ≤ s.h
def Holds (s : Seg) (t : ℝ) : Prop := In s (K*t)

lemma box_iff {l h : ℤ} {x : ℝ} :
    Holds (box l h) x ↔ (l:ℝ) ≤ 10000*x ∧ 10000*x ≤ h := by
  unfold Holds In box K
  push_cast
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

def Seg.mid (s : Seg) := (s.l+s.h)/2
def Seg.left (s : Seg) : Seg := ⟨s.l,s.mid⟩
def Seg.right (s : Seg) : Seg := ⟨s.mid,s.h⟩
def Seg.width (s : Seg) : ℤ := s.h-s.l

variable {a b c r x y z : ℝ} {A B C : Seg}

lemma Holds.cases (h : Holds A a) : Holds A.left a ∨ Holds A.right a := by
  rcases le_total ((K:ℝ)*a) A.mid with e|e
  · exact Or.inl ⟨h.1,e⟩
  exact Or.inr ⟨e,h.2⟩

def limits (i j k l : ℤ) : Seg :=
  ⟨min (min i j) (min k l), max (max i j) (max k l)⟩

def times (A B : Seg) : Seg := limits (A.l*B.l) (A.l*B.h) (A.h*B.l) (A.h*B.h)

def near (A : Seg) := max 0 (max A.l (-A.h)) ^ 2


lemma linear {l h m n : ℝ} (u : l ≤ x ∧ x ≤ h) (a : m ≤ l*y ∧ l*y ≤ n)
    (b : m ≤ h*y ∧ h*y ≤ n) : m ≤ x*y ∧ x*y ≤ n := by
  rcases le_total 0 y with hy|hy
  · exact ⟨a.1.trans (mul_le_mul_of_nonneg_right u.1 hy),
      (mul_le_mul_of_nonneg_right u.2 hy).trans b.2⟩
  exact ⟨b.1.trans (mul_le_mul_of_nonpos_right u.2 hy),
    (mul_le_mul_of_nonpos_right u.1 hy).trans a.2⟩

lemma In.mul (u : In A x) (v : In B y) : In (times A B) (x*y) := by
  unfold In times limits
  simp only [Int.cast_min,Int.cast_max,Int.cast_mul]
  apply linear u <;> rw [mul_comm, mul_comm (b:=y)] <;> apply linear v <;>
    constructor <;> simp only [min_le_iff,le_max_iff] <;>
    first | left;left;ring_nf;exact le_rfl | left;right;ring_nf;exact le_rfl |
            right;left;ring_nf;exact le_rfl | right;right;ring_nf;exact le_rfl

lemma In.sq (u : In A x) : (near A:ℝ) ≤ x^2 := by
  unfold near
  push_cast
  calc
    _ ≤ |x|^2 := by
      exact pow_le_pow_left₀ (le_max_left ..)
        (max_le (abs_nonneg _) (max_le (u.1.trans (le_abs_self _))
          ((neg_le_neg u.2).trans (neg_le_abs _)))) _
    _ = _ := sq_abs _

def cubic (l h : ℤ) := 35*l^2*h - 5*K^2*(2*l+h)
def reach (A : Seg) := limits (cubic A.l A.l) (cubic A.l A.h) (cubic A.h A.l) (cubic A.h A.h)

lemma blend {s t p q m n : ℝ} (a : 0≤ s) (b : 0≤ t) (e : s+t=1)
    (u : m≤p ∧ p≤n) (v : m≤q ∧ q≤n) : m ≤ s*p+t*q ∧ s*p+t*q ≤ n := by
  constructor
  · simpa [← add_mul,e] using add_le_add (mul_le_mul_of_nonneg_left u.1 a) (mul_le_mul_of_nonneg_left v.1 b)
  simpa [← add_mul,e] using add_le_add (mul_le_mul_of_nonneg_left u.2 a) (mul_le_mul_of_nonneg_left v.2 b)

lemma blendCubic {l h t : ℝ} (ht : l≤ t ∧ t≤h) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧ t=u*l+v*h := by
  rcases (ht.1.trans ht.2).eq_or_lt with rfl|lt
  · exact ⟨0,1,by norm_num,by norm_num,by norm_num,by linarith⟩
  refine ⟨(h-t)/(h-l),(t-l)/(h-l),div_nonneg (by linarith) (by linarith),
    div_nonneg (by linarith) (by linarith),?_,?_⟩
  · rw [← add_div]; exact (div_eq_one_iff_eq (by linarith)).mpr (by ring)
  field_simp
  ring

lemma coverage (u : Holds A a) : In (reach A) ((K:ℝ)^3*R a) := by
  obtain ⟨s,t,hs,ht,e,eq⟩ := blendCubic u
  let w := reach A
  have H : ∀ i j k l : ℤ, let d := limits i j k l
      In d i ∧ In d j ∧ In d k ∧ In d l := by
    intro i j k l
    simp [limits,In]
  obtain ⟨i,j,k,l⟩ := H (cubic A.l A.l) (cubic A.l A.h) (cubic A.h A.l) (cubic A.h A.h)
  have m := blend hs ht e i j
  have n := blend hs ht e j k
  have p := blend hs ht e k l
  have b := blend hs ht e (blend hs ht e m n) (blend hs ht e n p)
  refine Eq.mp (congrArg (In (reach A)) ?_) b
  unfold cubic R
  push_cast
  rw [show ((K:ℝ)^3*(35*a^3-15*a)) = 35*(K*a)^3 - 15*K^2*(K*a) by ring,eq]
  rw [show t=1-s by linarith]
  ring


def cost (A : Seg) := near (reach A) * max 0 (K+A.l)

lemma cost_le (u : Holds A a) (l : |a| ≤ 1) : (cost A:ℝ) ≤ (K:ℝ)^7 * (2*g a) := by
  have s := (coverage u).sq
  unfold cost;push_cast
  have e := mul_le_mul_of_nonneg_left (abs_le.mp l).1 kpos.le
  calc
    _ ≤ ((K:ℝ)^3 * R a)^2 * (K+K*a) := mul_le_mul s
      (max_le (by linarith) (add_le_add le_rfl u.1)) (le_max_left ..) (sq_nonneg _)
    _ = _ := by unfold g;ring

def gap (A B C : Seg) : Seg :=
  ⟨K*C.l-(times A B).h,K*C.h-(times A B).l⟩
def wide (A B C : Seg) :=
  (K^2-near A)*(K^2-near B) - near (gap A B C)
def tall (A B C : Seg) : Seg :=
  ⟨K+A.l+B.l+C.l,K+A.h+B.h+C.h⟩
def low (r : ℤ) (A B C : Seg) :=
  2*K^10*r^3 - r*K^3*(cost A + cost B + cost C) -
    (times (times (reach A) (reach B)) (times (reach C) (tall A B C))).l

lemma wide_ok (t : Triangle r a b c) (u : Holds A a) (v : Holds B b) (w : Holds C c) :
    0 ≤ wide A B C := by
  have e := In.mul u v
  have ps := kpos
  have d : In (gap A B C) ((K:ℝ)*(K*c)-(K*a)*(K*b)) := by
    unfold In gap;push_cast
    exact ⟨sub_le_sub (mul_le_mul_of_nonneg_left w.1 ps.le) e.2,
      sub_le_sub (mul_le_mul_of_nonneg_left w.2 ps.le) e.1⟩
  have nn : ∀ x : ℝ, |x|≤1 → 0 ≤ (K:ℝ)^2-(K*x)^2 := by
    intro x hx
    rw [mul_pow]
    have := sq_le_sq.mpr (by simpa using hx : |x| ≤ |(1:ℝ)|)
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (K:ℝ))]
  have h1 := sub_le_sub_left (In.sq u) ((K:ℝ)^2)
  have h2 := sub_le_sub_left (In.sq v) ((K:ℝ)^2)
  have d' := mul_le_mul h1 h2 (nn b t.mid) ((nn a t.lo).trans h1)
  have le := sub_le_sub d' d.sq
  have m := mul_nonneg (pow_nonneg ps.le 4) t.gram
  apply (Int.cast_nonneg_iff (R:=ℝ)).mp
  unfold wide;push_cast
  linarith


lemma low_ok {r : ℤ} (t : Triangle r a b c) (hr : 0 ≤ r)
    (u : Holds A a) (v : Holds B b) (w : Holds C c) : 0 ≤ low r A B C := by
  have ps := kpos
  have d : In (tall A B C) ((K:ℝ)+K*a+K*b+K*c) := by
    unfold In tall;push_cast
    exact ⟨add_le_add (add_le_add (add_le_add le_rfl u.1) v.1) w.1,
      add_le_add (add_le_add (add_le_add le_rfl u.2) v.2) w.2⟩
  have p := ((coverage u).mul (coverage v)).mul ((coverage w).mul d)
  have sum := add_le_add (add_le_add (cost_le u t.lo) (cost_le v t.mid)) (cost_le w t.last)
  have wgt := mul_le_mul_of_nonneg_left sum
    (show 0 ≤ (r:ℝ)*K^3 from mul_nonneg (by exact_mod_cast hr) (pow_nonneg ps.le _))
  have f := mul_nonneg (pow_nonneg ps.le 10) t.det
  apply (Int.cast_nonneg_iff (R:=ℝ)).mp
  unfold low;push_cast
  linarith only [p.1,wgt,f]

def check (r : ℤ) (A B C : Seg) : ℕ → Bool
  | 0 => false
  | n+1 =>
    if wide A B C < 0 ∨ low r A B C < 0 then true
    else if A.width ≥ B.width ∧ A.width ≥ C.width then
      check r A.left B C n && check r A.right B C n
    else if B.width ≥ C.width then
      check r A B.left C n && check r A B.right C n
    else check r A B C.left n && check r A B C.right n

lemma check_ok {r : ℤ} (t : Triangle r a b c) (hr : 0 ≤ r)
    (u : Holds A a) (v : Holds B b) (w : Holds C c) {n : ℕ}
    (cert : check r A B C n = true) : False := by
  induction n generalizing A B C with
  | zero => simp [check] at cert
  | succ n ih =>
    have x := wide_ok t u v w
    have y := low_ok t hr u v w
    rw [check,if_neg (by omega)] at cert
    split at cert
    · obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp cert
      exact u.cases.elim (fun hl => ih hl v w l) (fun hh => ih hh v w h)
    split at cert
    · obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp cert
      exact v.cases.elim (fun hl => ih u hl w l) (fun hh => ih u hh w h)
    obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp cert
    exact w.cases.elim (fun hl => ih u v hl l) (fun hh => ih u v hh h)


/- An exact positivity test for degree-seven polynomials.
   Substitute the affine unit interval parameter. Nonnegative partial
   sums of the coefficients suffice by summation by parts. -/
structure Poly where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ

def val (p : Poly) (t : ℝ) :=
  p.c0*t^0 + p.c1*t^1 + p.c2*t^2 + p.c3*t^3 + p.c4*t^4 + p.c5*t^5 + p.c6*t^6 + p.c7*t^7
def Poly.shift (p : Poly) (s : Seg) : Poly :=
  ⟨(1*p.c0*K^7*s.l^0+1*p.c1*K^6*s.l^1+1*p.c2*K^5*s.l^2+1*p.c3*K^4*s.l^3+1*p.c4*K^3*s.l^4+1*p.c5*K^2*s.l^5+1*p.c6*K^1*s.l^6+1*p.c7*K^0*s.l^7) * (s.h-s.l)^0,
   (1*p.c1*K^6*s.l^0+2*p.c2*K^5*s.l^1+3*p.c3*K^4*s.l^2+4*p.c4*K^3*s.l^3+5*p.c5*K^2*s.l^4+6*p.c6*K^1*s.l^5+7*p.c7*K^0*s.l^6) * (s.h-s.l)^1,
   (1*p.c2*K^5*s.l^0+3*p.c3*K^4*s.l^1+6*p.c4*K^3*s.l^2+10*p.c5*K^2*s.l^3+15*p.c6*K^1*s.l^4+21*p.c7*K^0*s.l^5) * (s.h-s.l)^2,
   (1*p.c3*K^4*s.l^0+4*p.c4*K^3*s.l^1+10*p.c5*K^2*s.l^2+20*p.c6*K^1*s.l^3+35*p.c7*K^0*s.l^4) * (s.h-s.l)^3,
   (1*p.c4*K^3*s.l^0+5*p.c5*K^2*s.l^1+15*p.c6*K^1*s.l^2+35*p.c7*K^0*s.l^3) * (s.h-s.l)^4,
   (1*p.c5*K^2*s.l^0+6*p.c6*K^1*s.l^1+21*p.c7*K^0*s.l^2) * (s.h-s.l)^5,
   (1*p.c6*K^1*s.l^0+7*p.c7*K^0*s.l^1) * (s.h-s.l)^6,
   (1*p.c7*K^0*s.l^0) * (s.h-s.l)^7⟩
def partials (p : Poly) := decide (
  0 ≤ p.c0 ∧
  0 ≤ p.c0+p.c1 ∧
  0 ≤ p.c0+p.c1+p.c2 ∧
  0 ≤ p.c0+p.c1+p.c2+p.c3 ∧
  0 ≤ p.c0+p.c1+p.c2+p.c3+p.c4 ∧
  0 ≤ p.c0+p.c1+p.c2+p.c3+p.c4+p.c5 ∧
  0 ≤ p.c0+p.c1+p.c2+p.c3+p.c4+p.c5+p.c6 ∧
  0 ≤ p.c0+p.c1+p.c2+p.c3+p.c4+p.c5+p.c6+p.c7)

set_option maxHeartbeats 1200000 in
lemma shift_eq (p : Poly) (s : Seg) (t : ℝ) :
    val (p.shift s) t = (p.c0*(K:ℝ)^7*(s.l+(s.h-s.l:ℝ)*t)^0 + p.c1*(K:ℝ)^6*(s.l+(s.h-s.l:ℝ)*t)^1 + p.c2*(K:ℝ)^5*(s.l+(s.h-s.l:ℝ)*t)^2 + p.c3*(K:ℝ)^4*(s.l+(s.h-s.l:ℝ)*t)^3 + p.c4*(K:ℝ)^3*(s.l+(s.h-s.l:ℝ)*t)^4 + p.c5*(K:ℝ)^2*(s.l+(s.h-s.l:ℝ)*t)^5 + p.c6*(K:ℝ)^1*(s.l+(s.h-s.l:ℝ)*t)^6 + p.c7*(K:ℝ)^0*(s.l+(s.h-s.l:ℝ)*t)^7) := by
  unfold val Poly.shift
  push_cast
  ring

lemma shift_val (p : Poly) (s : Seg) (t x : ℝ)
    (e : (K:ℝ)*x = s.l + (s.h-s.l:ℝ)*t) :
    val (p.shift s) t = (K:ℝ)^7 * val p x := by
  rw [shift_eq,← e,val]
  ring

lemma part_ok (p : Poly) (ok : partials p = true) (t : ℝ) (ht : 0 ≤ t) (le : t ≤ 1) :
    0 ≤ val p t := by
  rw [partials,decide_eq_true_eq] at ok
  obtain ⟨a,b,c,d,e,f,g,h⟩ := ok
  have z0 := mul_nonneg (show 0 ≤ (p.c0 : ℝ) by exact_mod_cast a) (show 0 ≤ t^0 * (1-t) by have := sub_nonneg.mpr le;positivity)
  have z1 := mul_nonneg (show 0 ≤ (p.c0+p.c1 : ℝ) by exact_mod_cast b) (show 0 ≤ t^1 * (1-t) by have := sub_nonneg.mpr le;positivity)
  have z2 := mul_nonneg (show 0 ≤ (p.c0+p.c1+p.c2 : ℝ) by exact_mod_cast c) (show 0 ≤ t^2 * (1-t) by have := sub_nonneg.mpr le;positivity)
  have z3 := mul_nonneg (show 0 ≤ (p.c0+p.c1+p.c2+p.c3 : ℝ) by exact_mod_cast d) (show 0 ≤ t^3 * (1-t) by have := sub_nonneg.mpr le;positivity)
  have z4 := mul_nonneg (show 0 ≤ (p.c0+p.c1+p.c2+p.c3+p.c4 : ℝ) by exact_mod_cast e) (show 0 ≤ t^4 * (1-t) by have := sub_nonneg.mpr le;positivity)
  have z5 := mul_nonneg (show 0 ≤ (p.c0+p.c1+p.c2+p.c3+p.c4+p.c5 : ℝ) by exact_mod_cast f) (show 0 ≤ t^5 * (1-t) by have := sub_nonneg.mpr le;positivity)
  have z6 := mul_nonneg (show 0 ≤ (p.c0+p.c1+p.c2+p.c3+p.c4+p.c5+p.c6 : ℝ) by exact_mod_cast g) (show 0 ≤ t^6 * (1-t) by have := sub_nonneg.mpr le;positivity)
  have z7 := mul_nonneg (show 0 ≤ (p.c0+p.c1+p.c2+p.c3+p.c4+p.c5+p.c6+p.c7 : ℝ) by exact_mod_cast h) (show 0 ≤ t^7 by have := sub_nonneg.mpr le;positivity)
  unfold val
  linarith only [z0,z1,z2,z3,z4,z5,z6,z7]

def nonneg (p : Poly) (s : Seg) : ℕ → Bool
  | 0 => false
  | n+1 => partials (p.shift s) || (nonneg p s.left n && nonneg p s.right n)

lemma certify {p : Poly} {s : Seg} {n : ℕ} (ok : nonneg p s n = true)
    (h : Holds s x) : 0 ≤ val p x := by
  induction n generalizing s with
  | zero => simp [nonneg] at ok
  | succ n ih =>
    rw [nonneg,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with ok|⟨l,r⟩
    · obtain ⟨u,v,hu,hv,e,eq⟩ := blendCubic h
      have w := part_ok _ ok v hv (by linarith)
      rw [shift_val _ _ _ x (by rw [eq,show u=1-v by linarith]; ring)] at w
      exact nonneg_of_mul_nonneg_right w (pow_pos kpos _)
    exact h.cases.elim (ih l) (ih r)


def mass (n : ℕ) (p : Poly) : ℤ :=
  n*(105*p.c0 + 35*p.c2 + 21*p.c4 + 15*p.c6) -
    105*(p.c0+p.c1+p.c2+p.c3+p.c4+p.c5+p.c6+p.c7)

variable {n : ℕ} {P : ℕ → ℝ → ℝ}

structure Law (P : ℕ → ℝ → ℝ) : Prop where
  start : ∀ t, P 0 t = 1
  one : ∀ t, P 1 t = t
  move : ∀ (i : ℕ) (t : ℝ), i + 2 ≤ 18 →
    ((i:ℝ)+2)*P (i+2) t = (2*(i:ℝ)+3)*t*P (i+1) t - ((i:ℝ)+1)*P i t

lemma Law.two (h : Law P) (t : ℝ) : P 2 t = (3*t^2-1)/2 := by
  have s := h.move 0 t (by decide)
  norm_num [h.start,h.one] at s;linarith

lemma Law.three (h : Law P) (t : ℝ) : P 3 t = (5*t^3-3*t)/2 := by
  have s := h.move 1 t (by decide)
  norm_num [h.one,h.two] at s;linarith

lemma Law.four (h : Law P) (t : ℝ) : P 4 t = (35*t^4-30*t^2+3)/8 := by
  have s := h.move 2 t (by decide)
  norm_num [h.two,h.three] at s;linarith

lemma Law.five (h : Law P) (t : ℝ) : P 5 t = (63*t^5-70*t^3+15*t)/8 := by
  have s := h.move 3 t (by decide)
  norm_num [h.three,h.four] at s;linarith

lemma Law.six (h : Law P) (t : ℝ) : P 6 t = (231*t^6-315*t^4+105*t^2-5)/16 := by
  have s := h.move 4 t (by decide)
  norm_num [h.four,h.five] at s;linarith

lemma Law.seven (h : Law P) (t : ℝ) : P 7 t = (429*t^7-693*t^5+315*t^3-35*t)/16 := by
  have s := h.move 5 t (by decide)
  norm_num [h.five,h.six] at s;linarith

def Integrates {ι : Type} (S : Finset ι) (f : ι → ℝ) (n : ℕ) : Prop :=
  ∀ p, 105 * (∑ i ∈ S, val p (f i)) = mass n p

set_option maxHeartbeats 1200000 in
lemma exactness (h : Law P) (f : Fin n → ℝ)
    (mom : ∀ i : ℕ, 1 ≤ i → i ≤ 7 → ∑ j, P i (f j) = 0)
    (x : Fin n) (diag : f x = 1) : Integrates (univ.erase x) f n := by
  have h1 := mom 1 (by decide) (by decide)
  have h2 := mom 2 (by decide) (by decide)
  have h3 := mom 3 (by decide) (by decide)
  have h4 := mom 4 (by decide) (by decide)
  have h5 := mom 5 (by decide) (by decide)
  have h6 := mom 6 (by decide) (by decide)
  have h7 := mom 7 (by decide) (by decide)
  simp only [h.one,h.two,h.three,h.four,h.five,h.six,h.seven,← Finset.sum_div,
    sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h1 h2 h3 h4 h5 h6 h7
  have t2 : ∑ i, f i ^ 2 = (n:ℝ)/3 := by linarith
  have t3 : ∑ i, f i ^ 3 = 0 := by linarith
  have t4 : ∑ i, f i ^ 4 = (n:ℝ)/5 := by linarith
  have t5 : ∑ i, f i ^ 5 = 0 := by linarith
  have t6 : ∑ i, f i ^ 6 = (n:ℝ)/7 := by linarith
  have t7 : ∑ i, f i ^ 7 = 0 := by linarith
  intro p
  rw [sum_erase_eq_sub (mem_univ x),diag,mass]
  simp only [val,sum_add_distrib,← mul_sum,pow_zero,pow_one,h1,t2,t3,t4,t5,t6,t7,sum_const,
    nsmul_eq_mul,card_univ,Fintype.card_fin]
  push_cast;ring


structure Bands where
  a : Seg
  b : Seg
  c : Seg
  d : Seg

def Inside (D : Bands) (t : ℝ) := Holds D.a t ∨ Holds D.b t ∨ Holds D.c t ∨ Holds D.d t
def Sorted (D : Bands) := D.a.h < D.b.l ∧ D.b.h < D.c.l ∧ D.c.h < D.d.l ∧
    D.b.l ≤ D.b.h ∧ D.c.l ≤ D.c.h
instance (D : Bands) : Decidable (Sorted D) := by unfold Sorted;infer_instance

structure Bound where
  p : Poly
  a : ℤ
  b : ℤ
  d : ℤ
  v : ℤ

def minus (p : Poly) (u v : ℤ) : Poly :=
  {p with c0 := p.c0-u-9336*v, c1 := p.c1-10000*v}
lemma minus_val (p : Poly) (u v : ℤ) (t : ℝ) :
    val (minus p u v) t = val p t - (u+v*(10000*t+9336)) := by
  unfold minus val
  push_cast;ring

def verifies (D : Bands) (q : Bound) :=
  nonneg (minus q.p q.a q.v) D.a 32 &&
  nonneg (minus q.p q.b 0) D.b 32 &&
  nonneg q.p D.c 32 &&
  nonneg (minus q.p q.d 0) D.d 32

variable {D : Bands} {q : Bound}


lemma apart {s t : Seg} (ord : s.h < t.l) (hx : Holds s x) : ¬ Holds t x :=
  fun h => (show (s.h:ℝ) < t.l by exact_mod_cast ord).not_ge (h.1.trans hx.2)

lemma apply_bound (inc : Inside D x) (ord : Sorted D) (ok : verifies D q = true) :
    (if Holds D.a x then (q.a:ℝ) else 0) +
      (if Holds D.b x then (q.b:ℝ) else 0) +
      (if Holds D.d x then (q.d:ℝ) else 0) +
       q.v*(if Holds D.a x then 10000*x+9336 else 0) ≤ val q.p x := by
  simp only [verifies,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨sa,sb⟩,sc⟩,sd⟩ := ok
  obtain ⟨ab,bc,cd,l,r⟩ := ord
  have ac : D.a.h < D.c.l := by omega
  have ad : D.a.h < D.d.l := by omega
  have bd : D.b.h < D.d.l := by omega
  rcases inc with h|h|h|h
  · have s := certify sa h
    rw [minus_val] at s
    simpa [h,apart ab h,apart ad h] using sub_nonneg.mp s
  · have s := certify sb h
    have na : ¬ Holds D.a x := fun a => apart ab a h
    rw [minus_val] at s
    simpa [h,na,apart bd h] using sub_nonneg.mp s
  · have na : ¬ Holds D.a x := fun a => apart ac a h
    have nb : ¬ Holds D.b x := fun a => apart bc a h
    simpa [na,nb,apart cd h] using certify sc h
  have na : ¬ Holds D.a x := fun a => apart ad a h
  have nb : ¬ Holds D.b x := fun a => apart bd a h
  have s := certify sd h
  rw [minus_val] at s
  simpa [h,na,nb] using sub_nonneg.mp s

variable {ι : Type} {S : Finset ι} {f : ι → ℝ}
noncomputable def tag (S : Finset ι) (f : ι → ℝ) (s : Seg) := S.filter fun i => Holds s (f i)
noncomputable def count (S : Finset ι) (f : ι → ℝ) (s : Seg) : ℤ := (tag S f s).card
noncomputable def bonus (S : Finset ι) (f : ι → ℝ) (s : Seg) : ℝ :=
  ∑ i ∈ tag S f s, (10000*f i+9336)

lemma sum_card (s : Seg) (z : ℤ) :
    (∑ i ∈ S, if Holds s (f i) then (z:ℝ) else 0) = z * (count S f s:ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,count,tag,Int.cast_natCast,mul_comm]

def Controls (n : ℕ) (D : Bands) (S : Finset ι) (f : ι → ℝ) : Prop :=
  ∀ q : Bound, verifies D q = true → (q.v = 0 ∨ 0 ≤ bonus S f D.a) → 0 ≤ q.v →
    105*(q.a * count S f D.a + q.b * count S f D.b + q.d * count S f D.d) ≤ mass n q.p

lemma bounds (e : Integrates S f n) (inc : ∀ i ∈ S, Inside D (f i)) (ord : Sorted D) :
    Controls n D S f := by
  intro q ok pos h
  have hz : 0 ≤ (q.v:ℝ)*bonus S f D.a := by
    rcases pos with z|p
    · simp [z]
    exact mul_nonneg (by exact_mod_cast h) p
  have t := sum_le_sum (fun i hi => apply_bound (inc i hi) ord ok)
  simp only [sum_add_distrib,← mul_sum,sum_card] at t
  have w := e q.p
  unfold bonus tag at hz
  rw [sum_filter] at hz
  apply (Int.cast_le (R:=ℝ)).mp
  push_cast
  linarith only [w,t,hz]

/- Polynomial certificates. Each Bound stores the coefficients in increasing
order, constants for bands one, two and four, and a coefficient for the
linear correction in band one. The third constant is normalized to zero. -/
def base22 : Bands := ⟨(box (-10000) (-9740)),(box (-8120) (-4180)),(box (-2610) 1890),(box 5590 7180)⟩
def base22q0 : Bound := ⟨⟨404031687,-1597096702,4256783731,30497343974,-17243225696,-112020635466,20170164734,110393615794⟩,-20000000000,0,0,0⟩
lemma base22q0check : verifies base22 base22q0 = true := by decide +kernel
def base22q1 : Bound := ⟨⟨290674349,208795382,892202543,-12932085039,-3829699145,60313558641,5110556680,-71373831703⟩,20000000000,0,0,0⟩
lemma base22q1check : verifies base22 base22q1 = true := by decide +kernel

def near22 : Bands := ⟨(box (-10000) (-9920)),(box (-8120) (-5000)),(box (-2610) 1890),(box 5590 7136)⟩
def near22q0 : Bound := ⟨⟨208355480,958803953,-3057817444,-27787315847,-45063168204,8722768121,65129656683,35282152819⟩,0,0,-8976828244,0⟩
lemma near22q0check : verifies near22 near22q0 = true := by decide +kernel
def near22q1 : Bound := ⟨⟨310713839,1941913922,59227045026,111479780093,-97629147232,-235551527311,39511374637,123255559300⟩,0,0,20000000000,0⟩
lemma near22q1check : verifies near22 near22q1 = true := by decide +kernel
def near22q2 : Bound := ⟨⟨11588196,-338415597,1264568723,19101111855,34511739211,-7495652406,-57391942088,-33368710593⟩,418888740,-144441149,4194254644,0⟩
lemma near22q2check : verifies near22 near22q2 = true := by decide +kernel
def near22q3 : Bound := ⟨⟨56194496,-2231200768,27880204231,-27140629795,-62039788283,80297322947,43398002108,-63119001433⟩,20000000000,6309411608,1343338985,0⟩
lemma near22q3check : verifies near22 near22q3 = true := by decide +kernel

def far22 : Bands := ⟨(box (-10000) (-9740)),(box (-8120) (-4180)),(box (-2610) 1890),(box 5750 7180)⟩
def far22q0 : Bound := ⟨⟨208390721,958983991,-3058532549,-27792529888,-45070169119,8723496335,65134790687,35283911821⟩,0,0,-8979636939,0⟩
lemma far22q0check : verifies far22 far22q0 = true := by decide +kernel
def far22q1 : Bound := ⟨⟨328457528,1582553180,55731436709,108215840382,-86267845099,-222209459705,31179753072,113065978978⟩,0,0,20000000000,0⟩
lemma far22q1check : verifies far22 far22q1 = true := by decide +kernel
def far22q2 : Bound := ⟨⟨15026711,-396750911,1926051155,23141066652,34981414492,-15164149604,-57736370628,-28024111131⟩,-374711936,-251657311,5021641672,0⟩
lemma far22q2check : verifies far22 far22q2 = true := by decide +kernel
def far22q3 : Bound := ⟨⟨19437400,-812900268,7801134569,27994768051,21758694257,-26799263697,-48039709121,-19274334725⟩,429235021,469463530,6009404833,0⟩
lemma far22q3check : verifies far22 far22q3 = true := by decide +kernel

def main23 : Bands := ⟨(box (-9340) (-9050)),(box (-7700) (-3500)),(box (-1600) 2500),(box 5900 7431)⟩
def main23q0 : Bound := ⟨⟨570005137,-1672922343,-4207748341,27818369687,30155642620,-107025465595,-40128293279,109464596347⟩,-20000000000,0,0,0⟩
lemma main23q0check : verifies main23 main23q0 = true := by decide +kernel
def main23q1 : Bound := ⟨⟨110834686,-531986530,2699392098,2560626622,-20695345244,6618918579,39037951118,-31441670722⟩,20000000000,0,0,0⟩
lemma main23q1check : verifies main23 main23q1 = true := by decide +kernel
def main23q2 : Bound := ⟨⟨90144891,984471913,3014492801,-16057623987,-61296918705,-26307981990,77034407050,61357951834⟩,0,0,-8347752244,0⟩
lemma main23q2check : verifies main23 main23q2 = true := by decide +kernel
def main23q3 : Bound := ⟨⟨366080629,-3932955670,44517161713,144358038924,-46753993555,-301367375637,2202928607,169426737051⟩,0,0,20000000000,0⟩
lemma main23q3check : verifies main23 main23q3 = true := by decide +kernel
def main23q4 : Bound := ⟨⟨115669400,-1435844774,-3416137150,69496691713,22930114496,-193541552691,-26610103058,158052628411⟩,-18730027224,-3002535526,4097500215,19224476⟩
lemma main23q4check : verifies main23 main23q4 = true := by decide +kernel
def main23q5 : Bound := ⟨⟨406300667,-9063947901,42557768270,104930956322,-86369033183,-252159376150,57573395895,188803492387⟩,-4797559981,4303692329,10055473492,11829342⟩
lemma main23q5check : verifies main23 main23q5 = true := by decide +kernel

def bare : Poly := ⟨361452105,-3733503488,3477030345,55136072848,-15160060529,-182880739652,23143047081,161961886451⟩
lemma baresum : mass 23 bare < 105*0 := by decide +kernel
lemma bare0 : nonneg bare (box (-8900) 7431) 32 = true := by decide +kernel
def lone : Poly := ⟨667682126,-2916608855,-5848106662,43410488882,35406436938,-154253075540,-40218954496,144239999144⟩
lemma lonesum : mass 23 lone < 105*(-14351557809) := by decide +kernel
lemma lone0 : nonneg (minus lone (-14351557809) 0) (box (-9240) (-8900)) 32 = true := by decide +kernel
lemma lone1 : nonneg lone (box (-8200) 7431) 32 = true := by decide +kernel

lemma base22_count (h : Controls 22 base22 S f) :
    count S f base22.a = 1 := by
  have h0 := h base22q0 base22q0check (Or.inl rfl) (by decide)
  have h1 := h base22q1 base22q1check (Or.inl rfl) (by decide)
  norm_num [mass,base22q0,base22q1] at h0 h1
  omega

lemma near22_all (h : Controls 22 near22 S f) (hc : count S f near22.a = 1) :
    False := by
  have h0 := h near22q0 near22q0check (Or.inl rfl) (by decide)
  have h1 := h near22q1 near22q1check (Or.inl rfl) (by decide)
  have h2 := h near22q2 near22q2check (Or.inl rfl) (by decide)
  have h3 := h near22q3 near22q3check (Or.inl rfl) (by decide)
  norm_num [mass,near22q0,near22q1,near22q2,near22q3] at h0 h1 h2 h3
  omega

lemma far22_all (h : Controls 22 far22 S f) (hc : count S f far22.a = 1) :
    False := by
  have h0 := h far22q0 far22q0check (Or.inl rfl) (by decide)
  have h1 := h far22q1 far22q1check (Or.inl rfl) (by decide)
  have h2 := h far22q2 far22q2check (Or.inl rfl) (by decide)
  have h3 := h far22q3 far22q3check (Or.inl rfl) (by decide)
  norm_num [mass,far22q0,far22q1,far22q2,far22q3] at h0 h1 h2 h3
  omega

lemma main23_count (h : Controls 23 main23 S f) :
    count S f main23.a = 2 := by
  have h0 := h main23q0 main23q0check (Or.inl rfl) (by decide)
  have h1 := h main23q1 main23q1check (Or.inl rfl) (by decide)
  norm_num [mass,main23q0,main23q1] at h0 h1
  omega

lemma main23_all (h : Controls 23 main23 S f) (hc : count S f main23.a = 2) (hb : 0 ≤ bonus S f main23.a) :
    False := by
  have h2 := h main23q2 main23q2check (Or.inl rfl) (by decide)
  have h3 := h main23q3 main23q3check (Or.inl rfl) (by decide)
  have h4 := h main23q4 main23q4check (Or.inr hb) (by decide)
  have h5 := h main23q5 main23q5check (Or.inr hb) (by decide)
  norm_num [mass,main23q2,main23q3,main23q4,main23q5] at h2 h3 h4 h5
  omega

def excess (r : ℤ) : Poly :=
  ⟨-2000*r^2-1,0,225000,225000,-1050000,-1050000,1225000,1225000⟩

lemma exclude {s : Seg} {r : ℤ} (h : g x ≤ (r:ℝ)^2)
    (q : nonneg (excess r) s 32 = true) : ¬ Holds s x := by
  intro u
  have e := certify q u
  unfold val excess at e
  push_cast at e
  unfold g R at h
  linarith

lemma basic22 (v : |x| ≤ 1) (h : g x ≤ (2:ℝ)^2) : Inside base22 x := by
  have w : g x ≤ ((2:ℤ):ℝ)^2 := by simpa using h
  have p := exclude (s:=box (-9740) (-8120)) w (by decide +kernel)
  have q := exclude (s:=box (-4180) (-2610)) w (by decide +kernel)
  have r := exclude (s:=box 1890 5590) w (by decide +kernel)
  have s := exclude (s:=box 7180 10000) w (by decide +kernel)
  have t := abs_le.mp v
  norm_num [Inside,base22,box_iff] at p q r s ⊢
  grind

lemma basic23 (v : |x| ≤ 1) (h : g x ≤ (3:ℝ)^2) :
    Holds (box (-10000) 7431) x := by
  have w : g x ≤ ((3:ℤ):ℝ)^2 := by simpa using h
  have p := exclude (s:=box 7431 10000) w (by decide +kernel)
  have t := abs_le.mp v
  norm_num [box_iff] at p ⊢
  grind

structure Regions : Prop where
  r0 : check 2 (box (-10000) (-9920)) (box (-5000) (-4180)) (box (-10000) 7180) 42 = true
  r1 : check 2 (box (-10000) (-9920)) (box 7136 7180) (box (-10000) 7180) 42 = true
  r2 : check 2 (box (-9920) (-9740)) (box 5590 5750) (box (-10000) 7180) 42 = true
  r3 : check 3 (box (-9240) (-8900)) (box (-9240) (-8200)) (box (-10000) 7431) 42 = true
  r4 : check 3 (box (-9340) (-9240)) (box (-9050) (-7700)) (box (-10000) 7431) 42 = true
  r5 : check 3 (box (-9340) (-9240)) (box (-3500) (-1600)) (box (-10000) 7431) 42 = true
  r6 : check 3 (box (-9340) (-9240)) (box 2500 5900) (box (-10000) 7431) 42 = true

structure Profile (n : ℕ) (r : ℤ) (S : Finset ι) (f : ι → ℝ) : Prop where
  total : Integrates S f n
  unit : ∀ i ∈ S, |f i| ≤ 1
  value : ∀ i ∈ S, g (f i) ≤ (r:ℝ)^2
  pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ c, Triangle r (f i) (f j) c

lemma mem_tag {A : Seg} {i : ι} : i ∈ tag S f A ↔ i ∈ S ∧ Holds A (f i) := mem_filter

lemma bound22 (v : |x| ≤ 1) (h : g x ≤ ((2:ℤ):ℝ)^2) : Holds (box (-10000) 7180) x := by
  have q := basic22 v (by simpa using h)
  norm_num [box_iff,Inside,base22] at q ⊢
  grind

lemma projectFirst (sat : Regions) (t : Triangle (2:ℤ) a b c)
    (u : Holds near22.a a) (out : ¬ Holds base22.a b) : Inside near22 b := by
  have w := bound22 t.last t.three
  have j := basic22 t.mid (by simpa using t.two)
  have h : ¬ Holds (box (-5000) (-4180)) b :=
    fun e => check_ok t (by decide) u e w sat.r0
  have m : ¬ Holds (box 7136 7180) b :=
    fun e => check_ok t (by decide) u e w sat.r1
  norm_num [Inside,base22,near22,box_iff] at out h m j ⊢
  grind

lemma projectLast (sat : Regions) (t : Triangle (2:ℤ) a b c)
    (u : Holds (box (-9920) (-9740)) a) : Inside far22 b := by
  have w := bound22 t.last t.three
  have j := basic22 t.mid (by simpa using t.two)
  have h : ¬ Holds (box 5590 5750) b := fun e => check_ok t (by decide) u e w sat.r2
  norm_num [Inside,base22,far22,box_iff] at h j ⊢
  grind

lemma impossible22 (sat : Regions) (h : Profile 22 2 S f) : False := by
  have init : ∀ i ∈ S, Inside base22 (f i) :=
    fun i hi => basic22 (h.unit i hi) (by simpa using h.value i hi)
  have cnt := base22_count (bounds h.total init (by decide))
  have one : (tag S f base22.a).card = 1 := by unfold count at cnt;omega
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  have mem : i ∈ tag S f base22.a := hi.symm ▸ mem_singleton_self i
  obtain ⟨im,hit⟩ := mem_tag.mp mem
  have side : Holds near22.a (f i) ∨ Holds (box (-9920) (-9740)) (f i) := by
    norm_num [near22,base22,box_iff] at hit ⊢
    grind
  rcases side with side|side
  · have inc : ∀ j ∈ S, Inside near22 (f j) := by
      intro j hj
      by_cases e : i=j
      · subst j;exact Or.inl side
      obtain ⟨c,t⟩ := h.pair i im j hj e
      refine projectFirst sat t side fun k => ?_
      have jm := (mem_tag (A:=base22.a)).mpr ⟨hj,k⟩
      rw [hi,mem_singleton] at jm
      exact e jm.symm
    have ne : tag S f near22.a = tag S f base22.a := by
      ext j
      constructor
      · intro jm
        obtain ⟨hj,q⟩ := mem_tag.mp jm
        refine mem_tag.mpr ⟨hj,?_⟩
        norm_num [base22,near22,box_iff] at q ⊢
        grind
      intro jm
      rw [hi,mem_singleton] at jm
      subst j;exact mem_tag.mpr ⟨im,side⟩
    apply near22_all (bounds h.total inc (by decide))
    unfold count;rw [ne];exact cnt
  have inc : ∀ j ∈ S, Inside far22 (f j) := by
    intro j hj
    by_cases e : i=j
    · subst j;exact Or.inl hit
    obtain ⟨c,t⟩ := h.pair i im j hj e
    exact projectLast sat t side
  exact far22_all (bounds h.total inc (by decide)) cnt


lemma small_entry (h : Profile 23 3 S f) : ∃ i ∈ S, 10000*f i < -8900 := by
  by_contra! q
  have lo : 0 ≤ ∑ i ∈ S, val bare (f i) := by
    apply sum_nonneg
    intro i hi
    have e := basic23 (h.unit i hi) (by simpa using h.value i hi)
    apply certify bare0
    exact box_iff.mpr ⟨by norm_num;exact q i hi,(box_iff.mp e).2⟩
  have bad : (mass 23 bare:ℝ) < 0 := by exact_mod_cast (show mass 23 bare < 0 by exact baresum)
  linarith [h.total bare]

lemma pair_entry (sat : Regions) (h : Profile 23 3 S f) :
    ∃ i ∈ S, 10000*f i < -9240 := by
  classical
  by_contra! q
  obtain ⟨i,hi,lt⟩ := small_entry h
  have a : Holds (box (-9240) (-8900)) (f i) := by
    rw [box_iff];norm_num;exact ⟨q i hi,lt.le⟩
  have lo : 0 ≤ ∑ j ∈ S.erase i, val lone (f j) := by
    apply sum_nonneg
    intro j hj
    obtain ⟨ne,hj'⟩ := mem_erase.mp hj
    obtain ⟨c,t⟩ := h.pair i hi j hj' ne.symm
    have w := basic23 t.last (by simpa using t.three)
    have b : ¬ Holds (box (-9240) (-8200)) (f j) :=
      fun u => check_ok t (by decide) a u w sat.r3
    have e := basic23 t.mid (by simpa using t.two)
    have l := q j hj'
    apply certify lone1
    norm_num [box_iff] at b e ⊢
    grind
  have w := certify lone0 a
  rw [minus_val] at w
  rw [sum_erase_eq_sub hi] at lo
  have bad : (mass 23 lone:ℝ) < 105*(-14351557809) := by exact_mod_cast lonesum
  norm_num at w
  linarith only [h.total lone,w,lo,bad]


lemma pair_sum (t : Triangle (3:ℤ) a b c) : 0 ≤ (10000*a+9336)+(10000*b+9336) := by
  have w := basic23 t.last (by simpa using t.three)
  norm_num [box_iff] at w
  have p := mul_nonneg (show 0 ≤ 1+c by linarith) (sq_nonneg (a-b))
  have h : (a+b)^2 ≤ 2+2*c := by
    have v : 0 ≤ (1-c)*(2+2*c-(a+b)^2) := by linarith only [t.gram,p]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right v (by linarith))
  by_contra! q
  have e := mul_pos (show 0 < -(10000*a+10000*b)-18672 by linarith)
    (show 0 < -(10000*a+10000*b)+18672 by linarith)
  linarith

lemma project23 (sat : Regions) (t : Triangle (3:ℤ) a b c)
    (u : Holds (box (-9340) (-9240)) a) (low : -9340 ≤ 10000*b) : Inside main23 b := by
  have w := basic23 t.last (by simpa using t.three)
  have j := basic23 t.mid (by simpa using t.two)
  have m : ¬ Holds (box (-9050) (-7700)) b := fun e => check_ok t (by decide) u e w sat.r4
  have n : ¬ Holds (box (-3500) (-1600)) b := fun e => check_ok t (by decide) u e w sat.r5
  have k : ¬ Holds (box 2500 5900) b := fun e => check_ok t (by decide) u e w sat.r6
  norm_num [Inside,main23,box_iff] at m n k j ⊢
  grind

lemma partner (sat : Regions) (h : Profile 23 3 S f) :
    ∃ i ∈ S, 10000*f i < -9340 := by
  classical
  by_contra! low
  obtain ⟨i,im,q⟩ := pair_entry sat h
  have a : Holds (box (-9340) (-9240)) (f i) := by
    rw [box_iff];norm_num;exact ⟨low i im,q.le⟩
  have inc : ∀ j ∈ S, Inside main23 (f j) := by
    intro j jm
    by_cases e : i=j
    · subst j
      left;norm_num [main23,box_iff] at a ⊢;grind
    obtain ⟨c,t⟩ := h.pair i im j jm e
    exact project23 sat t a (low j jm)
  have row := bounds h.total inc (by decide)
  have cnt := main23_count row
  apply main23_all row cnt
  have two : (tag S f main23.a).card = 2 := by unfold count at cnt;omega
  obtain ⟨j,k,ne,e⟩ := card_eq_two.mp two
  have jm : j ∈ tag S f main23.a := by rw [e];simp
  have km : k ∈ tag S f main23.a := by rw [e];simp
  obtain ⟨c,t⟩ := h.pair j (mem_tag.mp jm).1 k (mem_tag.mp km).1 ne
  rw [bonus,e,sum_pair ne]
  exact pair_sum t

/- Seven projections of the triple constraints. -/
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 6000 in
lemma region0 : check 2 (box (-10000) (-9920)) (box (-5000) (-4180)) (box (-10000) 7180) 42 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 6000 in
lemma region1 : check 2 (box (-10000) (-9920)) (box 7136 7180) (box (-10000) 7180) 42 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 6000 in
lemma region2 : check 2 (box (-9920) (-9740)) (box 5590 5750) (box (-10000) 7180) 42 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 6000 in
lemma region3 : check 3 (box (-9240) (-8900)) (box (-9240) (-8200)) (box (-10000) 7431) 42 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 6000 in
lemma region4 : check 3 (box (-9340) (-9240)) (box (-9050) (-7700)) (box (-10000) 7431) 42 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 6000 in
lemma region5 : check 3 (box (-9340) (-9240)) (box (-3500) (-1600)) (box (-10000) 7431) 42 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 6000 in
lemma region6 : check 3 (box (-9340) (-9240)) (box 2500 5900) (box (-10000) 7431) 42 = true := by decide +kernel

lemma cover : Regions := ⟨region0,region1,region2,region3,region4,region5,region6⟩

lemma impossible23 (sat : Regions) (d : Fin 23 → Fin 23 → ℝ)
    (sym : ∀ i j, d i j = d j i)
    (h : ∀ i, Profile 23 3 (univ.erase i) (d i)) : False := by
  choose p hp ht using fun i => partner sat (h i)
  have move : ∀ i, p i ≠ i := fun i => (mem_erase.mp (hp i)).1
  have inv : Function.Involutive p := by
    intro i
    by_contra ne
    obtain ⟨c,t⟩ := (h (p i)).pair (p (p i)) (hp _) i
      (mem_erase.mpr ⟨(move i).symm,mem_univ i⟩) ne
    have u := pair_sum t
    rw [sym (p i) i] at u
    linarith only [u,ht i,ht (p i)]
  let w (i : Fin 23) : ℕ := if i < p i then 1 else 0
  have complement : ∀ i, w i + w (p i) = 1 := by
    intro i
    unfold w
    rw [inv i]
    rcases lt_or_gt_of_ne (move i) with lt|gt
    · rw [if_neg lt.not_gt,if_pos lt]
    rw [if_pos gt,if_neg gt.not_gt]
  have sum : (∑ i, (w i + w (p i))) = 23 := by simp [complement]
  have eq : ∑ i, w (p i) = ∑ i, w i := Equiv.sum_comp (show Equiv.Perm (Fin 23) from ⟨p,p,inv,inv⟩) w
  rw [sum_add_distrib,eq] at sum
  omega

lemma profile_of_array (d : Fin n → Fin n → ℝ) (r : ℤ) (large : 3 ≤ n) (h : Law P)
    (diag : ∀ i, d i i = 1)
    (mom : ∀ (i j : ℕ) (x y : Fin n), i+j ≤ 7 →
      (∑ z, P i (d x z) * P j (d y z)) =
        if i=j then (n:ℝ)/(2*(i:ℝ)+1)*P i (d x y) else 0)
    (all : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → Triangle r (d i j) (d i k) (d j k))
    (x : Fin n) : Profile n r (univ.erase x) (d x) := by
  have pair : ∀ y ∈ univ.erase x, ∀ z ∈ univ.erase x, y ≠ z →
      ∃ c, Triangle r (d x y) (d x z) c :=
    fun y hy z hz ne => ⟨_,all x y z (mem_erase.mp hy).1.symm ne (mem_erase.mp hz).1⟩
  have item : ∀ y ∈ univ.erase x, |d x y| ≤ 1 ∧ g (d x y) ≤ (r:ℝ)^2 := by
    intro y hy
    have nn : 0 < ((univ.erase x).erase y).card := by
      rw [card_erase_of_mem hy,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]
      omega
    obtain ⟨z,hz⟩ := card_pos.mp nn
    obtain ⟨ne,m⟩ := mem_erase.mp hz
    obtain ⟨_,t⟩ := pair y hy z m ne.symm
    exact ⟨t.lo,t.one⟩
  refine ⟨exactness h (d x) ?_ x (diag x),fun y m => (item y m).1,fun y m => (item y m).2,pair⟩
  intro i lo hi
  simpa [h.start,show i ≠ 0 by omega] using mom i 0 x x (by omega)

lemma conflict (sat : Regions) (n : ℕ) (d : Fin n → Fin n → ℝ) (P : ℕ → ℝ → ℝ)
    (cases : n=22 ∨ n=23) (sym : ∀ x y, d x y = d y x)
    (diag : ∀ x, d x x = 1) (h : Law P)
    (mom : ∀ (i j : ℕ) (x y : Fin n), i+j ≤ 7 →
      (∑ z, P i (d x z) * P j (d y z)) =
        if i=j then (n:ℝ)/(2*(i:ℝ)+1)*P i (d x y) else 0)
    (all : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → Triangle ((n:ℝ)-20) (d i j) (d j k) (d k i)) :
    False := by
  have tri : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → Triangle ((n:ℝ)-20) (d i j) (d i k) (d j k) := by
    intro i j k ij jk ki
    have t := all i j k ij jk ki
    rw [sym k i] at t
    refine ⟨t.lo,t.last,t.mid,?_,t.one,t.three,t.two,?_⟩
    · linarith only [t.gram]
    linarith only [t.det]
  rcases cases with rfl|rfl
  · apply impossible22 sat (profile_of_array d 2 (by decide) h diag mom ?_ 0)
    norm_num at tri ⊢;exact tri
  apply impossible23 sat d sym (profile_of_array d 3 (by decide) h diag mom ?_)
  norm_num at tri ⊢;exact tri

end DesignBounds


theorem OMA.solution : OMA.R_oeis_a076868_R1_H3_R1.H4 := by
  intro n d P cases sym diag p0 p1 recu mom _
  by_contra bad
  apply DesignBounds.conflict DesignBounds.cover n d P cases sym diag ⟨p0,p1,recu⟩ mom
  intro i j k ij jk ki
  by_contra no
  apply bad
  refine ⟨i,j,k,ij,jk,ki,?_⟩
  rintro ⟨a,b,c,gr,s,t,u,m⟩
  exact no ⟨a,b,c,gr,s,t,u,m⟩


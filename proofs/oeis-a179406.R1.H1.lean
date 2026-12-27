import OMAReductions.R_oeis_a179406_R1

-- Step oeis-a179406.R1.H1: hypothesis H1 of reduction oeis-a179406.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ p ∈ records.drop 8, ∀ x : ℕ, p.1 ≤ x → x < 201723052 → ¬ IsSquare x →     p.2 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2

-- Source: Artur Jasinski, https://oeis.org/A179406 and https://oeis.org/A179407
-- Credit: Sudharsan Rajendiran for the statement, @vmancier for the reduction
-- Source: https://lefttosolve.com/r/110784

/-!
# Lower bounds on the distance from a fifth power to the preceding square

This verifies the 18 inequalities of H1 up to the end of the band
containing the final record. The bound at 201723052 is therefore
tested at its own record as well.

Write a nonsquare input as w² + t, with 1 ≤ t ≤ 2w. Squaring a
degree-five approximation to the real power (w² + t)^(5/2) gives
an exact polynomial remainder. If the gap is smaller than the
claimed record, the approximation must be just above an integer.
Rounding its coefficients upward to 96 fractional bits and adding
the integer t⁴ keeps all coefficients nonnegative. Lemma necessary
shows that the low bits of the resulting integer must then fall in
a short interval.

We test an entire band at once. Six geometric sums encode powers of
t in 192-bit fields. A carry at position 96 in a field signals that
the corresponding residue exceeded the threshold. For the remaining
positions we check the two integer square inequalities directly.
Every set bit must be accounted for, even if the suggested index
is wrong. No precomputed list of exceptions is assumed.
-/

namespace FifthGaps

/-- All estimates are in the natural numbers. The factor Q determines
the number of bits of fractional precision. -/
def Q : ℕ := 2^96

theorem Qpos : 0 < Q := by decide

def denom (w : ℕ) := 256 * w^5

def posPart (w t : ℕ) :=
  256*w^10 + 640*w^8*t + 480*w^6*t^2 + 80*w^4*t^3 + 3*t^5

def approxNum (w t : ℕ) := posPart w t - 10*w^2*t^4

variable {w t y : ℕ}

theorem square_band (hw : 42 ≤ w) (ht : t ≤ 2*w) : t ≤ w^2 :=
  ht.trans (by nlinarith)

theorem add_back (hw : 42 ≤ w) (ht : t ≤ 2*w) :
    approxNum w t + 10*w^2*t^4 = posPart w t := by
  apply Nat.sub_add_cancel
  have h : 10*w^2*t^4 ≤ 10*w^4*t^3 := by
    convert Nat.mul_le_mul_left (10*w^2*t^3) (square_band hw ht) using 1 <;> ring
  unfold posPart
  linarith only [h, Nat.zero_le (w^10), Nat.zero_le (w^8*t),
    Nat.zero_le (w^6*t^2), Nat.zero_le (w^4*t^3), Nat.zero_le (t^5)]

/-- Squaring a degree-five approximation produces a remainder whose
only negative monomial is absorbed by the preceding positive monomial. -/
theorem identity_sq (hw : 42 ≤ w) (ht : t ≤ 2*w) :
    (approxNum w t)^2 + 60*w^2*t^9 =
      (denom w)^2*(w^2+t)^5 + 640*w^8*t^6 + 1280*w^6*t^7 + 580*w^4*t^8 + 9*t^10 := by
  have h :
      (posPart w t)^2 + (10*w^2*t^4)^2 + 60*w^2*t^9 =
        (denom w)^2*(w^2+t)^5 + 640*w^8*t^6 + 1280*w^6*t^7 + 580*w^4*t^8 +
          9*t^10 + 2*posPart w t*(10*w^2*t^4) := by
    unfold posPart denom
    ring
  rw [← add_back hw ht] at h
  linarith only [h]

theorem bounds_sq (hw : 42 ≤ w) (ht : t ≤ 2*w) :
    (denom w)^2 * (w^2+t)^5 ≤ (approxNum w t)^2 ∧
    (approxNum w t)^2 ≤ (denom w)^2 * (w^2+t)^5 + 3*(denom w)^2*w^4 := by
  have id := identity_sq hw ht
  have st := square_band hw ht
  have u : w^6*t^7 ≤ w^8*t^6 := by
    convert Nat.mul_le_mul_left (w^6*t^6) st using 1 <;> ring
  have v : w^4*t^8 ≤ w^6*t^7 := by
    convert Nat.mul_le_mul_left (w^4*t^7) st using 1 <;> ring
  have z : w^2*t^9 ≤ w^4*t^8 := by
    convert Nat.mul_le_mul_left (w^2*t^8) st using 1 <;> ring
  have r : t^10 ≤ w^2*t^9 := by
    convert Nat.mul_le_mul_left (t^9) st using 1 <;> ring
  constructor
  · linarith only [id,z,Nat.zero_le (w^8*t^6),Nat.zero_le (w^6*t^7),
        Nat.zero_le (w^4*t^8),Nat.zero_le (t^10)]
  have h : 2509*w^8*t^6 ≤ 3*(denom w)^2*w^4 := by
    calc
      _ ≤ 2509*w^8*(2*w)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
      _ ≤ _ := by unfold denom; ring_nf; omega
  linarith only [id,u,v,z,r,h,Nat.zero_le (w^2*t^9)]

/-- A gap smaller than w⁴ implies that the scaled approximate value
lies between the scaled floor y and that value plus 2·denom/w. -/
theorem close_square (hw : 42 ≤ w) (ht : t ≤ 2*w)
    (hy : y = Nat.sqrt ((w^2+t)^5)) (bad : (w^2+t)^5 - y^2 < w^4) :
    denom w * y ≤ approxNum w t ∧
    w * approxNum w t ≤ w * (denom w*y) + 2 * denom w := by
  have den : 0 < denom w := by
    have : 0 < w := by omega
    unfold denom
    positivity
  have low : w^5 ≤ y := by
    rw [hy]
    apply Nat.le_sqrt.mpr
    rw [show w^5*w^5 = (w^2)^5 by ring]
    exact Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  have yy : y^2 ≤ (w^2+t)^5 := by
    rw [hy, pow_two]
    exact Nat.sqrt_le _
  obtain ⟨le,ge⟩ := bounds_sq hw ht
  have t1 : denom w*y ≤ approxNum w t := by
    have e : (denom w * y)^2 ≤ (approxNum w t)^2 := by
      rw [mul_pow]
      exact (Nat.mul_le_mul_left _ yy).trans le
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) e
  refine ⟨t1, ?_⟩
  have extra : (approxNum w t)^2 ≤ (denom w*y)^2 + 4*(denom w)^2*w^4 := by
    have u : (w^2+t)^5 ≤ y^2+w^4 := by omega
    have v := Nat.mul_le_mul_left ((denom w)^2) u
    linarith only [ge,v]
  obtain ⟨δ,hδ⟩ := Nat.exists_eq_add_of_le t1
  rw [hδ] at extra ⊢
  have pos : 0 < 2*denom w*w^4 := by
    have : 0 < w := by omega
    positivity
  have z : w * δ ≤ 2*denom w := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have e := Nat.mul_le_mul_left (2*denom w*δ) low
    linarith only [extra,e,Nat.zero_le (δ^2)]
  rw [Nat.mul_add]
  exact Nat.add_le_add_left z _

end FifthGaps

namespace FifthGaps

/-- The fourth coefficient includes an extra unit. This adds the integer
t⁴ to the approximation and makes all the coefficients nonnegative. -/
def polynomial (w t : ℕ) :=
  256*w^10 + 640*w^8*t + 480*w^6*t^2 + 80*w^4*t^3 +
    (denom w - 10*w^2)*t^4 + 3*t^5

def up (b n : ℕ) := Nat.div (Nat.add (Nat.mul Q n) (Nat.sub b 1)) b

def c0 (w : ℕ) := up (denom w) (256*w^10)
def c1 (w : ℕ) := up (denom w) (640*w^8)
def c2 (w : ℕ) := up (denom w) (480*w^6)
def c3 (w : ℕ) := up (denom w) (80*w^4)
def c4 (w : ℕ) := up (denom w) (denom w - 10*w^2)
def c5 (w : ℕ) := up (denom w) 3

def eval (w t : ℕ) :=
  c0 w + c1 w*t + c2 w*t^2 + c3 w*t^3 + c4 w*t^4 + c5 w*t^5

variable {w t b y : ℕ}

theorem up_correct (hb : 0 < b) (n m : ℕ) :
    Q*n*m ≤ b*up b n*m ∧ b*up b n*m ≤ Q*n*m + b*m := by
  have h := Nat.mod_add_div (Q*n+(b-1)) b
  have h' := Nat.mod_lt (Q*n+(b-1)) hb
  have f : up b n = (Q*n+(b-1)) / b := rfl
  rw [f, ← Nat.add_mul]
  exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

theorem corrected (hw : 42 ≤ w) (ht : t ≤ 2*w) :
    polynomial w t = approxNum w t + denom w*t^4 := by
  have lo : 10*w^2 ≤ denom w := by
    have h : w^2 ≤ w^5 := Nat.pow_le_pow_right (by omega) (by decide)
    unfold denom
    omega
  have z := congrArg (fun k => k*t^4) (Nat.sub_add_cancel lo)
  have e := add_back hw ht
  unfold polynomial
  unfold posPart at e
  linarith only [e,z]

theorem rounding (hw : 42 ≤ w) (uw : w ≤ 14202) (ht : t ≤ 2*w) :
    Q*polynomial w t ≤ denom w*eval w t ∧
    w*(denom w*eval w t) ≤ w*(Q*polynomial w t) + denom w*Q := by
  have hd : 0 < denom w := by
    have : 0 < w := by omega
    unfold denom
    positivity
  obtain ⟨l0,u0⟩ := up_correct hd (256*w^10) 1
  obtain ⟨l1,u1⟩ := up_correct hd (640*w^8) t
  obtain ⟨l2,u2⟩ := up_correct hd (480*w^6) (t^2)
  obtain ⟨l3,u3⟩ := up_correct hd (80*w^4) (t^3)
  obtain ⟨l4,u4⟩ := up_correct hd (denom w - 10*w^2) (t^4)
  obtain ⟨l5,u5⟩ := up_correct hd 3 (t^5)
  have err : w*(1+t+t^2+t^3+t^4+t^5) ≤ Q := by
    calc
      _ ≤ 14202*(1+28404+28404^2+28404^3+28404^4+28404^5) := by
        have : t ≤ 28404 := by omega
        gcongr
      _ ≤ Q := by decide +kernel
  unfold polynomial eval c0 c1 c2 c3 c4 c5
  constructor
  · linarith only [l0,l1,l2,l3,l4,l5]
  have h := Nat.mul_le_mul_left w
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      u0 u1) u2) u3) u4) u5)
  linarith only [h, Nat.mul_le_mul_left (denom w) err]

/-- If the gap is too small, the low 96 bits cannot lie above 3Q/w. -/
theorem necessary (hw : 42 ≤ w) (uw : w ≤ 14202) (ht : t ≤ 2*w)
    (bad : (w^2+t)^5 - (Nat.sqrt ((w^2+t)^5))^2 < w^4) :
    eval w t % Q ≤ 3*Q/w := by
  let y := Nat.sqrt ((w^2+t)^5)
  have hd : 0 < denom w := by
    have : 0 < w := by omega
    unfold denom
    positivity
  obtain ⟨l,u⟩ := close_square hw ht (show y = _ from rfl) bad
  obtain ⟨lo,hi⟩ := rounding hw uw ht
  rw [corrected hw ht] at lo hi
  have left : (y+t^4)*Q ≤ eval w t := by
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [lo,Nat.mul_le_mul_left Q l]
  have right : w*eval w t ≤ w*((y+t^4)*Q) + 3*Q := by
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [hi,Nat.mul_le_mul_left Q u]
  have hh := (Nat.le_div_iff_mul_le Qpos).mpr left
  have z := Nat.mod_add_div (eval w t) Q
  apply (Nat.le_div_iff_mul_le (by omega : 0 < w)).mpr
  linarith only [right,Nat.mul_le_mul_left (w*Q) hh,congrArg (fun v => w*v) z]

end FifthGaps

namespace FifthGaps
open Finset

def B : ℕ := 2^192
theorem Bbig : 1 < B := by decide
theorem Bpos : 0 < B := by decide

/-- Pack f(1), ..., f(n) with the first field least significant. -/
def vector (n : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range n, f (i+1) * B^i

def moment (n k : ℕ) := vector n (· ^ k)

theorem moment_succ (n k : ℕ) :
    moment (n+1) k = moment n k + (n+1)^k * B^n := by
  simp only [moment, vector, sum_range_succ]

/-- The six geometric sums are produced by first differences. The
formulas contain no recursion over the length of a band. -/
def top (n : ℕ) := Nat.shiftLeft 1 (Nat.mul 192 n)
def series (n : ℕ) := Nat.div (Nat.sub (top n) 1) (Nat.sub B 1)
def m1 (n : ℕ) := (n*top n - series n)/(B-1)
def m2 (n : ℕ) := (n^2*top n + series n - 2*m1 n)/(B-1)
def m3 (n : ℕ) := (n^3*top n + 3*m1 n - (3*m2 n + series n))/(B-1)
def m4 (n : ℕ) := (n^4*top n + 6*m2 n + series n - (4*m3 n + 4*m1 n))/(B-1)
def m5 (n : ℕ) := (n^5*top n + 10*m3 n + 5*m1 n - (5*m4 n + 10*m2 n + series n))/(B-1)

theorem top_eq (n : ℕ) : top n = B^n := by
  simp [top, Nat.shiftLeft_eq, B, pow_mul]

theorem recover {whole sub result : ℕ} (h : whole = sub + (B-1)*result) :
    (whole-sub)/(B-1) = result := by
  rw [h, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (show 0 < B-1 by decide)]

theorem step_eq (n : ℕ) :
    B^n = 1 + (B-1)*moment n 0 ∧
    n*B^n = moment n 0 + (B-1)*moment n 1 ∧
    n^2*B^n + moment n 0 = 2*moment n 1 + (B-1)*moment n 2 ∧
    n^3*B^n + 3*moment n 1 = 3*moment n 2 + moment n 0 + (B-1)*moment n 3 ∧
    n^4*B^n + 6*moment n 2 + moment n 0 = 4*moment n 3 + 4*moment n 1 + (B-1)*moment n 4 ∧
    n^5*B^n + 10*moment n 3 + 5*moment n 1 =
      5*moment n 4 + 10*moment n 2 + moment n 0 + (B-1)*moment n 5 := by
  induction n with
  | zero => simp [moment, vector]
  | succ n ih =>
    obtain ⟨a,b,c,d,e,f⟩ := ih
    have be : B = 1+(B-1) := by have := Bbig; omega
    simp only [moment_succ, pow_succ B, pow_zero]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · linarith only [a,congrArg (fun v => B^n*v) be]
    · linarith only [b,congrArg (fun v => B^n*(n+1)*v) be]
    · linarith only [c,congrArg (fun v => B^n*(n+1)^2*v) be]
    · linarith only [d,congrArg (fun v => B^n*(n+1)^3*v) be]
    · linarith only [e,congrArg (fun v => B^n*(n+1)^4*v) be]
    · linarith only [f,congrArg (fun v => B^n*(n+1)^5*v) be]

theorem moments (n : ℕ) :
    series n = moment n 0 ∧ m1 n = moment n 1 ∧ m2 n = moment n 2 ∧
    m3 n = moment n 3 ∧ m4 n = moment n 4 ∧ m5 n = moment n 5 := by
  obtain ⟨a,b,c,d,e,f⟩ := step_eq n
  have t0 : series n = moment n 0 := by
    change (top n - 1) / (B - 1) = _
    rw [top_eq]
    exact recover a
  have t1 : m1 n = moment n 1 := by rw [m1,top_eq,t0]; exact recover b
  have t2 : m2 n = moment n 2 := by rw [m2,top_eq,t0,t1]; exact recover c
  have t3 : m3 n = moment n 3 := by rw [m3,top_eq,t0,t1,t2]; exact recover d
  have t4 : m4 n = moment n 4 := by rw [m4,top_eq,t0,t1,t2,t3]; exact recover e
  have t5 : m5 n = moment n 5 := by rw [m5,top_eq,t0,t1,t2,t3,t4]; exact recover f
  exact ⟨t0,t1,t2,t3,t4,t5⟩

end FifthGaps

namespace FifthGaps
open Finset

theorem vector_cons (f : ℕ → ℕ) (n : ℕ) :
    vector (n+1) f = B * vector n (fun i => f (i+1)) + f 1 := by
  unfold vector
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- Every individual bit of a field in a vector of bounded coefficients. -/
theorem field {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f (i+1) < B)
    (i j : ℕ) (hj : j < 192) :
    (vector n f).testBit (192*i+j) =
      if i < n then (f (i+1)).testBit j else false := by
  induction n generalizing i f with
  | zero => simp [vector]
  | succ n ih =>
    rw [vector_cons]
    have small : f 1 < 2^192 := hf 0 (Nat.succ_pos _)
    unfold B
    rw [Nat.testBit_two_pow_mul_add _ small]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [if_neg (by omega), show 192*(i+1)+j-192 = 192*i+j by omega]
      have h : ∀ u < n, f (u+1+1) < B := fun u hu => hf (u+1) (by omega)
      simpa only [Nat.succ_lt_succ_iff] using ih (f := fun x => f (x+1)) h i

theorem vector_const (n a : ℕ) : a*series n = vector n (fun _ => a) := by
  rw [(moments n).1]
  simp only [moment, vector, mul_sum, pow_zero, one_mul]

theorem vector_plus (n : ℕ) (f g : ℕ → ℕ) :
    vector n f + vector n g = vector n (fun i => f i + g i) := by
  simp only [vector, add_mul, sum_add_distrib]

theorem vector_low (n : ℕ) {f : ℕ → ℕ} (hf : ∀ i < n, f (i+1) < B) :
    (vector n f &&& ((Q-1)*series n)) = vector n (fun i => f i % Q) := by
  have hq : Q < B := by decide
  have hu : ∀ _i < n, Q-1 < B := fun _ _ => by omega
  have hv : ∀ i < n, f (i+1) % Q < B :=
    fun i hi => (Nat.mod_le _ _).trans_lt (hf i hi)
  rw [vector_const]
  apply Nat.eq_of_testBit_eq
  intro k
  have j := Nat.mod_lt k (by decide : 0 < 192)
  rw [show k = 192*(k/192)+k%192 by have := Nat.mod_add_div k 192; omega,
    Nat.testBit_and, field hf _ _ j, field (f := fun _ => Q-1) hu _ _ j,
    field (f := fun i => f i % Q) hv _ _ j]
  split
  · rw [← Nat.testBit_and, show Q = 2^96 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  · rfl

end FifthGaps

namespace FifthGaps
open Finset

variable {w t : ℕ}

/-- The integer part, the artificial t⁴ term and the 96 fractional bits
all fit together in one 192-bit field. -/
theorem fits (hw : 42 ≤ w) (uw : w ≤ 14202) (ht : t ≤ 2*w) :
    eval w t < B := by
  have wp : 0 < w := by omega
  have hd : 0 < denom w := by unfold denom; positivity
  have a : approxNum w t ≤ 6*w^5*denom w := by
    apply (Nat.sub_le _ _).trans
    have le := square_band hw ht
    calc
      posPart w t ≤ posPart w (w^2) := by unfold posPart; gcongr
      _ ≤ _ := by unfold posPart denom; ring_nf; omega
  have f : polynomial w t ≤ (6*w^5+t^4)*denom w := by
    rw [corrected hw ht, add_mul, mul_comm (t^4)]
    exact Nat.add_le_add_right a _
  have bound : eval w t ≤ (6*w^5+t^4+1)*Q := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos wp hd)
    have e := (rounding hw uw ht).2
    have k := Nat.mul_le_mul_left (w*Q) f
    have h := Nat.mul_le_mul_right (denom w*Q) (show 1 ≤ w by omega)
    linarith only [e,k,h]
  refine bound.trans_lt ?_
  have tl : t ≤ 28404 := by omega
  calc
    _ ≤ (6*14202^5+28404^4+1)*Q := by gcongr
    _ < B := by decide +kernel

/-- A constant vector can be truncated by a single bit mask. -/
def clip (n x : ℕ) := Nat.land x (Nat.sub (top n) 1)

theorem clip_vector {n m : ℕ} (hn : n ≤ m) {f : ℕ → ℕ} (hf : ∀ i < m, f (i+1) < B) :
    clip n (vector m f) = vector n f := by
  have hn' : ∀ i < n, f (i+1) < B := fun i h => hf i (h.trans_le hn)
  change vector m f &&& (top n - 1) = _
  rw [top_eq, B, ← pow_mul, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro k
  have j := Nat.mod_lt k (by decide : 0 < 192)
  rw [show k = 192*(k/192)+k%192 by have := Nat.mod_add_div k 192; omega,
    Nat.testBit_mod_two_pow, field hf _ _ j, field hn' _ _ j]
  by_cases e : k / 192 < n
  · have u : 192*(k/192)+k%192 < 192*n := by omega
    simp only [e, e.trans_le hn, u, if_true, decide_true, Bool.true_and]
  · have u : ¬ 192*(k/192)+k%192 < 192*n := by omega
    simp only [e, u, if_false, decide_false, Bool.false_and]

theorem trim {n k : ℕ} (hn : n ≤ 32768) (hk : k ≤ 5) :
    clip n (moment 32768 k) = moment n k := by
  apply clip_vector hn
  intro i hi
  calc
    (i+1)^k ≤ 32768^k := Nat.pow_le_pow_left hi _
    _ ≤ 32768^5 := Nat.pow_le_pow_right (by decide) hk
    _ < B := by decide

def table (n : ℕ) (a b c d e f : ℕ) :=
  Nat.add (Nat.add (Nat.add
    (Nat.mul a (clip n (series 32768))) (Nat.mul b (clip n (m1 32768))))
    (Nat.add (Nat.mul c (clip n (m2 32768))) (Nat.mul d (clip n (m3 32768)))))
    (Nat.add (Nat.mul e (clip n (m4 32768))) (Nat.mul f (clip n (m5 32768))))

theorem table_eq (w n : ℕ) (hn : n ≤ 32768) :
    table n (c0 w) (c1 w) (c2 w) (c3 w) (c4 w) (c5 w) = vector n (eval w) := by
  obtain ⟨u0,u1,u2,u3,u4,u5⟩ := moments 32768
  unfold table
  rw [u0,u1,u2,u3,u4,u5,trim hn (by decide : 0 ≤ 5),trim hn (by decide : 1 ≤ 5),
    trim hn (by decide : 2 ≤ 5),trim hn (by decide : 3 ≤ 5),
    trim hn (by decide : 4 ≤ 5),trim hn (by decide : 5 ≤ 5)]
  change c0 w * moment n 0 + c1 w * moment n 1 + (c2 w * moment n 2 + c3 w * moment n 3) +
    (c4 w * moment n 4 + c5 w * moment n 5) = _
  simp only [moment,vector,mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold eval
  ring

end FifthGaps

namespace FifthGaps

def cutoff (w : ℕ) := Nat.add (Nat.div (Nat.mul 3 Q) w) 1

def entry (i : ℕ) := Nat.add (Nat.mul 192 i) 96

/-- The carry into bit 96 records a residue at least as large as
cutoff. Retain precisely those positions which did not carry. -/
def flags (w : ℕ) :=
  let n := Nat.mul 2 w
  let u := clip n (series 32768)
  let mark := Nat.mul Q u
  let v := table n (c0 w) (c1 w) (c2 w) (c3 w) (c4 w) (c5 w)
  let low := Nat.land v (Nat.mul (Nat.sub Q 1) u)
  let sum := Nat.add low (Nat.mul (Nat.sub Q (cutoff w)) u)
  Nat.xor mark (Nat.land mark sum)

variable {w i : ℕ}

theorem flag_formula (hw : 42 ≤ w) (uw : w ≤ 14202) :
    flags w =
      let mark := vector (2*w) (fun _ => Q)
      let data := vector (2*w) (fun t => eval w t % Q + (Q-cutoff w))
      mark ^^^ (mark &&& data) := by
  have hn : 2*w ≤ 32768 := by omega
  have bit : ∀ i < 2*w, eval w (i+1) < B := fun _ hi => fits hw uw hi
  have ones : clip (2*w) (series 32768) = series (2*w) := by
    rw [(moments 32768).1, (moments (2*w)).1, trim hn (by decide : 0 ≤ 5)]
  change
    let u := clip (2*w) (series 32768)
    let mark := Q*u
    let v := table (2*w) (c0 w) (c1 w) (c2 w) (c3 w) (c4 w) (c5 w)
    mark ^^^ (mark &&& ((v &&& ((Q-1)*u)) + (Q-cutoff w)*u)) = _
  dsimp only
  rw [ones, table_eq _ _ hn, vector_low _ bit, vector_const, vector_const, vector_plus]

theorem flagged (hw : 42 ≤ w) (uw : w ≤ 14202) (hi : i < 2*w)
    (low : eval w (i+1) % Q ≤ 3*Q/w) : (flags w).testBit (entry i) = true := by
  have hq : Q < B := by decide
  have h2 : 2*Q < B := by decide
  have mask : ∀ _i < 2*w, Q < B := fun _ _ => hq
  have lim : cutoff w ≤ Q := by
    change 3*Q/w+1 ≤ Q
    have h : 3*Q/w < Q := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < w)).mpr
      have hh := Nat.mul_le_mul_left Q hw
      have := Qpos
      omega
    omega
  have vr : ∀ k < 2*w, eval w (k+1) % Q + (Q-cutoff w) < B := by
    intro k _
    have := Nat.mod_lt (eval w (k+1)) Qpos
    omega
  have near : eval w (i+1) % Q + (Q-cutoff w) < 2^96 := by
    change eval w (i+1) % Q + (Q-cutoff w) < Q
    have : cutoff w = 3*Q/w+1 := rfl
    omega
  have high : Q.testBit 96 = true := by decide
  change (flags w).testBit (192*i+96) = true
  rw [flag_formula hw uw]
  dsimp only
  rw [Nat.testBit_xor, Nat.testBit_and,
    field (f := fun _ => Q) mask _ _ (by decide : 96 < 192),
    field (f := fun t => eval w t % Q + (Q-cutoff w)) vr _ _ (by decide : 96 < 192),
    if_pos hi, if_pos hi, high, Nat.testBit_lt_two_pow near]
  rfl

end FifthGaps

namespace FifthGaps
open OMA.S_oeis_a179406

def required (x : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (b,d) :: r => bif Nat.ble b x then d else required x r

theorem required_lower {l : List (ℕ × ℕ)} {p : ℕ × ℕ} {x : ℕ}
    (hs : l.Pairwise (fun a b => b.2 ≤ a.2)) (hp : p ∈ l) (hx : p.1 ≤ x) :
    p.2 ≤ required x l := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    rcases a with ⟨b,d⟩
    rw [List.pairwise_cons] at hs
    rw [required]
    cases h : Nat.ble b x
    · have hb : ¬ b ≤ x := fun e => Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr e))
      rcases List.mem_cons.mp hp with h' | h'
      · subst p
        exact False.elim (hb hx)
      exact ih hs.2 h'
    · rcases List.mem_cons.mp hp with h' | h'
      · subst p
        exact le_rfl
      exact hs.1 p h'

def db := (records.drop 8).reverse

theorem sorted : db.Pairwise (fun a b => b.2 ≤ a.2) := by decide +kernel
theorem sizes : ∀ p ∈ records.drop 8, 4*p.2 ≤ p.1^2 ∧ 1827 ≤ p.1 := by decide +kernel

/-- Only the flagged positions use this check. The approximation
suggests a square root. Both necessary integer inequalities are tested. -/
def point (w t : ℕ) : Bool :=
  let x := Nat.add (Nat.mul w w) t
  let n := Nat.pow x 5
  let q := Nat.sub (Nat.shiftRight (eval w t) 96) (Nat.pow t 4)
  let r := bif Nat.ble (Nat.mul q q) n then q else Nat.sub q 1
  Nat.ble (Nat.add n 1) (Nat.mul (Nat.add r 1) (Nat.add r 1)) &&
    Nat.ble (required x db) (Nat.sub n (Nat.mul r r))

theorem point_ok {p : ℕ × ℕ} {w t : ℕ} (hp : p ∈ records.drop 8)
    (hx : p.1 ≤ w^2+t) (h : point w t = true) :
    p.2 ≤ (w^2+t)^5 - (Nat.sqrt ((w^2+t)^5))^2 := by
  let x := w*w+t
  let n := x^5
  let q := Nat.shiftRight (eval w t) 96 - t^4
  let r := bif Nat.ble (q*q) n then q else q-1
  unfold point at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rw [pow_two] at hx ⊢
  change n+1 ≤ (r+1)*(r+1) ∧ required x db ≤ n-r*r at h
  have hi : n+1 ≤ (r+1)^2 := by rw [sq]; exact h.1
  have hr : required x db ≤ n-r^2 := by rw [sq]; exact h.2
  have le : Nat.sqrt n ≤ r := by
    by_contra! e
    have h' := Nat.pow_le_pow_left (show r+1 ≤ Nat.sqrt n from e) 2
    have h'' : (Nat.sqrt n)^2 ≤ n := by simpa only [sq] using Nat.sqrt_le n
    omega
  have lr := required_lower sorted (p:=p) (by simpa only [db,List.mem_reverse] using hp) hx
  exact lr.trans (hr.trans (Nat.sub_le_sub_left (Nat.pow_le_pow_left le 2) _))

/-- A nonzero mask suggests a field to check. For a singleton bit
at 192i+96, reducing modulo (2^24-1)² recovers its index by the
binomial formula. Soundness is independent of the suggestion. -/
def guess (z : ℕ) :=
  let v := Nat.sub z (Nat.land z (Nat.sub z 1))
  Nat.div (Nat.mod v 281474943156225) 134217720

def clear (z j : ℕ) := Nat.xor z (Nat.shiftLeft 1 (entry j))

def scan (w : ℕ) : ℕ → ℕ → Bool
  | 0, z => Nat.beq z 0
  | k+1, z =>
    Nat.beq z 0 ||
    (point w (Nat.add (guess z) 1) && scan w k (clear z (guess z)))

theorem other {z j i : ℕ} (ne : j ≠ i) (h : z.testBit (entry i) = true) :
    (clear z j).testBit (entry i) = true := by
  have neq : entry j ≠ entry i := by
    change 192*j+96 ≠ 192*i+96
    omega
  change (z ^^^ (1 <<< entry j)).testBit (entry i) = true
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_xor, h, Nat.testBit_two_pow_of_ne neq]
  rfl

theorem scan_ok {w i z k : ℕ} (h : scan w k z = true) (hz : z.testBit (entry i) = true) :
    point w (i+1) = true := by
  induction k generalizing z with
  | zero =>
    have he : z = 0 := Nat.eq_of_beq_eq_true h
    simp [he] at hz
  | succ k ih =>
    rw [scan, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h|⟨test,rest⟩
    · have he := Nat.eq_of_beq_eq_true h
      simp [he] at hz
    by_cases e : guess z = i
    · rw [← e]; exact test
    exact ih rest (other e hz)

def check (w : ℕ) := scan w 24 (flags w)

end FifthGaps

namespace FifthGaps
open OMA.S_oeis_a179406

theorem band {w x : ℕ} {p : ℕ × ℕ}
    (fine : check w = true) (hp : p ∈ records.drop 8) (hx : p.1 ≤ x)
    (hw : 42 ≤ w) (uw : w ≤ 14202) (low : w^2 < x) (high : x < (w+1)^2) :
    p.2 ≤ x^5 - (Nat.sqrt (x^5))^2 := by
  have ht : x ≤ w^2 + 2*w := by nlinarith
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le low.le
  subst x
  have le : t ≤ 2*w := by omega
  have e : p.1 ≤ 2*w^2 := by
    have h := square_band hw le
    omega
  have bound : p.2 ≤ w^4 := by
    have hh := Nat.pow_le_pow_left e 2
    have m := (sizes p hp).1
    linarith only [hh,m]
  by_contra! small
  have near := necessary hw uw le (small.trans_le bound)
  cases t with
  | zero => omega
  | succ i =>
    have hit := flagged hw uw (show i < 2*w by omega) near
    exact small.not_ge (point_ok hp hx (scan_ok fine hit))

def batch : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, w => check w && batch k (Nat.add w 1)

theorem batch_ok {k w r : ℕ} (h : batch k w = true) (hr : w ≤ r) (hu : r < w+k) :
    check r = true := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    rw [batch, Bool.and_eq_true] at h
    by_cases t : w = r
    · rw [← t]; exact h.1
    exact ih h.2 (by change w+1 ≤ r; omega) (by change r < w+1+k; omega)

def Checked (u v : ℕ) := ∀ w : ℕ, u ≤ w → w < v → check w = true

theorem concat {u v t : ℕ} (h : Checked u v) (k : Checked v t) : Checked u t := by
  intro w h1 h2
  exact if hv : w < v then h w h1 hv else k w (by omega) h2

theorem packaged {u k : ℕ} (h : batch k u = true) : Checked u (u+k) :=
  fun _ h1 h2 => batch_ok h h1 h2

/-- All 18 bounds, through the end of the last band. The last record
itself and a further 2156 values past it are included. -/
theorem result (verified : Checked 42 14203) :
    ∀ p ∈ records.drop 8, ∀ x : ℕ, p.1 ≤ x → x < 201725209 → ¬ IsSquare x →
      p.2 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 := by
  intro p hp x hx hu hns
  let w := Nat.sqrt x
  have hw : 42 ≤ w := by
    apply Nat.le_sqrt.mpr
    have := (sizes p hp).2
    omega
  have uw : w < 14203 := by
    by_contra! h
    have := Nat.le_sqrt.mp h
    omega
  have low : w^2 < x := by
    have he : w^2 ≤ x := by simpa only [sq] using Nat.sqrt_le x
    exact lt_of_le_of_ne he (fun h => hns ⟨w, by rw [← h, sq]⟩)
  have high : x < (w+1)^2 := by simpa only [sq] using Nat.lt_succ_sqrt x
  exact band (verified _ hw uw) hp hx hw (by omega) low high

end FifthGaps

namespace FifthGaps

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run42_927 : Checked 42 927 :=
  packaged (u := 42) (k := 885) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run927_1148 : Checked 927 1148 :=
  packaged (u := 927) (k := 221) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run1148_1369 : Checked 1148 1369 :=
  packaged (u := 1148) (k := 221) (by decide +kernel)

theorem run927_1369 : Checked 927 1369 := concat run927_1148 run1148_1369

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run1369_1590 : Checked 1369 1590 :=
  packaged (u := 1369) (k := 221) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run1590_1812 : Checked 1590 1812 :=
  packaged (u := 1590) (k := 222) (by decide +kernel)

theorem run1369_1812 : Checked 1369 1812 := concat run1369_1590 run1590_1812

theorem run927_1812 : Checked 927 1812 := concat run927_1369 run1369_1812

theorem run42_1812 : Checked 42 1812 := concat run42_927 run927_1812

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run1812_2033 : Checked 1812 2033 :=
  packaged (u := 1812) (k := 221) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run2033_2143 : Checked 2033 2143 :=
  packaged (u := 2033) (k := 110) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run2143_2254 : Checked 2143 2254 :=
  packaged (u := 2143) (k := 111) (by decide +kernel)

theorem run2033_2254 : Checked 2033 2254 := concat run2033_2143 run2143_2254

theorem run1812_2254 : Checked 1812 2254 := concat run1812_2033 run2033_2254

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run2254_2364 : Checked 2254 2364 :=
  packaged (u := 2254) (k := 110) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run2364_2475 : Checked 2364 2475 :=
  packaged (u := 2364) (k := 111) (by decide +kernel)

theorem run2254_2475 : Checked 2254 2475 := concat run2254_2364 run2364_2475

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run2475_2586 : Checked 2475 2586 :=
  packaged (u := 2475) (k := 111) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run2586_2697 : Checked 2586 2697 :=
  packaged (u := 2586) (k := 111) (by decide +kernel)

theorem run2475_2697 : Checked 2475 2697 := concat run2475_2586 run2586_2697

theorem run2254_2697 : Checked 2254 2697 := concat run2254_2475 run2475_2697

theorem run1812_2697 : Checked 1812 2697 := concat run1812_2254 run2254_2697

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run2697_2807 : Checked 2697 2807 :=
  packaged (u := 2697) (k := 110) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run2807_2918 : Checked 2807 2918 :=
  packaged (u := 2807) (k := 111) (by decide +kernel)

theorem run2697_2918 : Checked 2697 2918 := concat run2697_2807 run2807_2918

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run2918_3028 : Checked 2918 3028 :=
  packaged (u := 2918) (k := 110) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run3028_3139 : Checked 3028 3139 :=
  packaged (u := 3028) (k := 111) (by decide +kernel)

theorem run2918_3139 : Checked 2918 3139 := concat run2918_3028 run3028_3139

theorem run2697_3139 : Checked 2697 3139 := concat run2697_2918 run2918_3139

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run3139_3249 : Checked 3139 3249 :=
  packaged (u := 3139) (k := 110) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run3249_3360 : Checked 3249 3360 :=
  packaged (u := 3249) (k := 111) (by decide +kernel)

theorem run3139_3360 : Checked 3139 3360 := concat run3139_3249 run3249_3360

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run3360_3471 : Checked 3360 3471 :=
  packaged (u := 3360) (k := 111) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run3471_3582 : Checked 3471 3582 :=
  packaged (u := 3471) (k := 111) (by decide +kernel)

theorem run3360_3582 : Checked 3360 3582 := concat run3360_3471 run3471_3582

theorem run3139_3582 : Checked 3139 3582 := concat run3139_3360 run3360_3582

theorem run2697_3582 : Checked 2697 3582 := concat run2697_3139 run3139_3582

theorem run1812_3582 : Checked 1812 3582 := concat run1812_2697 run2697_3582

theorem run42_3582 : Checked 42 3582 := concat run42_1812 run1812_3582

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run3582_3692 : Checked 3582 3692 :=
  packaged (u := 3582) (k := 110) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run3692_3803 : Checked 3692 3803 :=
  packaged (u := 3692) (k := 111) (by decide +kernel)

theorem run3582_3803 : Checked 3582 3803 := concat run3582_3692 run3692_3803

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run3803_3913 : Checked 3803 3913 :=
  packaged (u := 3803) (k := 110) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run3913_4024 : Checked 3913 4024 :=
  packaged (u := 3913) (k := 111) (by decide +kernel)

theorem run3803_4024 : Checked 3803 4024 := concat run3803_3913 run3913_4024

theorem run3582_4024 : Checked 3582 4024 := concat run3582_3803 run3803_4024

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4024_4134 : Checked 4024 4134 :=
  packaged (u := 4024) (k := 110) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4134_4245 : Checked 4134 4245 :=
  packaged (u := 4134) (k := 111) (by decide +kernel)

theorem run4024_4245 : Checked 4024 4245 := concat run4024_4134 run4134_4245

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4245_4300 : Checked 4245 4300 :=
  packaged (u := 4245) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4300_4356 : Checked 4300 4356 :=
  packaged (u := 4300) (k := 56) (by decide +kernel)

theorem run4245_4356 : Checked 4245 4356 := concat run4245_4300 run4300_4356

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4356_4411 : Checked 4356 4411 :=
  packaged (u := 4356) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4411_4467 : Checked 4411 4467 :=
  packaged (u := 4411) (k := 56) (by decide +kernel)

theorem run4356_4467 : Checked 4356 4467 := concat run4356_4411 run4411_4467

theorem run4245_4467 : Checked 4245 4467 := concat run4245_4356 run4356_4467

theorem run4024_4467 : Checked 4024 4467 := concat run4024_4245 run4245_4467

theorem run3582_4467 : Checked 3582 4467 := concat run3582_4024 run4024_4467

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4467_4522 : Checked 4467 4522 :=
  packaged (u := 4467) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4522_4577 : Checked 4522 4577 :=
  packaged (u := 4522) (k := 55) (by decide +kernel)

theorem run4467_4577 : Checked 4467 4577 := concat run4467_4522 run4522_4577

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4577_4632 : Checked 4577 4632 :=
  packaged (u := 4577) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4632_4688 : Checked 4632 4688 :=
  packaged (u := 4632) (k := 56) (by decide +kernel)

theorem run4577_4688 : Checked 4577 4688 := concat run4577_4632 run4632_4688

theorem run4467_4688 : Checked 4467 4688 := concat run4467_4577 run4577_4688

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4688_4743 : Checked 4688 4743 :=
  packaged (u := 4688) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4743_4798 : Checked 4743 4798 :=
  packaged (u := 4743) (k := 55) (by decide +kernel)

theorem run4688_4798 : Checked 4688 4798 := concat run4688_4743 run4743_4798

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4798_4853 : Checked 4798 4853 :=
  packaged (u := 4798) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4853_4909 : Checked 4853 4909 :=
  packaged (u := 4853) (k := 56) (by decide +kernel)

theorem run4798_4909 : Checked 4798 4909 := concat run4798_4853 run4853_4909

theorem run4688_4909 : Checked 4688 4909 := concat run4688_4798 run4798_4909

theorem run4467_4909 : Checked 4467 4909 := concat run4467_4688 run4688_4909

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4909_4964 : Checked 4909 4964 :=
  packaged (u := 4909) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run4964_5019 : Checked 4964 5019 :=
  packaged (u := 4964) (k := 55) (by decide +kernel)

theorem run4909_5019 : Checked 4909 5019 := concat run4909_4964 run4964_5019

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5019_5074 : Checked 5019 5074 :=
  packaged (u := 5019) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5074_5130 : Checked 5074 5130 :=
  packaged (u := 5074) (k := 56) (by decide +kernel)

theorem run5019_5130 : Checked 5019 5130 := concat run5019_5074 run5074_5130

theorem run4909_5130 : Checked 4909 5130 := concat run4909_5019 run5019_5130

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5130_5185 : Checked 5130 5185 :=
  packaged (u := 5130) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5185_5241 : Checked 5185 5241 :=
  packaged (u := 5185) (k := 56) (by decide +kernel)

theorem run5130_5241 : Checked 5130 5241 := concat run5130_5185 run5185_5241

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5241_5296 : Checked 5241 5296 :=
  packaged (u := 5241) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5296_5352 : Checked 5296 5352 :=
  packaged (u := 5296) (k := 56) (by decide +kernel)

theorem run5241_5352 : Checked 5241 5352 := concat run5241_5296 run5296_5352

theorem run5130_5352 : Checked 5130 5352 := concat run5130_5241 run5241_5352

theorem run4909_5352 : Checked 4909 5352 := concat run4909_5130 run5130_5352

theorem run4467_5352 : Checked 4467 5352 := concat run4467_4909 run4909_5352

theorem run3582_5352 : Checked 3582 5352 := concat run3582_4467 run4467_5352

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5352_5407 : Checked 5352 5407 :=
  packaged (u := 5352) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5407_5462 : Checked 5407 5462 :=
  packaged (u := 5407) (k := 55) (by decide +kernel)

theorem run5352_5462 : Checked 5352 5462 := concat run5352_5407 run5407_5462

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5462_5517 : Checked 5462 5517 :=
  packaged (u := 5462) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5517_5573 : Checked 5517 5573 :=
  packaged (u := 5517) (k := 56) (by decide +kernel)

theorem run5462_5573 : Checked 5462 5573 := concat run5462_5517 run5517_5573

theorem run5352_5573 : Checked 5352 5573 := concat run5352_5462 run5462_5573

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5573_5628 : Checked 5573 5628 :=
  packaged (u := 5573) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5628_5683 : Checked 5628 5683 :=
  packaged (u := 5628) (k := 55) (by decide +kernel)

theorem run5573_5683 : Checked 5573 5683 := concat run5573_5628 run5628_5683

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5683_5738 : Checked 5683 5738 :=
  packaged (u := 5683) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5738_5794 : Checked 5738 5794 :=
  packaged (u := 5738) (k := 56) (by decide +kernel)

theorem run5683_5794 : Checked 5683 5794 := concat run5683_5738 run5738_5794

theorem run5573_5794 : Checked 5573 5794 := concat run5573_5683 run5683_5794

theorem run5352_5794 : Checked 5352 5794 := concat run5352_5573 run5573_5794

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5794_5849 : Checked 5794 5849 :=
  packaged (u := 5794) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5849_5904 : Checked 5849 5904 :=
  packaged (u := 5849) (k := 55) (by decide +kernel)

theorem run5794_5904 : Checked 5794 5904 := concat run5794_5849 run5849_5904

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5904_5959 : Checked 5904 5959 :=
  packaged (u := 5904) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run5959_6015 : Checked 5959 6015 :=
  packaged (u := 5959) (k := 56) (by decide +kernel)

theorem run5904_6015 : Checked 5904 6015 := concat run5904_5959 run5959_6015

theorem run5794_6015 : Checked 5794 6015 := concat run5794_5904 run5904_6015

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6015_6070 : Checked 6015 6070 :=
  packaged (u := 6015) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6070_6126 : Checked 6070 6126 :=
  packaged (u := 6070) (k := 56) (by decide +kernel)

theorem run6015_6126 : Checked 6015 6126 := concat run6015_6070 run6070_6126

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6126_6181 : Checked 6126 6181 :=
  packaged (u := 6126) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6181_6237 : Checked 6181 6237 :=
  packaged (u := 6181) (k := 56) (by decide +kernel)

theorem run6126_6237 : Checked 6126 6237 := concat run6126_6181 run6181_6237

theorem run6015_6237 : Checked 6015 6237 := concat run6015_6126 run6126_6237

theorem run5794_6237 : Checked 5794 6237 := concat run5794_6015 run6015_6237

theorem run5352_6237 : Checked 5352 6237 := concat run5352_5794 run5794_6237

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6237_6292 : Checked 6237 6292 :=
  packaged (u := 6237) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6292_6347 : Checked 6292 6347 :=
  packaged (u := 6292) (k := 55) (by decide +kernel)

theorem run6237_6347 : Checked 6237 6347 := concat run6237_6292 run6292_6347

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6347_6402 : Checked 6347 6402 :=
  packaged (u := 6347) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6402_6458 : Checked 6402 6458 :=
  packaged (u := 6402) (k := 56) (by decide +kernel)

theorem run6347_6458 : Checked 6347 6458 := concat run6347_6402 run6402_6458

theorem run6237_6458 : Checked 6237 6458 := concat run6237_6347 run6347_6458

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6458_6513 : Checked 6458 6513 :=
  packaged (u := 6458) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6513_6568 : Checked 6513 6568 :=
  packaged (u := 6513) (k := 55) (by decide +kernel)

theorem run6458_6568 : Checked 6458 6568 := concat run6458_6513 run6513_6568

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6568_6623 : Checked 6568 6623 :=
  packaged (u := 6568) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6623_6679 : Checked 6623 6679 :=
  packaged (u := 6623) (k := 56) (by decide +kernel)

theorem run6568_6679 : Checked 6568 6679 := concat run6568_6623 run6623_6679

theorem run6458_6679 : Checked 6458 6679 := concat run6458_6568 run6568_6679

theorem run6237_6679 : Checked 6237 6679 := concat run6237_6458 run6458_6679

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6679_6734 : Checked 6679 6734 :=
  packaged (u := 6679) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6734_6789 : Checked 6734 6789 :=
  packaged (u := 6734) (k := 55) (by decide +kernel)

theorem run6679_6789 : Checked 6679 6789 := concat run6679_6734 run6734_6789

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6789_6844 : Checked 6789 6844 :=
  packaged (u := 6789) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6844_6900 : Checked 6844 6900 :=
  packaged (u := 6844) (k := 56) (by decide +kernel)

theorem run6789_6900 : Checked 6789 6900 := concat run6789_6844 run6844_6900

theorem run6679_6900 : Checked 6679 6900 := concat run6679_6789 run6789_6900

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6900_6955 : Checked 6900 6955 :=
  packaged (u := 6900) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run6955_7011 : Checked 6955 7011 :=
  packaged (u := 6955) (k := 56) (by decide +kernel)

theorem run6900_7011 : Checked 6900 7011 := concat run6900_6955 run6955_7011

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7011_7066 : Checked 7011 7066 :=
  packaged (u := 7011) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7066_7122 : Checked 7066 7122 :=
  packaged (u := 7066) (k := 56) (by decide +kernel)

theorem run7011_7122 : Checked 7011 7122 := concat run7011_7066 run7066_7122

theorem run6900_7122 : Checked 6900 7122 := concat run6900_7011 run7011_7122

theorem run6679_7122 : Checked 6679 7122 := concat run6679_6900 run6900_7122

theorem run6237_7122 : Checked 6237 7122 := concat run6237_6679 run6679_7122

theorem run5352_7122 : Checked 5352 7122 := concat run5352_6237 run6237_7122

theorem run3582_7122 : Checked 3582 7122 := concat run3582_5352 run5352_7122

theorem run42_7122 : Checked 42 7122 := concat run42_3582 run3582_7122

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7122_7177 : Checked 7122 7177 :=
  packaged (u := 7122) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7177_7232 : Checked 7177 7232 :=
  packaged (u := 7177) (k := 55) (by decide +kernel)

theorem run7122_7232 : Checked 7122 7232 := concat run7122_7177 run7177_7232

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7232_7287 : Checked 7232 7287 :=
  packaged (u := 7232) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7287_7343 : Checked 7287 7343 :=
  packaged (u := 7287) (k := 56) (by decide +kernel)

theorem run7232_7343 : Checked 7232 7343 := concat run7232_7287 run7287_7343

theorem run7122_7343 : Checked 7122 7343 := concat run7122_7232 run7232_7343

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7343_7398 : Checked 7343 7398 :=
  packaged (u := 7343) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7398_7453 : Checked 7398 7453 :=
  packaged (u := 7398) (k := 55) (by decide +kernel)

theorem run7343_7453 : Checked 7343 7453 := concat run7343_7398 run7398_7453

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7453_7508 : Checked 7453 7508 :=
  packaged (u := 7453) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7508_7564 : Checked 7508 7564 :=
  packaged (u := 7508) (k := 56) (by decide +kernel)

theorem run7453_7564 : Checked 7453 7564 := concat run7453_7508 run7508_7564

theorem run7343_7564 : Checked 7343 7564 := concat run7343_7453 run7453_7564

theorem run7122_7564 : Checked 7122 7564 := concat run7122_7343 run7343_7564

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7564_7619 : Checked 7564 7619 :=
  packaged (u := 7564) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7619_7674 : Checked 7619 7674 :=
  packaged (u := 7619) (k := 55) (by decide +kernel)

theorem run7564_7674 : Checked 7564 7674 := concat run7564_7619 run7619_7674

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7674_7729 : Checked 7674 7729 :=
  packaged (u := 7674) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7729_7785 : Checked 7729 7785 :=
  packaged (u := 7729) (k := 56) (by decide +kernel)

theorem run7674_7785 : Checked 7674 7785 := concat run7674_7729 run7729_7785

theorem run7564_7785 : Checked 7564 7785 := concat run7564_7674 run7674_7785

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7785_7840 : Checked 7785 7840 :=
  packaged (u := 7785) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7840_7896 : Checked 7840 7896 :=
  packaged (u := 7840) (k := 56) (by decide +kernel)

theorem run7785_7896 : Checked 7785 7896 := concat run7785_7840 run7840_7896

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7896_7951 : Checked 7896 7951 :=
  packaged (u := 7896) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run7951_8007 : Checked 7951 8007 :=
  packaged (u := 7951) (k := 56) (by decide +kernel)

theorem run7896_8007 : Checked 7896 8007 := concat run7896_7951 run7951_8007

theorem run7785_8007 : Checked 7785 8007 := concat run7785_7896 run7896_8007

theorem run7564_8007 : Checked 7564 8007 := concat run7564_7785 run7785_8007

theorem run7122_8007 : Checked 7122 8007 := concat run7122_7564 run7564_8007

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8007_8062 : Checked 8007 8062 :=
  packaged (u := 8007) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8062_8117 : Checked 8062 8117 :=
  packaged (u := 8062) (k := 55) (by decide +kernel)

theorem run8007_8117 : Checked 8007 8117 := concat run8007_8062 run8062_8117

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8117_8172 : Checked 8117 8172 :=
  packaged (u := 8117) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8172_8228 : Checked 8172 8228 :=
  packaged (u := 8172) (k := 56) (by decide +kernel)

theorem run8117_8228 : Checked 8117 8228 := concat run8117_8172 run8172_8228

theorem run8007_8228 : Checked 8007 8228 := concat run8007_8117 run8117_8228

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8228_8283 : Checked 8228 8283 :=
  packaged (u := 8228) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8283_8338 : Checked 8283 8338 :=
  packaged (u := 8283) (k := 55) (by decide +kernel)

theorem run8228_8338 : Checked 8228 8338 := concat run8228_8283 run8283_8338

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8338_8393 : Checked 8338 8393 :=
  packaged (u := 8338) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8393_8421 : Checked 8393 8421 :=
  packaged (u := 8393) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8421_8449 : Checked 8421 8449 :=
  packaged (u := 8421) (k := 28) (by decide +kernel)

theorem run8393_8449 : Checked 8393 8449 := concat run8393_8421 run8421_8449

theorem run8338_8449 : Checked 8338 8449 := concat run8338_8393 run8393_8449

theorem run8228_8449 : Checked 8228 8449 := concat run8228_8338 run8338_8449

theorem run8007_8449 : Checked 8007 8449 := concat run8007_8228 run8228_8449

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8449_8504 : Checked 8449 8504 :=
  packaged (u := 8449) (k := 55) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8504_8559 : Checked 8504 8559 :=
  packaged (u := 8504) (k := 55) (by decide +kernel)

theorem run8449_8559 : Checked 8449 8559 := concat run8449_8504 run8504_8559

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8559_8586 : Checked 8559 8586 :=
  packaged (u := 8559) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8586_8614 : Checked 8586 8614 :=
  packaged (u := 8586) (k := 28) (by decide +kernel)

theorem run8559_8614 : Checked 8559 8614 := concat run8559_8586 run8586_8614

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8614_8642 : Checked 8614 8642 :=
  packaged (u := 8614) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8642_8670 : Checked 8642 8670 :=
  packaged (u := 8642) (k := 28) (by decide +kernel)

theorem run8614_8670 : Checked 8614 8670 := concat run8614_8642 run8642_8670

theorem run8559_8670 : Checked 8559 8670 := concat run8559_8614 run8614_8670

theorem run8449_8670 : Checked 8449 8670 := concat run8449_8559 run8559_8670

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8670_8697 : Checked 8670 8697 :=
  packaged (u := 8670) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8697_8725 : Checked 8697 8725 :=
  packaged (u := 8697) (k := 28) (by decide +kernel)

theorem run8670_8725 : Checked 8670 8725 := concat run8670_8697 run8697_8725

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8725_8753 : Checked 8725 8753 :=
  packaged (u := 8725) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8753_8781 : Checked 8753 8781 :=
  packaged (u := 8753) (k := 28) (by decide +kernel)

theorem run8725_8781 : Checked 8725 8781 := concat run8725_8753 run8753_8781

theorem run8670_8781 : Checked 8670 8781 := concat run8670_8725 run8725_8781

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8781_8808 : Checked 8781 8808 :=
  packaged (u := 8781) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8808_8836 : Checked 8808 8836 :=
  packaged (u := 8808) (k := 28) (by decide +kernel)

theorem run8781_8836 : Checked 8781 8836 := concat run8781_8808 run8808_8836

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8836_8864 : Checked 8836 8864 :=
  packaged (u := 8836) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8864_8892 : Checked 8864 8892 :=
  packaged (u := 8864) (k := 28) (by decide +kernel)

theorem run8836_8892 : Checked 8836 8892 := concat run8836_8864 run8864_8892

theorem run8781_8892 : Checked 8781 8892 := concat run8781_8836 run8836_8892

theorem run8670_8892 : Checked 8670 8892 := concat run8670_8781 run8781_8892

theorem run8449_8892 : Checked 8449 8892 := concat run8449_8670 run8670_8892

theorem run8007_8892 : Checked 8007 8892 := concat run8007_8449 run8449_8892

theorem run7122_8892 : Checked 7122 8892 := concat run7122_8007 run8007_8892

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8892_8919 : Checked 8892 8919 :=
  packaged (u := 8892) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8919_8947 : Checked 8919 8947 :=
  packaged (u := 8919) (k := 28) (by decide +kernel)

theorem run8892_8947 : Checked 8892 8947 := concat run8892_8919 run8919_8947

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8947_8974 : Checked 8947 8974 :=
  packaged (u := 8947) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run8974_9002 : Checked 8974 9002 :=
  packaged (u := 8974) (k := 28) (by decide +kernel)

theorem run8947_9002 : Checked 8947 9002 := concat run8947_8974 run8974_9002

theorem run8892_9002 : Checked 8892 9002 := concat run8892_8947 run8947_9002

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9002_9029 : Checked 9002 9029 :=
  packaged (u := 9002) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9029_9057 : Checked 9029 9057 :=
  packaged (u := 9029) (k := 28) (by decide +kernel)

theorem run9002_9057 : Checked 9002 9057 := concat run9002_9029 run9029_9057

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9057_9085 : Checked 9057 9085 :=
  packaged (u := 9057) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9085_9113 : Checked 9085 9113 :=
  packaged (u := 9085) (k := 28) (by decide +kernel)

theorem run9057_9113 : Checked 9057 9113 := concat run9057_9085 run9085_9113

theorem run9002_9113 : Checked 9002 9113 := concat run9002_9057 run9057_9113

theorem run8892_9113 : Checked 8892 9113 := concat run8892_9002 run9002_9113

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9113_9140 : Checked 9113 9140 :=
  packaged (u := 9113) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9140_9168 : Checked 9140 9168 :=
  packaged (u := 9140) (k := 28) (by decide +kernel)

theorem run9113_9168 : Checked 9113 9168 := concat run9113_9140 run9140_9168

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9168_9195 : Checked 9168 9195 :=
  packaged (u := 9168) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9195_9223 : Checked 9195 9223 :=
  packaged (u := 9195) (k := 28) (by decide +kernel)

theorem run9168_9223 : Checked 9168 9223 := concat run9168_9195 run9195_9223

theorem run9113_9223 : Checked 9113 9223 := concat run9113_9168 run9168_9223

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9223_9250 : Checked 9223 9250 :=
  packaged (u := 9223) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9250_9278 : Checked 9250 9278 :=
  packaged (u := 9250) (k := 28) (by decide +kernel)

theorem run9223_9278 : Checked 9223 9278 := concat run9223_9250 run9250_9278

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9278_9306 : Checked 9278 9306 :=
  packaged (u := 9278) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9306_9334 : Checked 9306 9334 :=
  packaged (u := 9306) (k := 28) (by decide +kernel)

theorem run9278_9334 : Checked 9278 9334 := concat run9278_9306 run9306_9334

theorem run9223_9334 : Checked 9223 9334 := concat run9223_9278 run9278_9334

theorem run9113_9334 : Checked 9113 9334 := concat run9113_9223 run9223_9334

theorem run8892_9334 : Checked 8892 9334 := concat run8892_9113 run9113_9334

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9334_9361 : Checked 9334 9361 :=
  packaged (u := 9334) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9361_9389 : Checked 9361 9389 :=
  packaged (u := 9361) (k := 28) (by decide +kernel)

theorem run9334_9389 : Checked 9334 9389 := concat run9334_9361 run9361_9389

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9389_9416 : Checked 9389 9416 :=
  packaged (u := 9389) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9416_9444 : Checked 9416 9444 :=
  packaged (u := 9416) (k := 28) (by decide +kernel)

theorem run9389_9444 : Checked 9389 9444 := concat run9389_9416 run9416_9444

theorem run9334_9444 : Checked 9334 9444 := concat run9334_9389 run9389_9444

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9444_9471 : Checked 9444 9471 :=
  packaged (u := 9444) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9471_9499 : Checked 9471 9499 :=
  packaged (u := 9471) (k := 28) (by decide +kernel)

theorem run9444_9499 : Checked 9444 9499 := concat run9444_9471 run9471_9499

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9499_9527 : Checked 9499 9527 :=
  packaged (u := 9499) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9527_9555 : Checked 9527 9555 :=
  packaged (u := 9527) (k := 28) (by decide +kernel)

theorem run9499_9555 : Checked 9499 9555 := concat run9499_9527 run9527_9555

theorem run9444_9555 : Checked 9444 9555 := concat run9444_9499 run9499_9555

theorem run9334_9555 : Checked 9334 9555 := concat run9334_9444 run9444_9555

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9555_9582 : Checked 9555 9582 :=
  packaged (u := 9555) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9582_9610 : Checked 9582 9610 :=
  packaged (u := 9582) (k := 28) (by decide +kernel)

theorem run9555_9610 : Checked 9555 9610 := concat run9555_9582 run9582_9610

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9610_9638 : Checked 9610 9638 :=
  packaged (u := 9610) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9638_9666 : Checked 9638 9666 :=
  packaged (u := 9638) (k := 28) (by decide +kernel)

theorem run9610_9666 : Checked 9610 9666 := concat run9610_9638 run9638_9666

theorem run9555_9666 : Checked 9555 9666 := concat run9555_9610 run9610_9666

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9666_9693 : Checked 9666 9693 :=
  packaged (u := 9666) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9693_9721 : Checked 9693 9721 :=
  packaged (u := 9693) (k := 28) (by decide +kernel)

theorem run9666_9721 : Checked 9666 9721 := concat run9666_9693 run9693_9721

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9721_9749 : Checked 9721 9749 :=
  packaged (u := 9721) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9749_9777 : Checked 9749 9777 :=
  packaged (u := 9749) (k := 28) (by decide +kernel)

theorem run9721_9777 : Checked 9721 9777 := concat run9721_9749 run9749_9777

theorem run9666_9777 : Checked 9666 9777 := concat run9666_9721 run9721_9777

theorem run9555_9777 : Checked 9555 9777 := concat run9555_9666 run9666_9777

theorem run9334_9777 : Checked 9334 9777 := concat run9334_9555 run9555_9777

theorem run8892_9777 : Checked 8892 9777 := concat run8892_9334 run9334_9777

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9777_9804 : Checked 9777 9804 :=
  packaged (u := 9777) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9804_9832 : Checked 9804 9832 :=
  packaged (u := 9804) (k := 28) (by decide +kernel)

theorem run9777_9832 : Checked 9777 9832 := concat run9777_9804 run9804_9832

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9832_9859 : Checked 9832 9859 :=
  packaged (u := 9832) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9859_9887 : Checked 9859 9887 :=
  packaged (u := 9859) (k := 28) (by decide +kernel)

theorem run9832_9887 : Checked 9832 9887 := concat run9832_9859 run9859_9887

theorem run9777_9887 : Checked 9777 9887 := concat run9777_9832 run9832_9887

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9887_9914 : Checked 9887 9914 :=
  packaged (u := 9887) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9914_9942 : Checked 9914 9942 :=
  packaged (u := 9914) (k := 28) (by decide +kernel)

theorem run9887_9942 : Checked 9887 9942 := concat run9887_9914 run9914_9942

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9942_9970 : Checked 9942 9970 :=
  packaged (u := 9942) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9970_9998 : Checked 9970 9998 :=
  packaged (u := 9970) (k := 28) (by decide +kernel)

theorem run9942_9998 : Checked 9942 9998 := concat run9942_9970 run9970_9998

theorem run9887_9998 : Checked 9887 9998 := concat run9887_9942 run9942_9998

theorem run9777_9998 : Checked 9777 9998 := concat run9777_9887 run9887_9998

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run9998_10025 : Checked 9998 10025 :=
  packaged (u := 9998) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10025_10053 : Checked 10025 10053 :=
  packaged (u := 10025) (k := 28) (by decide +kernel)

theorem run9998_10053 : Checked 9998 10053 := concat run9998_10025 run10025_10053

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10053_10080 : Checked 10053 10080 :=
  packaged (u := 10053) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10080_10108 : Checked 10080 10108 :=
  packaged (u := 10080) (k := 28) (by decide +kernel)

theorem run10053_10108 : Checked 10053 10108 := concat run10053_10080 run10080_10108

theorem run9998_10108 : Checked 9998 10108 := concat run9998_10053 run10053_10108

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10108_10135 : Checked 10108 10135 :=
  packaged (u := 10108) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10135_10163 : Checked 10135 10163 :=
  packaged (u := 10135) (k := 28) (by decide +kernel)

theorem run10108_10163 : Checked 10108 10163 := concat run10108_10135 run10135_10163

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10163_10191 : Checked 10163 10191 :=
  packaged (u := 10163) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10191_10219 : Checked 10191 10219 :=
  packaged (u := 10191) (k := 28) (by decide +kernel)

theorem run10163_10219 : Checked 10163 10219 := concat run10163_10191 run10191_10219

theorem run10108_10219 : Checked 10108 10219 := concat run10108_10163 run10163_10219

theorem run9998_10219 : Checked 9998 10219 := concat run9998_10108 run10108_10219

theorem run9777_10219 : Checked 9777 10219 := concat run9777_9998 run9998_10219

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10219_10246 : Checked 10219 10246 :=
  packaged (u := 10219) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10246_10274 : Checked 10246 10274 :=
  packaged (u := 10246) (k := 28) (by decide +kernel)

theorem run10219_10274 : Checked 10219 10274 := concat run10219_10246 run10246_10274

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10274_10301 : Checked 10274 10301 :=
  packaged (u := 10274) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10301_10329 : Checked 10301 10329 :=
  packaged (u := 10301) (k := 28) (by decide +kernel)

theorem run10274_10329 : Checked 10274 10329 := concat run10274_10301 run10301_10329

theorem run10219_10329 : Checked 10219 10329 := concat run10219_10274 run10274_10329

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10329_10356 : Checked 10329 10356 :=
  packaged (u := 10329) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10356_10384 : Checked 10356 10384 :=
  packaged (u := 10356) (k := 28) (by decide +kernel)

theorem run10329_10384 : Checked 10329 10384 := concat run10329_10356 run10356_10384

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10384_10412 : Checked 10384 10412 :=
  packaged (u := 10384) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10412_10440 : Checked 10412 10440 :=
  packaged (u := 10412) (k := 28) (by decide +kernel)

theorem run10384_10440 : Checked 10384 10440 := concat run10384_10412 run10412_10440

theorem run10329_10440 : Checked 10329 10440 := concat run10329_10384 run10384_10440

theorem run10219_10440 : Checked 10219 10440 := concat run10219_10329 run10329_10440

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10440_10467 : Checked 10440 10467 :=
  packaged (u := 10440) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10467_10495 : Checked 10467 10495 :=
  packaged (u := 10467) (k := 28) (by decide +kernel)

theorem run10440_10495 : Checked 10440 10495 := concat run10440_10467 run10467_10495

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10495_10523 : Checked 10495 10523 :=
  packaged (u := 10495) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10523_10551 : Checked 10523 10551 :=
  packaged (u := 10523) (k := 28) (by decide +kernel)

theorem run10495_10551 : Checked 10495 10551 := concat run10495_10523 run10523_10551

theorem run10440_10551 : Checked 10440 10551 := concat run10440_10495 run10495_10551

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10551_10578 : Checked 10551 10578 :=
  packaged (u := 10551) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10578_10606 : Checked 10578 10606 :=
  packaged (u := 10578) (k := 28) (by decide +kernel)

theorem run10551_10606 : Checked 10551 10606 := concat run10551_10578 run10578_10606

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10606_10634 : Checked 10606 10634 :=
  packaged (u := 10606) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10634_10662 : Checked 10634 10662 :=
  packaged (u := 10634) (k := 28) (by decide +kernel)

theorem run10606_10662 : Checked 10606 10662 := concat run10606_10634 run10634_10662

theorem run10551_10662 : Checked 10551 10662 := concat run10551_10606 run10606_10662

theorem run10440_10662 : Checked 10440 10662 := concat run10440_10551 run10551_10662

theorem run10219_10662 : Checked 10219 10662 := concat run10219_10440 run10440_10662

theorem run9777_10662 : Checked 9777 10662 := concat run9777_10219 run10219_10662

theorem run8892_10662 : Checked 8892 10662 := concat run8892_9777 run9777_10662

theorem run7122_10662 : Checked 7122 10662 := concat run7122_8892 run8892_10662

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10662_10689 : Checked 10662 10689 :=
  packaged (u := 10662) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10689_10717 : Checked 10689 10717 :=
  packaged (u := 10689) (k := 28) (by decide +kernel)

theorem run10662_10717 : Checked 10662 10717 := concat run10662_10689 run10689_10717

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10717_10744 : Checked 10717 10744 :=
  packaged (u := 10717) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10744_10772 : Checked 10744 10772 :=
  packaged (u := 10744) (k := 28) (by decide +kernel)

theorem run10717_10772 : Checked 10717 10772 := concat run10717_10744 run10744_10772

theorem run10662_10772 : Checked 10662 10772 := concat run10662_10717 run10717_10772

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10772_10799 : Checked 10772 10799 :=
  packaged (u := 10772) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10799_10827 : Checked 10799 10827 :=
  packaged (u := 10799) (k := 28) (by decide +kernel)

theorem run10772_10827 : Checked 10772 10827 := concat run10772_10799 run10799_10827

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10827_10855 : Checked 10827 10855 :=
  packaged (u := 10827) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10855_10883 : Checked 10855 10883 :=
  packaged (u := 10855) (k := 28) (by decide +kernel)

theorem run10827_10883 : Checked 10827 10883 := concat run10827_10855 run10855_10883

theorem run10772_10883 : Checked 10772 10883 := concat run10772_10827 run10827_10883

theorem run10662_10883 : Checked 10662 10883 := concat run10662_10772 run10772_10883

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10883_10910 : Checked 10883 10910 :=
  packaged (u := 10883) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10910_10938 : Checked 10910 10938 :=
  packaged (u := 10910) (k := 28) (by decide +kernel)

theorem run10883_10938 : Checked 10883 10938 := concat run10883_10910 run10910_10938

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10938_10965 : Checked 10938 10965 :=
  packaged (u := 10938) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10965_10993 : Checked 10965 10993 :=
  packaged (u := 10965) (k := 28) (by decide +kernel)

theorem run10938_10993 : Checked 10938 10993 := concat run10938_10965 run10965_10993

theorem run10883_10993 : Checked 10883 10993 := concat run10883_10938 run10938_10993

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run10993_11020 : Checked 10993 11020 :=
  packaged (u := 10993) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11020_11048 : Checked 11020 11048 :=
  packaged (u := 11020) (k := 28) (by decide +kernel)

theorem run10993_11048 : Checked 10993 11048 := concat run10993_11020 run11020_11048

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11048_11076 : Checked 11048 11076 :=
  packaged (u := 11048) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11076_11104 : Checked 11076 11104 :=
  packaged (u := 11076) (k := 28) (by decide +kernel)

theorem run11048_11104 : Checked 11048 11104 := concat run11048_11076 run11076_11104

theorem run10993_11104 : Checked 10993 11104 := concat run10993_11048 run11048_11104

theorem run10883_11104 : Checked 10883 11104 := concat run10883_10993 run10993_11104

theorem run10662_11104 : Checked 10662 11104 := concat run10662_10883 run10883_11104

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11104_11131 : Checked 11104 11131 :=
  packaged (u := 11104) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11131_11159 : Checked 11131 11159 :=
  packaged (u := 11131) (k := 28) (by decide +kernel)

theorem run11104_11159 : Checked 11104 11159 := concat run11104_11131 run11131_11159

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11159_11186 : Checked 11159 11186 :=
  packaged (u := 11159) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11186_11214 : Checked 11186 11214 :=
  packaged (u := 11186) (k := 28) (by decide +kernel)

theorem run11159_11214 : Checked 11159 11214 := concat run11159_11186 run11186_11214

theorem run11104_11214 : Checked 11104 11214 := concat run11104_11159 run11159_11214

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11214_11241 : Checked 11214 11241 :=
  packaged (u := 11214) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11241_11269 : Checked 11241 11269 :=
  packaged (u := 11241) (k := 28) (by decide +kernel)

theorem run11214_11269 : Checked 11214 11269 := concat run11214_11241 run11241_11269

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11269_11297 : Checked 11269 11297 :=
  packaged (u := 11269) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11297_11325 : Checked 11297 11325 :=
  packaged (u := 11297) (k := 28) (by decide +kernel)

theorem run11269_11325 : Checked 11269 11325 := concat run11269_11297 run11297_11325

theorem run11214_11325 : Checked 11214 11325 := concat run11214_11269 run11269_11325

theorem run11104_11325 : Checked 11104 11325 := concat run11104_11214 run11214_11325

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11325_11352 : Checked 11325 11352 :=
  packaged (u := 11325) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11352_11380 : Checked 11352 11380 :=
  packaged (u := 11352) (k := 28) (by decide +kernel)

theorem run11325_11380 : Checked 11325 11380 := concat run11325_11352 run11352_11380

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11380_11408 : Checked 11380 11408 :=
  packaged (u := 11380) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11408_11436 : Checked 11408 11436 :=
  packaged (u := 11408) (k := 28) (by decide +kernel)

theorem run11380_11436 : Checked 11380 11436 := concat run11380_11408 run11408_11436

theorem run11325_11436 : Checked 11325 11436 := concat run11325_11380 run11380_11436

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11436_11463 : Checked 11436 11463 :=
  packaged (u := 11436) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11463_11491 : Checked 11463 11491 :=
  packaged (u := 11463) (k := 28) (by decide +kernel)

theorem run11436_11491 : Checked 11436 11491 := concat run11436_11463 run11463_11491

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11491_11519 : Checked 11491 11519 :=
  packaged (u := 11491) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11519_11547 : Checked 11519 11547 :=
  packaged (u := 11519) (k := 28) (by decide +kernel)

theorem run11491_11547 : Checked 11491 11547 := concat run11491_11519 run11519_11547

theorem run11436_11547 : Checked 11436 11547 := concat run11436_11491 run11491_11547

theorem run11325_11547 : Checked 11325 11547 := concat run11325_11436 run11436_11547

theorem run11104_11547 : Checked 11104 11547 := concat run11104_11325 run11325_11547

theorem run10662_11547 : Checked 10662 11547 := concat run10662_11104 run11104_11547

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11547_11574 : Checked 11547 11574 :=
  packaged (u := 11547) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11574_11602 : Checked 11574 11602 :=
  packaged (u := 11574) (k := 28) (by decide +kernel)

theorem run11547_11602 : Checked 11547 11602 := concat run11547_11574 run11574_11602

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11602_11629 : Checked 11602 11629 :=
  packaged (u := 11602) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11629_11657 : Checked 11629 11657 :=
  packaged (u := 11629) (k := 28) (by decide +kernel)

theorem run11602_11657 : Checked 11602 11657 := concat run11602_11629 run11629_11657

theorem run11547_11657 : Checked 11547 11657 := concat run11547_11602 run11602_11657

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11657_11684 : Checked 11657 11684 :=
  packaged (u := 11657) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11684_11712 : Checked 11684 11712 :=
  packaged (u := 11684) (k := 28) (by decide +kernel)

theorem run11657_11712 : Checked 11657 11712 := concat run11657_11684 run11684_11712

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11712_11740 : Checked 11712 11740 :=
  packaged (u := 11712) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11740_11768 : Checked 11740 11768 :=
  packaged (u := 11740) (k := 28) (by decide +kernel)

theorem run11712_11768 : Checked 11712 11768 := concat run11712_11740 run11740_11768

theorem run11657_11768 : Checked 11657 11768 := concat run11657_11712 run11712_11768

theorem run11547_11768 : Checked 11547 11768 := concat run11547_11657 run11657_11768

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11768_11795 : Checked 11768 11795 :=
  packaged (u := 11768) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11795_11823 : Checked 11795 11823 :=
  packaged (u := 11795) (k := 28) (by decide +kernel)

theorem run11768_11823 : Checked 11768 11823 := concat run11768_11795 run11795_11823

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11823_11850 : Checked 11823 11850 :=
  packaged (u := 11823) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11850_11878 : Checked 11850 11878 :=
  packaged (u := 11850) (k := 28) (by decide +kernel)

theorem run11823_11878 : Checked 11823 11878 := concat run11823_11850 run11850_11878

theorem run11768_11878 : Checked 11768 11878 := concat run11768_11823 run11823_11878

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11878_11905 : Checked 11878 11905 :=
  packaged (u := 11878) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11905_11933 : Checked 11905 11933 :=
  packaged (u := 11905) (k := 28) (by decide +kernel)

theorem run11878_11933 : Checked 11878 11933 := concat run11878_11905 run11905_11933

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11933_11961 : Checked 11933 11961 :=
  packaged (u := 11933) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11961_11989 : Checked 11961 11989 :=
  packaged (u := 11961) (k := 28) (by decide +kernel)

theorem run11933_11989 : Checked 11933 11989 := concat run11933_11961 run11961_11989

theorem run11878_11989 : Checked 11878 11989 := concat run11878_11933 run11933_11989

theorem run11768_11989 : Checked 11768 11989 := concat run11768_11878 run11878_11989

theorem run11547_11989 : Checked 11547 11989 := concat run11547_11768 run11768_11989

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run11989_12016 : Checked 11989 12016 :=
  packaged (u := 11989) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12016_12044 : Checked 12016 12044 :=
  packaged (u := 12016) (k := 28) (by decide +kernel)

theorem run11989_12044 : Checked 11989 12044 := concat run11989_12016 run12016_12044

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12044_12071 : Checked 12044 12071 :=
  packaged (u := 12044) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12071_12099 : Checked 12071 12099 :=
  packaged (u := 12071) (k := 28) (by decide +kernel)

theorem run12044_12099 : Checked 12044 12099 := concat run12044_12071 run12071_12099

theorem run11989_12099 : Checked 11989 12099 := concat run11989_12044 run12044_12099

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12099_12126 : Checked 12099 12126 :=
  packaged (u := 12099) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12126_12154 : Checked 12126 12154 :=
  packaged (u := 12126) (k := 28) (by decide +kernel)

theorem run12099_12154 : Checked 12099 12154 := concat run12099_12126 run12126_12154

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12154_12182 : Checked 12154 12182 :=
  packaged (u := 12154) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12182_12210 : Checked 12182 12210 :=
  packaged (u := 12182) (k := 28) (by decide +kernel)

theorem run12154_12210 : Checked 12154 12210 := concat run12154_12182 run12182_12210

theorem run12099_12210 : Checked 12099 12210 := concat run12099_12154 run12154_12210

theorem run11989_12210 : Checked 11989 12210 := concat run11989_12099 run12099_12210

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12210_12237 : Checked 12210 12237 :=
  packaged (u := 12210) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12237_12265 : Checked 12237 12265 :=
  packaged (u := 12237) (k := 28) (by decide +kernel)

theorem run12210_12265 : Checked 12210 12265 := concat run12210_12237 run12237_12265

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12265_12293 : Checked 12265 12293 :=
  packaged (u := 12265) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12293_12321 : Checked 12293 12321 :=
  packaged (u := 12293) (k := 28) (by decide +kernel)

theorem run12265_12321 : Checked 12265 12321 := concat run12265_12293 run12293_12321

theorem run12210_12321 : Checked 12210 12321 := concat run12210_12265 run12265_12321

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12321_12348 : Checked 12321 12348 :=
  packaged (u := 12321) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12348_12376 : Checked 12348 12376 :=
  packaged (u := 12348) (k := 28) (by decide +kernel)

theorem run12321_12376 : Checked 12321 12376 := concat run12321_12348 run12348_12376

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12376_12404 : Checked 12376 12404 :=
  packaged (u := 12376) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12404_12432 : Checked 12404 12432 :=
  packaged (u := 12404) (k := 28) (by decide +kernel)

theorem run12376_12432 : Checked 12376 12432 := concat run12376_12404 run12404_12432

theorem run12321_12432 : Checked 12321 12432 := concat run12321_12376 run12376_12432

theorem run12210_12432 : Checked 12210 12432 := concat run12210_12321 run12321_12432

theorem run11989_12432 : Checked 11989 12432 := concat run11989_12210 run12210_12432

theorem run11547_12432 : Checked 11547 12432 := concat run11547_11989 run11989_12432

theorem run10662_12432 : Checked 10662 12432 := concat run10662_11547 run11547_12432

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12432_12459 : Checked 12432 12459 :=
  packaged (u := 12432) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12459_12487 : Checked 12459 12487 :=
  packaged (u := 12459) (k := 28) (by decide +kernel)

theorem run12432_12487 : Checked 12432 12487 := concat run12432_12459 run12459_12487

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12487_12514 : Checked 12487 12514 :=
  packaged (u := 12487) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12514_12542 : Checked 12514 12542 :=
  packaged (u := 12514) (k := 28) (by decide +kernel)

theorem run12487_12542 : Checked 12487 12542 := concat run12487_12514 run12514_12542

theorem run12432_12542 : Checked 12432 12542 := concat run12432_12487 run12487_12542

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12542_12569 : Checked 12542 12569 :=
  packaged (u := 12542) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12569_12597 : Checked 12569 12597 :=
  packaged (u := 12569) (k := 28) (by decide +kernel)

theorem run12542_12597 : Checked 12542 12597 := concat run12542_12569 run12569_12597

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12597_12625 : Checked 12597 12625 :=
  packaged (u := 12597) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12625_12653 : Checked 12625 12653 :=
  packaged (u := 12625) (k := 28) (by decide +kernel)

theorem run12597_12653 : Checked 12597 12653 := concat run12597_12625 run12625_12653

theorem run12542_12653 : Checked 12542 12653 := concat run12542_12597 run12597_12653

theorem run12432_12653 : Checked 12432 12653 := concat run12432_12542 run12542_12653

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12653_12680 : Checked 12653 12680 :=
  packaged (u := 12653) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12680_12708 : Checked 12680 12708 :=
  packaged (u := 12680) (k := 28) (by decide +kernel)

theorem run12653_12708 : Checked 12653 12708 := concat run12653_12680 run12680_12708

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12708_12735 : Checked 12708 12735 :=
  packaged (u := 12708) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12735_12763 : Checked 12735 12763 :=
  packaged (u := 12735) (k := 28) (by decide +kernel)

theorem run12708_12763 : Checked 12708 12763 := concat run12708_12735 run12735_12763

theorem run12653_12763 : Checked 12653 12763 := concat run12653_12708 run12708_12763

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12763_12790 : Checked 12763 12790 :=
  packaged (u := 12763) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12790_12818 : Checked 12790 12818 :=
  packaged (u := 12790) (k := 28) (by decide +kernel)

theorem run12763_12818 : Checked 12763 12818 := concat run12763_12790 run12790_12818

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12818_12846 : Checked 12818 12846 :=
  packaged (u := 12818) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12846_12874 : Checked 12846 12874 :=
  packaged (u := 12846) (k := 28) (by decide +kernel)

theorem run12818_12874 : Checked 12818 12874 := concat run12818_12846 run12846_12874

theorem run12763_12874 : Checked 12763 12874 := concat run12763_12818 run12818_12874

theorem run12653_12874 : Checked 12653 12874 := concat run12653_12763 run12763_12874

theorem run12432_12874 : Checked 12432 12874 := concat run12432_12653 run12653_12874

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12874_12901 : Checked 12874 12901 :=
  packaged (u := 12874) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12901_12929 : Checked 12901 12929 :=
  packaged (u := 12901) (k := 28) (by decide +kernel)

theorem run12874_12929 : Checked 12874 12929 := concat run12874_12901 run12901_12929

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12929_12956 : Checked 12929 12956 :=
  packaged (u := 12929) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12956_12984 : Checked 12956 12984 :=
  packaged (u := 12956) (k := 28) (by decide +kernel)

theorem run12929_12984 : Checked 12929 12984 := concat run12929_12956 run12956_12984

theorem run12874_12984 : Checked 12874 12984 := concat run12874_12929 run12929_12984

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run12984_13011 : Checked 12984 13011 :=
  packaged (u := 12984) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13011_13039 : Checked 13011 13039 :=
  packaged (u := 13011) (k := 28) (by decide +kernel)

theorem run12984_13039 : Checked 12984 13039 := concat run12984_13011 run13011_13039

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13039_13067 : Checked 13039 13067 :=
  packaged (u := 13039) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13067_13095 : Checked 13067 13095 :=
  packaged (u := 13067) (k := 28) (by decide +kernel)

theorem run13039_13095 : Checked 13039 13095 := concat run13039_13067 run13067_13095

theorem run12984_13095 : Checked 12984 13095 := concat run12984_13039 run13039_13095

theorem run12874_13095 : Checked 12874 13095 := concat run12874_12984 run12984_13095

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13095_13122 : Checked 13095 13122 :=
  packaged (u := 13095) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13122_13150 : Checked 13122 13150 :=
  packaged (u := 13122) (k := 28) (by decide +kernel)

theorem run13095_13150 : Checked 13095 13150 := concat run13095_13122 run13122_13150

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13150_13178 : Checked 13150 13178 :=
  packaged (u := 13150) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13178_13206 : Checked 13178 13206 :=
  packaged (u := 13178) (k := 28) (by decide +kernel)

theorem run13150_13206 : Checked 13150 13206 := concat run13150_13178 run13178_13206

theorem run13095_13206 : Checked 13095 13206 := concat run13095_13150 run13150_13206

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13206_13233 : Checked 13206 13233 :=
  packaged (u := 13206) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13233_13261 : Checked 13233 13261 :=
  packaged (u := 13233) (k := 28) (by decide +kernel)

theorem run13206_13261 : Checked 13206 13261 := concat run13206_13233 run13233_13261

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13261_13289 : Checked 13261 13289 :=
  packaged (u := 13261) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13289_13317 : Checked 13289 13317 :=
  packaged (u := 13289) (k := 28) (by decide +kernel)

theorem run13261_13317 : Checked 13261 13317 := concat run13261_13289 run13289_13317

theorem run13206_13317 : Checked 13206 13317 := concat run13206_13261 run13261_13317

theorem run13095_13317 : Checked 13095 13317 := concat run13095_13206 run13206_13317

theorem run12874_13317 : Checked 12874 13317 := concat run12874_13095 run13095_13317

theorem run12432_13317 : Checked 12432 13317 := concat run12432_12874 run12874_13317

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13317_13344 : Checked 13317 13344 :=
  packaged (u := 13317) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13344_13372 : Checked 13344 13372 :=
  packaged (u := 13344) (k := 28) (by decide +kernel)

theorem run13317_13372 : Checked 13317 13372 := concat run13317_13344 run13344_13372

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13372_13399 : Checked 13372 13399 :=
  packaged (u := 13372) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13399_13427 : Checked 13399 13427 :=
  packaged (u := 13399) (k := 28) (by decide +kernel)

theorem run13372_13427 : Checked 13372 13427 := concat run13372_13399 run13399_13427

theorem run13317_13427 : Checked 13317 13427 := concat run13317_13372 run13372_13427

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13427_13454 : Checked 13427 13454 :=
  packaged (u := 13427) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13454_13482 : Checked 13454 13482 :=
  packaged (u := 13454) (k := 28) (by decide +kernel)

theorem run13427_13482 : Checked 13427 13482 := concat run13427_13454 run13454_13482

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13482_13510 : Checked 13482 13510 :=
  packaged (u := 13482) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13510_13538 : Checked 13510 13538 :=
  packaged (u := 13510) (k := 28) (by decide +kernel)

theorem run13482_13538 : Checked 13482 13538 := concat run13482_13510 run13510_13538

theorem run13427_13538 : Checked 13427 13538 := concat run13427_13482 run13482_13538

theorem run13317_13538 : Checked 13317 13538 := concat run13317_13427 run13427_13538

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13538_13565 : Checked 13538 13565 :=
  packaged (u := 13538) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13565_13593 : Checked 13565 13593 :=
  packaged (u := 13565) (k := 28) (by decide +kernel)

theorem run13538_13593 : Checked 13538 13593 := concat run13538_13565 run13565_13593

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13593_13621 : Checked 13593 13621 :=
  packaged (u := 13593) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13621_13649 : Checked 13621 13649 :=
  packaged (u := 13621) (k := 28) (by decide +kernel)

theorem run13593_13649 : Checked 13593 13649 := concat run13593_13621 run13621_13649

theorem run13538_13649 : Checked 13538 13649 := concat run13538_13593 run13593_13649

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13649_13676 : Checked 13649 13676 :=
  packaged (u := 13649) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13676_13704 : Checked 13676 13704 :=
  packaged (u := 13676) (k := 28) (by decide +kernel)

theorem run13649_13704 : Checked 13649 13704 := concat run13649_13676 run13676_13704

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13704_13732 : Checked 13704 13732 :=
  packaged (u := 13704) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13732_13760 : Checked 13732 13760 :=
  packaged (u := 13732) (k := 28) (by decide +kernel)

theorem run13704_13760 : Checked 13704 13760 := concat run13704_13732 run13732_13760

theorem run13649_13760 : Checked 13649 13760 := concat run13649_13704 run13704_13760

theorem run13538_13760 : Checked 13538 13760 := concat run13538_13649 run13649_13760

theorem run13317_13760 : Checked 13317 13760 := concat run13317_13538 run13538_13760

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13760_13787 : Checked 13760 13787 :=
  packaged (u := 13760) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13787_13815 : Checked 13787 13815 :=
  packaged (u := 13787) (k := 28) (by decide +kernel)

theorem run13760_13815 : Checked 13760 13815 := concat run13760_13787 run13787_13815

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13815_13842 : Checked 13815 13842 :=
  packaged (u := 13815) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13842_13870 : Checked 13842 13870 :=
  packaged (u := 13842) (k := 28) (by decide +kernel)

theorem run13815_13870 : Checked 13815 13870 := concat run13815_13842 run13842_13870

theorem run13760_13870 : Checked 13760 13870 := concat run13760_13815 run13815_13870

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13870_13897 : Checked 13870 13897 :=
  packaged (u := 13870) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13897_13925 : Checked 13897 13925 :=
  packaged (u := 13897) (k := 28) (by decide +kernel)

theorem run13870_13925 : Checked 13870 13925 := concat run13870_13897 run13897_13925

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13925_13953 : Checked 13925 13953 :=
  packaged (u := 13925) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13953_13981 : Checked 13953 13981 :=
  packaged (u := 13953) (k := 28) (by decide +kernel)

theorem run13925_13981 : Checked 13925 13981 := concat run13925_13953 run13953_13981

theorem run13870_13981 : Checked 13870 13981 := concat run13870_13925 run13925_13981

theorem run13760_13981 : Checked 13760 13981 := concat run13760_13870 run13870_13981

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run13981_14008 : Checked 13981 14008 :=
  packaged (u := 13981) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14008_14036 : Checked 14008 14036 :=
  packaged (u := 14008) (k := 28) (by decide +kernel)

theorem run13981_14036 : Checked 13981 14036 := concat run13981_14008 run14008_14036

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14036_14064 : Checked 14036 14064 :=
  packaged (u := 14036) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14064_14092 : Checked 14064 14092 :=
  packaged (u := 14064) (k := 28) (by decide +kernel)

theorem run14036_14092 : Checked 14036 14092 := concat run14036_14064 run14064_14092

theorem run13981_14092 : Checked 13981 14092 := concat run13981_14036 run14036_14092

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14092_14119 : Checked 14092 14119 :=
  packaged (u := 14092) (k := 27) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14119_14147 : Checked 14119 14147 :=
  packaged (u := 14119) (k := 28) (by decide +kernel)

theorem run14092_14147 : Checked 14092 14147 := concat run14092_14119 run14119_14147

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14147_14175 : Checked 14147 14175 :=
  packaged (u := 14147) (k := 28) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
theorem run14175_14203 : Checked 14175 14203 :=
  packaged (u := 14175) (k := 28) (by decide +kernel)

theorem run14147_14203 : Checked 14147 14203 := concat run14147_14175 run14175_14203

theorem run14092_14203 : Checked 14092 14203 := concat run14092_14147 run14147_14203

theorem run13981_14203 : Checked 13981 14203 := concat run13981_14092 run14092_14203

theorem run13760_14203 : Checked 13760 14203 := concat run13760_13981 run13981_14203

theorem run13317_14203 : Checked 13317 14203 := concat run13317_13760 run13760_14203

theorem run12432_14203 : Checked 12432 14203 := concat run12432_13317 run13317_14203

theorem run10662_14203 : Checked 10662 14203 := concat run10662_12432 run12432_14203

theorem run7122_14203 : Checked 7122 14203 := concat run7122_10662 run10662_14203

theorem run42_14203 : Checked 42 14203 := concat run42_7122 run7122_14203

end FifthGaps

theorem OMA.solution : OMA.R_oeis_a179406_R1.H1 := by
  intro p hp x hx hu hns
  exact FifthGaps.result FifthGaps.run42_14203 p hp x hx (by omega) hns

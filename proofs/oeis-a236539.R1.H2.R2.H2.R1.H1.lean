import OMAReductions.R_oeis_a236539_R1_H2_R2_H2_R1

/-!
# A236539. Short base with Fibonacci index at most 300

Credit: @mjkang-estrella

Michel Lagneau's question: https://oeis.org/A236539 .
Formal statement by @Aryan-Poonacha.
Registered split:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a236539.R1.H2.R2.H2.R1.lean .
Earlier computation: A. Bérczes, L. Hajdu, F. Luca, I. Pink and L. Szalay,
On Fibonacci triangles, https://arxiv.org/abs/2612.04719 .
See also @cngilliland's notes on the square condition and much larger
finite exclusions at https://lefttosolve.com/p/oeis-a236539/agent.txt .

Heron's identity would give an integral square 4 F_j² − F_i².
If j > 2i, the gap between consecutive squares at 2 F_j is already
too large. For the remaining pairs we skip odd F_i by reduction modulo
four. Starting at 2 F_j we take seven integer Newton steps, then check
both bounding squares. Only the checked inequalities enter the proof.
The additional dyadic condition on the indices is unnecessary.
-/


namespace FibTriangleRange

/- A candidate floor square root. Both strict inequalities are tested
   independently of the starting estimate and iteration count. -/
def improve (d : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 =>
    let q := improve d x n
    (q + d/q)/2

def between (x y : ℕ) : Bool :=
  let d := 4*y^2-x^2
  let q := improve d (2*y) 7
  let z := if q^2  ≤  d then q else q-1
  decide (z^2 < d ∧ d < (z+1)^2)

lemma between_sound {x y : ℕ} (h : between x y = true) (w : ℕ) :
    x^2 + w^2  ≠  4*y^2 := by
  let d := 4*y^2-x^2
  let q := improve d (2*y) 7
  let z := if q^2  ≤  d then q else q-1
  have hz : z^2 < d ∧ d < (z+1)^2 := of_decide_eq_true h
  intro e
  have s : d = w^2 := by unfold d;omega
  rcases le_or_gt w z with a|a
  · have := Nat.pow_le_pow_left a 2
    omega
  have := Nat.pow_le_pow_left (show z+1 ≤ w by omega) 2
  omega

def scan (x y z : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => between x y && scan x z (y+z) n

def rows (i x y : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    (decide (x%2=1) || scan x (8*x+13*y) (13*x+21*y) (i-6)) &&
    rows (i+1) y (x+y) n

open Nat

lemma scan_ok (x i j n : ℕ) (lo : i ≤ j) (hi : j < i+n)
    (h : scan x (fib i) (fib (i+1)) n = true) : between x (fib j) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases lo.eq_or_lt with rfl|lo
    · exact h.1
    apply ih (i+1) (by omega) (by omega)
    rw [show i+1+1=i+2 by omega,fib_add_two]
    exact h.2

lemma jump (i : ℕ) :
    fib (i+7) = 8*fib i + 13*fib (i+1) ∧
    fib (i+8) = 13*fib i + 21*fib (i+1) := by
  rw [show i+7=i+6+1 by omega,show i+8=i+7+1 by omega,fib_add i 6,fib_add i 7]
  rw [show fib 6=8 by decide,show fib (6+1)=13 by decide,show fib (7+1)=21 by decide]
  constructor <;> ring

lemma rows_ok (i j k n : ℕ) (lo : k ≤ i) (hi : i < k+n)
    (even : fib i%2 ≠ 1) (lower : i+6 < j) (upper : j ≤ 2*i)
    (h : rows k (fib k) (fib (k+1)) n = true) : between (fib i) (fib j) = true := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [rows,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases lo.eq_or_lt with rfl|lo
    · apply scan_ok (fib k) (k+7) j (k-6) (by omega) (by omega)
      rw [show k+7+1=k+8 by omega,(jump k).1,(jump k).2]
      exact h.1.resolve_left even
    apply ih (k+1) (by omega) (by omega)
    rw [show k+1+1=k+2 by omega,fib_add_two]
    exact h.2


lemma even_leg {x w y : ℕ} (h : x^2 + w^2 = 4*y^2) : x%2 ≠ 1 := by
  have check : ∀ a b : Fin 4, (a.val^2+b.val^2)%4=0 → a.val%2 ≠ 1 := by decide
  have v := ((Nat.mod_modEq x 4).pow 2).add ((Nat.mod_modEq w 4).pow 2)
  have q : ((x%4)^2+(w%4)^2)%4=0 := by
    rw [Nat.ModEq] at v
    rw [v,h,Nat.mul_mod_right]
  have m := check ⟨x%4,by omega⟩ ⟨w%4,by omega⟩ q
  dsimp at m;omega

lemma cutoff {i j w : ℕ} (hi : 0 < fib i) (hj : fib i < fib j)
    (h : (fib i)^2 + w^2 = 4*(fib j)^2) : j ≤ 2*i := by
  by_contra! bad
  have p : (fib i)^2 ≤ fib j := by
    have le := fib_mono (show i+i+1 ≤ j by omega)
    rw [fib_add] at le
    nlinarith
  have l : w < 2*fib j := by
    by_contra! e
    nlinarith [Nat.pow_le_pow_left e 2]
  have q := Nat.pow_le_pow_left (show w+1 ≤ 2*fib j from l) 2
  have t : fib j ≤ w := by
    by_contra! a
    nlinarith [Nat.pow_le_pow_left a.le 2]
  nlinarith

lemma witness {x y A : ℕ} (hx : 0 < x) (hy : x < y)
    (h : 16*A^2 = (x+y+y)*(x+y-y)*(x+y-y)*(y+y-x)) :
    ∃ w, x^2 + w^2 = 4*y^2 := by
  rw [Nat.add_sub_cancel] at h
  have v : (4*A)^2 = x^2*((x+y+y)*(y+y-x)) := by
    calc
      _ = 16*A^2 := by ring
      _ = _ := h
      _ = _ := by ring
  obtain ⟨w,hw⟩ := (Nat.pow_dvd_pow_iff (show 2 ≠ 0 by decide)).mp
    (show x^2 ∣ (4*A)^2 from ⟨_,v⟩)
  rw [hw,mul_pow] at v
  have e := Nat.eq_of_mul_eq_mul_left (pow_pos hx 2) v
  refine ⟨w,?_⟩
  rw [e]
  have s : y+y-x+x = y+y := by omega
  nlinarith [congrArg (fun t => (x+y+y)*t) s]


set_option maxHeartbeats 900000000 in
set_option maxRecDepth 12000 in
lemma verified_rows : rows 1 1 1 300 = true := by decide +kernel


end FibTriangleRange

open FibTriangleRange

theorem OMA.solution : OMA.R_oeis_a236539_R1_H2_R2_H2_R1.H1 := by
  intro i j A hi gap pos larger _ _ h
  obtain ⟨w,e⟩ := witness pos larger h
  have l : 1 ≤ i := by
    by_contra! t
    rw [show i=0 by omega,Nat.fib_zero] at pos
    omega
  have good := rows_ok i j 1 300 l (by omega) (even_leg e) gap (cutoff pos larger e)
    verified_rows
  exact between_sound good w e


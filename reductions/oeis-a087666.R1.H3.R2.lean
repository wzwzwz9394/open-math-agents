import OMAReductions.R_oeis_a087666_R1
import Mathlib

-- Credit: @rongou

/-!
Cloitre conjectured square-root error for the total stopping time in OEIS
A087666. Count the numerator at each observation until it first becomes
divisible by three. Whole periods give a geometric mean, while an incomplete
period at observation k contributes an error of at most its total mass.
Summing through K = floor(log base four of n) costs at most four times the
square root of n. Only the centered contribution beyond this cutoff remains.

The formal stopping time is the infimum in the naturals. The signed
difference in H2 also accounts for its value at any nonterminating start.
-/

namespace OMA.R_oeis_a087666_R1_H3_R2

open Finset
open OMA.S_oeis_a087666 (a)

/-- At observation k the surviving numerators occupy 2^(k+1) residue
classes, periodically modulo 3^(k+1). -/
def H1 : Prop :=
  let s (k m : ℕ) : ℕ := if 3 ∣ (fun x : ℕ => x * (x / 3))^[k] m then 0 else 1
  ∀ k, (∀ m, s k (3^(k+1)+m) = s k m) ∧
    (∑ m ∈ range (3^(k+1)), s k m) = 2^(k+1)

/-- The aggregate excess over the censored stopping time, centered at the
remaining geometric mean, has square-root error. -/
def H2 : Prop :=
  let s (k m : ℕ) : ℕ := if 3 ∣ (fun x : ℕ => x * (x / 3))^[k] m then 0 else 1
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 6 ≤ n →
    let K := Nat.log 4 n
    |(∑ m ∈ Icc 6 n, (a m : ℝ)) -
      (∑ j ∈ range K, ∑ m ∈ Icc 6 n, (s j m : ℝ)) -
      2*((n:ℝ)-5)*(2/3:ℝ)^K| ≤ C*Real.sqrt n

theorem periodic_blocks (P B : ℕ) (f : ℕ → ℕ)
    (period : ∀ x, f (P+x) = f x) (mass : ∑ x ∈ range P, f x = B)
    (q r : ℕ) : (∑ x ∈ range (q*P+r), f x) = q*B + ∑ x ∈ range r, f x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q+1)*P+r = P+(q*P+r) by ring, sum_range_add]
    simp_rw [period, mass, ih]
    ring

theorem prefix_error (P B : ℕ) (f : ℕ → ℕ) (hp : 0 < P)
    (period : ∀ x, f (P+x) = f x) (mass : ∑ x ∈ range P, f x = B) (N : ℕ) :
    |(∑ x ∈ range N, (f x : ℝ)) - (N:ℝ)*((B:ℝ)/P)| ≤ B := by
  let q := N/P
  let r := N%P
  have decomp : q*P+r=N := by dsimp [q,r]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have small : r < P := Nat.mod_lt _ hp
  have subs : (∑ x ∈ range r, f x) ≤ B := by
    rw [← mass]
    exact sum_le_sum_of_subset (range_mono small.le)
  have real_decomp : (q:ℝ)*P+r=N := by exact_mod_cast decomp
  have part : (∑ x ∈ range N, (f x:ℝ)) = (q:ℝ)*B+∑ x ∈ range r, (f x:ℝ) := by
    exact_mod_cast (decomp ▸ periodic_blocks P B f period mass q r)
  have hsum : (∑ x ∈ range r, (f x:ℝ)) ≤ B := by exact_mod_cast subs
  have hP : (0:ℝ)<P := by exact_mod_cast hp
  have hrl : (r:ℝ) ≤ P := by exact_mod_cast small.le
  have frac : (r:ℝ)*((B:ℝ)/P) ≤ B := by
    calc (r:ℝ)*((B:ℝ)/P) ≤ (P:ℝ)*(B/P) := mul_le_mul_of_nonneg_right hrl (by positivity)
         _ = B := by field_simp
  have err : (∑ x ∈ range N, (f x:ℝ)) - (N:ℝ)*((B:ℝ)/P) =
      (∑ x ∈ range r, (f x:ℝ)) - (r:ℝ)*((B:ℝ)/P) := by
    rw [part, ← real_decomp]
    field_simp
    ring
  rw [err, abs_le]
  constructor
  · linarith [show 0 ≤ ∑ x ∈ range r, (f x:ℝ) by positivity]
  · linarith [show 0 ≤ (r:ℝ)*((B:ℝ)/P) by positivity]

theorem interval_error (P B : ℕ) (f : ℕ → ℕ) (hp : 0 < P)
    (period : ∀ x, f (P+x) = f x) (mass : ∑ x ∈ range P, f x = B) (n : ℕ) (hn : 6 ≤ n) :
    |(∑ x ∈ Icc 6 n, (f x:ℝ)) - ((n:ℝ)-5)*((B:ℝ)/P)| ≤ 2*(B:ℝ) := by
  let rho := (B:ℝ)/P
  have h₁ := prefix_error P B f hp period mass (n+1)
  have h₂ := prefix_error P B f hp period mass 6
  have eqn : (∑ x ∈ Icc 6 n, (f x:ℝ)) - ((n:ℝ)-5)*rho =
      ((∑ x ∈ range (n+1), (f x:ℝ)) - (n+1:ℕ)*rho) -
        ((∑ x ∈ range 6, (f x:ℝ)) - (6:ℝ)*rho) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega)]
    push_cast
    ring
  change |(∑ x ∈ Icc 6 n, (f x:ℝ)) - ((n:ℝ)-5)*rho| ≤ _
  rw [eqn]
  refine (abs_sub _ _).trans ?_
  norm_num only [Nat.cast_ofNat] at h₂
  linarith

theorem shallow_error (s : ℕ → ℕ → ℕ)
    (distribution : ∀ k, (∀ m, s k (3^(k+1)+m) = s k m) ∧
      (∑ m ∈ range (3^(k+1)), s k m) = 2^(k+1)) (n K : ℕ) (hn : 6 ≤ n) :
    |(∑ j ∈ range K, ∑ m ∈ Icc 6 n, (s j m:ℝ)) -
      2*((n:ℝ)-5)*(1-(2/3:ℝ)^K)| ≤ 4*((2:ℝ)^K-1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have single := interval_error (3^(K+1)) (2^(K+1)) (s K) (by positivity)
      (distribution K).1 (distribution K).2 n hn
    push_cast at single
    rw [← div_pow] at single
    rw [sum_range_succ]
    have eqn :
        (∑ j ∈ range K, ∑ m ∈ Icc 6 n, (s j m:ℝ)) +
          (∑ m ∈ Icc 6 n, (s K m:ℝ)) - 2*((n:ℝ)-5)*(1-(2/3:ℝ)^(K+1)) =
        ((∑ j ∈ range K, ∑ m ∈ Icc 6 n, (s j m:ℝ)) - 2*((n:ℝ)-5)*(1-(2/3:ℝ)^K)) +
          ((∑ m ∈ Icc 6 n, (s K m:ℝ)) - ((n:ℝ)-5)*(2/3:ℝ)^(K+1)) := by
      rw [pow_succ]
      ring
    rw [eqn]
    refine (abs_add_le _ _).trans ((add_le_add ih single).trans ?_)
    rw [pow_succ]
    linarith

theorem cutoff_le_sqrt (n : ℕ) (hn : 0 < n) :
    (2:ℝ) ^ Nat.log 4 n ≤ Real.sqrt n := by
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num
  exact_mod_cast Nat.pow_log_le_self 4 hn.ne'

theorem main : H1 → H2 → OMA.R_oeis_a087666_R1.H3 := by
  intro counts long
  obtain ⟨C, hC, tail⟩ := long
  refine ⟨C+14, by linarith, ?_⟩
  intro n hn
  let s (k m : ℕ) : ℕ := if 3 ∣ (fun x : ℕ => x * (x / 3))^[k] m then 0 else 1
  let K := Nat.log 4 n
  let A : ℝ := ∑ m ∈ Icc 6 n, (a m : ℝ)
  let B : ℝ := ∑ j ∈ range K, ∑ m ∈ Icc 6 n, (s j m : ℝ)
  let M : ℝ := 2*((n:ℝ)-5)
  let r : ℝ := (2/3:ℝ)^K
  have part : |B-M*(1-r)| ≤ 4*((2:ℝ)^K-1) := shallow_error s counts n K hn
  have rest : |A-B-M*r| ≤ C*Real.sqrt n := tail n hn
  have scale : (2:ℝ)^K ≤ Real.sqrt n := cutoff_le_sqrt n (by omega)
  have one : 1 ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by
    have : (6:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have shift : |M-2*(n:ℝ)| = 10 := by dsimp [M]; rw [show 2*((n:ℝ)-5)-2*n = -10 by ring]; norm_num
  change |A-2*(n:ℝ)| ≤ _
  calc
    |A-2*(n:ℝ)| = |(A-B-M*r + (B-M*(1-r))) + (M-2*(n:ℝ))| := by congr 1; ring
    _ ≤ |A-B-M*r| + |B-M*(1-r)| + |M-2*(n:ℝ)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (C+14)*Real.sqrt n := by rw [shift]; nlinarith

end OMA.R_oeis_a087666_R1_H3_R2

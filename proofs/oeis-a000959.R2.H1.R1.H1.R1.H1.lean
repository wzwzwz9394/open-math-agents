import OMAReductions.R_oeis_a000959_R2_H1_R1_H1_R1
import Mathlib

/- The constraint on i bounds a diagonal of the difference triangle.
The growth estimate below uses the sieve recurrence itself, so no
asymptotics for the lucky numbers are needed. We then read the
necessary values from early stabilized sieve stages and test the
diagonals, retaining only the preceding one.

Credit: @kumoricc1222 for the sieve lemmas and diagonal strategy in
the ancestor reduction R2.H1.R1. -/

open OMA.S_oeis_a000959 OMA.R_oeis_a000959_R2_H1_R1

namespace LuckyTriangle

private theorem stage_lower {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    3 * i ≤ s k i := by
  refine le_trans ?_ (s_le_stage_of_le hk i)
  simp only [s, Nat.mul_one, Nat.zero_add]
  omega

private theorem stage_factor {k i d : ℕ} (hd : 3 * k + 2 ≤ d) :
    k * (i + i / d)^3 ≤ (k + 1) * i^3 := by
  have hc : k * (d+1)^3 ≤ (k+1) * d^3 := by
    have h₁ := Nat.mul_le_mul_right (d^2) hd
    have h₂ := Nat.mul_le_mul_right d hd
    nlinarith
  have he : d * (i + i / d) ≤ (d + 1) * i := by
    nlinarith [Nat.mul_div_le i d]
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < d by omega) 3)
  calc
    d^3 * (k * (i + i/d)^3) = k * (d * (i + i/d))^3 := by ring
    _ ≤ k * ((d+1)*i)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 3)
    _ = k * (d+1)^3 * i^3 := by ring
    _ ≤ (k+1) * d^3 * i^3 := Nat.mul_le_mul_right _ hc
    _ = d^3 * ((k + 1) * i^3) := by ring

/-- After the first stage the denominator is at least 3k+2.
Cubing lets the upper estimate telescope without real powers. -/
theorem stage_cube (k : ℕ) (hk : 1 ≤ k) (i : ℕ) :
    (s k i - 1)^3 ≤ 27 * k * i^3 := by
  induction k, hk using Nat.le_induction generalizing i with
  | base =>
    have h : s 1 i - 1 ≤ 3*i := by
      simp only [s, Nat.mul_one, Nat.zero_add]
      omega
    exact (Nat.pow_le_pow_left h 3).trans_eq (by ring)
  | succ k hk ih =>
    let d := s k (k+1) - 1
    have hd : 3*k+2 ≤ d := by unfold d; have := stage_lower hk (k+1); omega
    rw [s]
    refine (ih (i + i / d)).trans ?_
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 27 (stage_factor (i := i) hd)

/-- If n = t+i with t ≤ 300 then n ≤ 320 + 5√lucky(n) in this region. -/
theorem cut {n : ℕ} (h : n ≤ 320 + 5 * (lucky n).sqrt) : n < 1600 := by
  by_contra! hbig
  have hn : 0 < n := by omega
  have hl : 1600^2 ≤ n^2 := Nat.pow_le_pow_left hbig 2
  have hroot := Nat.pow_le_pow_left (show 4*n ≤ 25*(lucky n).sqrt by omega) 2
  have hh : 15 * n^2 ≤ 625 * (lucky n - 1) := by
    have hu : lucky n ≤ lucky n - 1 + 1 := by omega
    nlinarith [Nat.sqrt_le (lucky n)]
  have he : 15^3 * n^2 ≤ 625^3 * 27 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hn 4)
    calc
      n^4 * (15^3 * n^2) = (15*n^2)^3 := by ring
      _ ≤ (625 * (lucky n - 1))^3 := Nat.pow_le_pow_left hh 3
      _ = 625^3 * (s n n - 1)^3 := by rw [lucky, mul_pow]
      _ ≤ 625^3 * (27*n*n^3) := Nat.mul_le_mul_left _ (stage_cube n hn n)
      _ = n^4 * (625^3 * 27) := by ring
  omega

-- Credit: @kumoricc1222. Adapted from the backward sieve in prefix_lt_240.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c5dacefdadbb0925b1063412a5f01974ac8ec26/reductions/oeis-a000959.R2.H1.R1.lean (via LTS Wiki)
def evalFrom : List ℕ → ℕ → ℕ :=
  List.rec (fun idx => 2 * idx + 1) (fun d _ ih idx =>
    match idx + idx / d with
    | 0 => ih 0
    | m + 1 => ih (m + 1))

def buildDs : ℕ → List ℕ :=
  Nat.rec [] (fun k ds =>
    match evalFrom ds (k + 1) - 1 with
    | 0 => 0 :: ds
    | d + 1 => (d + 1) :: ds)

theorem eval_correct (k i : ℕ) : evalFrom (buildDs k) i = s k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hd : buildDs (k+1) = (evalFrom (buildDs k) (k+1) - 1) :: buildDs k := by
      change (match evalFrom (buildDs k) (k+1) - 1 with
        | 0 => 0 :: buildDs k
        | d + 1 => (d+1) :: buildDs k) = _
      cases evalFrom (buildDs k) (k+1) - 1 <;> rfl
    have hc (d : ℕ) (ds : List ℕ) :
        evalFrom (d :: ds) i = evalFrom ds (i + i/d) := by
      change (match i + i/d with | 0 => evalFrom ds 0 | m+1 => evalFrom ds (m+1)) = _
      cases i + i/d <;> rfl
    rw [hd, hc, ih (k+1), ih]
    rfl

set_option maxRecDepth 4096 in
theorem large_sieve : evalFrom (buildDs 231) 232 = 1641 ∧
    evalFrom (buildDs 231) 1600 = 15007 ∧ evalFrom (buildDs 231) 930 = 8107 := by
  decide +kernel

theorem shrink {n : ℕ} (h : n ≤ 320 + 5 * (lucky n).sqrt) : n ≤ 770 := by
  obtain ⟨hb, ha, hc⟩ := large_sieve
  rw [eval_correct] at hb ha hc
  change s 231 (231+1) = 1641 at hb
  rw [← lucky_eq_s_of_lt 231 1600 (by omega)] at ha
  rw [← lucky_eq_s_of_lt 231 930 (by omega)] at hc
  have hm : Monotone lucky := (strictMono_nat_of_lt_succ lucky_strictMono).monotone
  have square := Nat.sqrt_le (lucky n)
  have hn := hm (cut h).le
  rw [ha] at hn
  have hc' : (lucky n).sqrt ≤ 122 := by
    by_contra! hbad
    nlinarith
  have ht := hm (show n ≤ 930 by omega)
  rw [hc] at ht
  have hlim : (lucky n).sqrt ≤ 90 := by
    by_contra! hbad
    nlinarith
  omega

set_option maxRecDepth 4096 in
theorem small_sieve : evalFrom (buildDs 123) 124 = 781 := by decide +kernel

theorem sieve_reads {n : ℕ} (hn : n ≤ 771) :
    evalFrom (buildDs 123) n = lucky n := by
  have h := small_sieve
  rw [eval_correct] at h ⊢
  change s 123 (123+1) = 781 at h
  exact (lucky_eq_s_of_lt 123 n (by omega)).symm

def distance (x y : ℕ) := x-y + (y-x)

/-- Extend a right-hand diagonal, starting at its new top entry. -/
def extend (x : ℕ) (xs : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun u => [u]) (fun y _ rec u =>
    match distance u y with
    | 0 => u :: rec 0
    | d + 1 => u :: rec (d+1)) xs x

theorem extend_cons (x y : ℕ) (ys : List ℕ) :
    extend x (y::ys) = x :: extend (distance x y) ys := by
  change (match distance x y with
    | 0 => x :: extend 0 ys
    | d + 1 => x :: extend (d+1) ys) = _
  cases distance x y <;> rfl

theorem extend_zero (x : ℕ) (ys : List ℕ) : (extend x ys)[0]? = some x := by
  cases ys with
  | nil => rfl
  | cons y ys => rw [extend_cons]; rfl

theorem extend_next {j y u : ℕ} {ys : List ℕ} {x : ℕ}
    (hy : ys[j]? = some y) (hu : (extend x ys)[j]? = some u) :
    (extend x ys)[j+1]? = some (distance u y) := by
  induction j generalizing x ys with
  | zero =>
    rw [extend_zero] at hu
    cases hu
    cases ys with
    | nil => simp at hy
    | cons h t =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
      subst h
      rw [extend_cons, List.getElem?_cons_succ, extend_zero]
  | succ j ih =>
    cases ys with
    | nil => simp at hy
    | cons h t =>
      rw [extend_cons, List.getElem?_cons_succ]
      rw [List.getElem?_cons_succ] at hy
      rw [extend_cons, List.getElem?_cons_succ] at hu
      exact ih hy hu

/-- At diagonal n entry t is the t-th difference at column n+1-t. -/
def Represents (n : ℕ) (xs : List ℕ) : Prop :=
  ∀ t < n, ∃ u : ℕ, xs[t]? = some u ∧ (u : ℤ) = gilbreath (b 2) t (n+1-t)

theorem represents_succ {n v : ℕ} {xs : List ℕ} (h : Represents n xs)
    (hv : (v : ℤ) = b 2 (n+2)) : Represents (n+1) (extend v xs) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨v, extend_zero _ _, hv⟩
  | succ t ih =>
    intro ht
    obtain ⟨u, hu, eu⟩ := ih (by omega)
    obtain ⟨w, hw, ew⟩ := h t (by omega)
    refine ⟨distance u w, extend_next hw hu, ?_⟩
    rw [gilbreath, show n+1+1-(t+1) = n+1-t by omega,
      show n+1-t+1 = n+1+1-t by omega, ← eu, ← ew]
    unfold distance
    rcases le_total u w with hle | hle
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega

/-- For entry t, parameter r is n-16-t. (r / 5)² > lucky n
means t lies outside the region to check. -/
def checkRow (v r : ℕ) (xs : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun x _ rec r => (Nat.ble x 2 || Nat.blt v ((r/5)^2)) && rec (r-1)) xs r

theorem checkRow_sound {v r t x : ℕ} {xs : List ℕ}
    (h : checkRow v r xs = true) (hx : xs[t]? = some x)
    (hle : ((r-t)/5)^2 ≤ v) : x ≤ 2 := by
  induction t generalizing r xs with
  | zero =>
    cases xs with
    | nil => simp at hx
    | cons y ys =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst y
      change ((Nat.ble x 2 || Nat.blt v ((r/5)^2)) && checkRow v (r-1) ys) = true at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      rw [Nat.sub_zero] at hle
      omega
  | succ t ih =>
    cases xs with
    | nil => simp at hx
    | cons y ys =>
      rw [List.getElem?_cons_succ] at hx
      change ((Nat.ble y 2 || Nat.blt v ((r/5)^2)) && checkRow v (r-1) ys) = true at h
      apply ih (Bool.and_eq_true_iff.mp h).2 hx
      rwa [show r-1-t = r-(t+1) by omega]

def entry (ds : List ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 5 else evalFrom ds (n+2)

/-- Diagonal n+1 starts with b 2 (n+2), and we test it against lucky (n+1). -/
def scanStep (ds : List ℕ) (n : ℕ) : Option (List ℕ) → Option (List ℕ)
  | none => none
  | some xs =>
    let ys := extend (entry ds n) xs
    if Nat.blt (n+1) 240 || checkRow (evalFrom ds (n+1)) (n+1-16) ys then
      some ys
    else none

def scan (ds : List ℕ) : ℕ → Option (List ℕ) :=
  Nat.rec (some []) (scanStep ds)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked : (scan (buildDs 123) 770).isSome = true := by decide +kernel

def Covers (n : ℕ) : Prop :=
  ∀ j ≤ n, 240 ≤ j → ∀ t < j, j ≤ t + 5 * (lucky j).sqrt + 20 →
    gilbreath (b 2) t (j+1-t) ≤ 2

theorem scan_sound {n : ℕ} (hn : n ≤ 770) (xs : List ℕ)
    (hx : scan (buildDs 123) n = some xs) : Represents n xs ∧ Covers n := by
  induction n generalizing xs with
  | zero =>
    constructor
    · intro t h
      omega
    · intro j h h'
      omega
  | succ n ih =>
    let ds := buildDs 123
    change scanStep ds n (scan ds n) = some xs at hx
    cases hp : scan ds n with
    | none => rw [hp] at hx; contradiction
    | some ys =>
      obtain ⟨hy, hc⟩ := ih (by omega) ys hp
      have hb : (entry ds n : ℤ) = b 2 (n+2) := by
        cases n with
        | zero => rfl
        | succ m =>
          simp only [entry, ds, b, Nat.succ_ne_zero, ↓reduceIte]
          rw [sieve_reads (by omega)]
          simp
      have hrep := represents_succ hy hb
      rw [hp, scanStep] at hx
      split at hx
      next htest =>
        have he := Option.some.inj hx
        subst xs
        refine ⟨hrep, ?_⟩
        intro j hj hj' t ht hw
        rcases Nat.eq_or_lt_of_le hj with heq | hlt
        · subst j
          obtain ⟨u, hu, eu⟩ := hrep t ht
          have hr : checkRow (lucky (n+1)) (n+1-16) (extend (entry ds n) ys) = true := by
            rcases Bool.or_eq_true_iff.mp htest with hf | hrow
            · rw [Nat.blt_eq] at hf
              omega
            · rw [← sieve_reads (show n+1 ≤ 771 by omega)]
              exact hrow
          have hs : ((n+1-16-t)/5)^2 ≤ lucky (n+1) := by
            refine le_trans (Nat.pow_le_pow_left (show (n+1-16-t)/5 ≤ (lucky (n+1)).sqrt by omega) 2) ?_
            rw [sq]
            exact Nat.sqrt_le _
          have := checkRow_sound hr hu hs
          omega
        · exact hc j (by omega) hj' t ht hw
      next => contradiction

theorem covered (hc : (scan (buildDs 123) 770).isSome = true) : Covers 770 := by
  cases h : scan (buildDs 123) 770 with
  | none => rw [h] at hc; contradiction
  | some xs => exact (scan_sound le_rfl xs h).2

end LuckyTriangle

theorem OMA.solution : OMA.R_oeis_a000959_R2_H1_R1_H1_R1.H1 := by
  intro t i ht ht' hi hn hi'
  have hsmall : t + i ≤ 770 := LuckyTriangle.shrink (by omega)
  have hc := LuckyTriangle.covered LuckyTriangle.checked (t+i) hsmall hn t (by omega) (by omega)
  rwa [show t+i+1-t = i+1 by omega] at hc

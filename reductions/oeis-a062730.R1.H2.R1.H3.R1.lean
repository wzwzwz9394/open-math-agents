import OMAReductions.R_oeis_a062730_R1_H2_R1
import Mathlib

-- Reduction oeis-a062730.R1.H2.R1.H3.R1 of step oeis-a062730.R1.H2.R1.H3
-- Credit: @MonMothma1ABY

/- A finite search for each fixed spacing in Pascal's triangle.

Take the three columns i, j = i+a and j+a in the increasing half
of row r. Set t = r-2j and c = t^2-r. H1 and H2 are proved here.
H3 is the remaining open step. The equivalence criterion_iff
includes the reverse implication to rule out extraneous tests.

Pairing second differences at j+s and j-s leaves a difference
of two nearby weights from row r+2. This gives a band of only
260a^2 + 1 possible values of c, independent of the row.

The cleared progression equation has a factor r+t+2u in two of
its three terms. Reflect each factor in the remaining product
using t^2+t = c-2u modulo r+t+2u. We get a product independent
of t, nonzero by the choice of u modulo three. One divisor d of
its absolute value recovers t as the floor square root of d+c-2u.
Thus the only unbounded parameter in H3 is a. The explicit row
bound also holds without the parity restriction on a. -/

namespace OMA.R_oeis_a062730_R1_H2_R1_H3_R1

open Finset

/-- Only quadratically many center defects per spacing. -/
def H1 : Prop :=
  ∀ r i a : ℕ, 0 < a → 24 ≤ r → 2*(i+a+a) ≤ r →
    2*r.choose (i+a) = r.choose i + r.choose (i+a+a) →
    let t : ℤ := (r:ℤ)-2*((i:ℤ)+a)
    2-4*(a:ℤ)^2 ≤ t^2-r ∧ t^2-r ≤ 2+256*(a:ℤ)^2

/-- A divisor of a nonzero product depending only on a and the defect.
The congruence uniquely selects one of the three shifts. -/
def H2 : Prop :=
  ∀ (r t : ℤ) (a : ℕ), 3 ≤ a →
    (∏ v ∈ range (a+a), (r + t + 2*((v:ℤ)+1-a))) +
      (∏ v ∈ range (a+a), (r - t + 2*((v:ℤ)+1-a))) =
      2*(∏ v ∈ range a, (r + t + 2*((v:ℤ)+1))) *
        (∏ v ∈ range a, (r - t + 2*((v:ℤ)+1))) →
    let c := t^2-r
    ∃ u : ℤ, 1 ≤ u ∧ u ≤ 3 ∧ (c-2*u)%3 = 1 ∧
      let P := ∏ v ∈ range (a+a), 2*(((v:ℤ)+1-a-u)*((v:ℤ)+1-a-u+1) - (c-2*u))
      P ≠ 0 ∧ r+t+2*u ∣ P ∧ |P| ≤ (2*((2*(a:ℤ)+5)^2 + 6 + |c|))^(a+a)

/-- Open. After choosing a, all the searches are finite. Each divisor
gives just one candidate. No binomial coefficient of a large row is needed. -/
def H3 : Prop :=
  ∀ a : ℕ, 3 ≤ a → Even a →
    ∀ c ∈ Icc (2-4*(a:ℤ)^2) (2+256*(a:ℤ)^2),
    ∀ u ∈ Icc (1:ℤ) 3, (c-2*u)%3 = 1 →
    let P := ∏ v ∈ range (a+a), 2*(((v:ℤ)+1-a-u)*((v:ℤ)+1-a-u+1) - (c-2*u))
    ∀ d ∈ P.natAbs.divisors,
    let t : ℤ := ((d:ℤ)+c-2*u).toNat.sqrt
    let r := t^2-c
    r+t+2*u = d → 24 ≤ r → 2*a ≤ t → t ≤ r-2*a → Even (r-t) →
    (∏ v ∈ range (a+a), (r + t + 2*((v:ℤ)+1-a))) +
      (∏ v ∈ range (a+a), (r - t + 2*((v:ℤ)+1-a))) =
      2*(∏ v ∈ range a, (r + t + 2*((v:ℤ)+1))) *
        (∏ v ∈ range a, (r - t + 2*((v:ℤ)+1))) →
    IsSquare (r.toNat+2) ∨ IsSquare (r.toNat+4)

/-- An arithmetic progression on equally spaced arguments rules out
strictly increasing consecutive differences throughout the interval. -/
lemma ap_slope (f : ℕ → ℤ) (i a : ℕ) (ha : 0 < a)
    (ap : 2*f (i+a) = f i + f (i+a+a)) :
    ∃ k : ℕ, i ≤ k ∧ k+2 ≤ i+a+a ∧ f k + f (k+2) ≤ 2*f (k+1) := by
  by_contra! bad
  let D := fun k => f (k+1) - f k
  have inc (k : ℕ) (lo : i ≤ k) (hi : k+2 ≤ i+a+a) : D k < D (k+1) := by
    change f (k+1) - f k < f (k+2) - f (k+1)
    have := bad k lo hi
    omega
  have strict (j : ℕ) (hj : j < a) : D (i+j) < D (i+a+j) := by
    have later (t : ℕ) (lt : i+j < t) (ht : t < i+a+a) : D (i+j) < D t := by
      induction t, lt using Nat.le_induction with
      | base => exact inc _ (by omega) (by omega)
      | succ t h ih => exact (ih (by omega)).trans (inc t (by omega) (by omega))
    exact later _ (by omega) (by omega)
  have hlt : (∑ j ∈ range a, D (i+j)) < ∑ j ∈ range a, D (i+a+j) :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.mpr ha⟩ fun j hj => strict j (mem_range.mp hj)
  have tel (s : ℕ) : (∑ j ∈ range a, D (s+j)) = f (s+a) - f s := by
    simpa only [D, Nat.add_assoc, Nat.add_zero] using sum_range_sub (fun j => f (s+j)) a
  rw [tel, tel] at hlt
  omega

-- Adapted from the consecutive_square calculation of @MonMothma1ABY,
-- following @UlteriorAI, retaining the second difference instead of setting it to zero.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a062730.R1.H2.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/48f72fe18931a2e5a8c1789da3224ebe37516ee7/reductions/oeis-a062730.R2.lean#L207-L232
lemma choose_curve (r k : ℕ) (hk : 2*(k+1) ≤ r) :
    ((r:ℤ)-k)*(k+2) * ((r.choose k:ℤ) + r.choose (k+2) - 2*r.choose (k+1)) =
      (r.choose (k+1):ℤ) * (((r-2*(k+1):ℕ):ℤ)^2 - (r+2)) := by
  have e1 := Nat.choose_succ_right_eq r k
  have e2 := Nat.choose_succ_right_eq r (k+1)
  zify [(by omega : k ≤ r), (by omega : k+1 ≤ r), hk] at e1 e2 ⊢
  linear_combination (-((k:ℤ)+2))*e1 + ((r:ℤ)-k)*e2

lemma center_bound (r i a : ℕ) (ha : 0 < a) (h : 2*(i+a+a) ≤ r)
    (ap : 2*r.choose (i+a) = r.choose i + r.choose (i+a+a)) :
    (r-2*(i+a+a))^2 ≤ r+2 ∧ r+2 ≤ (r-2*i)^2 := by
  let f := fun k => (r.choose k : ℤ)
  have hp : 2*f (i+a) = f i + f (i+a+a) := by unfold f; exact_mod_cast ap
  have pos (k : ℕ) (hk : k+2 ≤ i+a+a) :
      0 < f (k+1) ∧ 0 ≤ ((r:ℤ)-k)*(k+2) := by
    constructor
    · unfold f
      exact_mod_cast Nat.choose_pos (by omega : k+1 ≤ r)
    · exact mul_nonneg (by omega) (by omega)
  constructor
  · obtain ⟨k, _, hk, diff⟩ := ap_slope f i a ha hp
    have hz := mul_nonpos_of_nonneg_of_nonpos (pos k hk).2 (sub_nonpos.mpr diff)
    unfold f at hz
    rw [choose_curve r k (by omega)] at hz
    have aux : ((r-2*(k+1):ℕ):ℤ)^2 ≤ (r:ℤ)+2 := by
      by_contra! high
      exact hz.not_gt (mul_pos (pos k hk).1 (sub_pos.mpr high))
    exact (Nat.pow_le_pow_left (by omega : r-2*(i+a+a) ≤ r-2*(k+1)) 2).trans
      (by exact_mod_cast aux)
  · obtain ⟨k, lo, hk, diff⟩ :=
      ap_slope (fun j => -f j) i a ha (by linarith only [hp])
    have rev : 2*f (k+1) ≤ f k + f (k+2) := by linarith only [diff]
    have hz := mul_nonneg (pos k hk).2 (sub_nonneg.mpr rev)
    unfold f at hz
    rw [choose_curve r k (by omega)] at hz
    have aux : (r:ℤ)+2 ≤ ((r-2*(k+1):ℕ):ℤ)^2 := by
      by_contra! low
      exact hz.not_gt (mul_neg_of_pos_of_neg (pos k hk).1 (sub_neg.mpr low))
    exact le_trans (by exact_mod_cast aux)
      (Nat.pow_le_pow_left (by omega : r-2*(k+1) ≤ r-2*i) 2)

lemma weight_diff (r j s : ℕ) (hs : s ≤ j) (hj : 2*(j+s) ≤ r) :
    let t : ℤ := (r:ℤ)-2*j
    let U : ℤ := (r+2).choose (j+1+s)
    let V : ℤ := (r+2).choose (j+1-s)
    0 ≤ U-V ∧ (r:ℤ)*(U-V) ≤ 8*s*t*U := by
  intro t U V
  let F := fun u => ((r+2).choose u : ℤ)
  have mono (u v : ℕ) (huv : u ≤ v) (hv : v ≤ j+1+s) : F u ≤ F v := by
    induction v, huv using Nat.le_induction with
    | base => exact le_rfl
    | succ v _ ih =>
      apply (ih (by omega)).trans
      unfold F
      exact_mod_cast Nat.choose_le_succ_of_lt_half_left (by omega : v < (r+2)/2)
  refine ⟨sub_nonneg.mpr (mono (j+1-s) (j+1+s) (by omega) le_rfl), ?_⟩
  have one (u : ℕ) (lo : j+1-s ≤ u) (hi : u < j+1+s) :
      (r:ℤ)*(F (u+1)-F u) ≤ 4*t*U := by
    have id : ((r:ℤ)+2-u)*(F (u+1)-F u) = ((r:ℤ)+1-2*u)*F (u+1) := by
      have e := Nat.choose_succ_right_eq (r+2) u
      zify [(by omega : u ≤ r+2)] at e
      unfold F
      linear_combination e
    have hdiff := sub_nonneg.mpr (mono u (u+1) (by omega) hi)
    have hle : F (u+1) ≤ U := mono _ (j+1+s) hi le_rfl
    calc
      _ ≤ 2 * (((r:ℤ)+2-u)*(F (u+1)-F u)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by omega) hdiff
      _ = 2 * (((r:ℤ)+1-2*u)*F (u+1)) := by rw [id]
      _ ≤ 2 * (2*t*U) := mul_le_mul_of_nonneg_left
        (mul_le_mul (by omega) hle (Int.natCast_nonneg _) (by omega)) (by decide)
      _ = 4*t*U := by ring
  have chain (v : ℕ) (lo : j+1-s ≤ v) (hi : v ≤ j+1+s) :
      (r:ℤ)*(F v-V) ≤ ((v:ℤ) - ((j+1-s:ℕ):ℤ))*(4*t*U) := by
    induction v, lo using Nat.le_induction with
    | base => simp [F, V]
    | succ v hv ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega), one v hv (by omega)]
  have bound := chain (j+1+s) (by omega) le_rfl
  rw [show ((j+1+s:ℕ):ℤ) - ((j+1-s:ℕ):ℤ) = 2*s by omega] at bound
  exact bound.trans_eq (by ring)

lemma cross_weight (r j d e : ℕ) (hj : j ≤ r) :
    r.choose j * ((j+d).factorial * (r-j+e).factorial) =
    r.factorial * ((j+1).ascFactorial d * (r-j+1).ascFactorial e) := by
  rw [← Nat.factorial_mul_ascFactorial, ← Nat.factorial_mul_ascFactorial,
    ← Nat.choose_mul_factorial_mul_factorial hj]
  ring

lemma cross_product (x m : ℕ) (f : ℕ → ℤ)
    (h : ∀ v, f v = 2*((x:ℤ)+1+v)) :
    (∏ v ∈ range m, f v) = 2^m * (((x+1).ascFactorial m : ℕ) : ℤ) := by
  simp only [h, prod_mul_distrib, prod_const, card_range, Nat.ascFactorial_eq_prod_range,
    Nat.cast_prod, Nat.cast_add, Nat.cast_one]

lemma cross_ap (r i a : ℕ) (ha : 0 < a) (h : 2*(i+a+a) ≤ r)
    (ap : 2*r.choose (i+a) = r.choose i + r.choose (i+a+a)) :
    let t : ℤ := (r:ℤ) - 2*((i:ℤ)+a)
    (∏ v ∈ range (a+a), ((r:ℤ) + t + 2*((v:ℤ)+1-a))) +
    (∏ v ∈ range (a+a), ((r:ℤ) - t + 2*((v:ℤ)+1-a))) =
    2*(∏ v ∈ range a, ((r:ℤ) + t + 2*((v:ℤ)+1))) *
      (∏ v ∈ range a, ((r:ℤ) - t + 2*((v:ℤ)+1))) := by
  intro t
  have hk : i+a+a < r := by omega
  have hi := cross_weight r i (a+a) 0 (by omega)
  have hj := cross_weight r (i+a) a a (by omega)
  have hl := cross_weight r (i+a+a) 0 (a+a) hk.le
  rw [show i+(a+a) = i+a+a by omega, Nat.add_zero, Nat.ascFactorial_zero, mul_one] at hi
  rw [show r-(i+a)+a = r-i by omega] at hj
  rw [Nat.add_zero, show r-(i+a+a)+(a+a) = r-i by omega,
    Nat.ascFactorial_zero, one_mul] at hl
  have eq : (r-(i+a+a)+1).ascFactorial (a+a) + (i+1).ascFactorial (a+a) =
      2 * ((i+a+1).ascFactorial a * (r-(i+a)+1).ascFactorial a) := by
    apply mul_left_cancel₀ (Nat.factorial_pos r).ne'
    rw [mul_add, ← hl, ← hi, mul_left_comm _ 2, ← hj, ← add_mul, add_comm _ (r.choose i),
      ← ap, mul_assoc]
  have ez := congrArg (fun x : ℕ => (x : ℤ)) eq
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at ez
  rw [cross_product (r-(i+a+a)) (a+a) _ (fun v => by dsimp [t]; omega),
    cross_product i (a+a) _ (fun v => by dsimp [t]; omega),
    cross_product (r-(i+a)) a _ (fun v => by dsimp [t]; omega),
    cross_product (i+a) a _ (fun v => by dsimp [t]; omega),
    ← mul_add, ez, pow_add]
  ring

lemma cross_back (r i a : ℕ) (ha : 0 < a) (h : 2*(i+a+a) ≤ r)
    (cross :
      let t : ℤ := (r:ℤ) - 2*((i:ℤ)+a)
      (∏ v ∈ range (a+a), ((r:ℤ) + t + 2*((v:ℤ)+1-a))) +
      (∏ v ∈ range (a+a), ((r:ℤ) - t + 2*((v:ℤ)+1-a))) =
      2*(∏ v ∈ range a, ((r:ℤ) + t + 2*((v:ℤ)+1))) *
        (∏ v ∈ range a, ((r:ℤ) - t + 2*((v:ℤ)+1)))) :
    2*r.choose (i+a) = r.choose i + r.choose (i+a+a) := by
  dsimp only at cross
  rw [cross_product (r-(i+a+a)) (a+a) _ (fun v => by omega),
    cross_product i (a+a) _ (fun v => by omega),
    cross_product (r-(i+a)) a _ (fun v => by omega),
    cross_product (i+a) a _ (fun v => by omega),
    ← mul_add, pow_add] at cross
  have hk : i+a+a < r := by omega
  have hi := cross_weight r i (a+a) 0 (by omega)
  have hj := cross_weight r (i+a) a a (by omega)
  have hl := cross_weight r (i+a+a) 0 (a+a) hk.le
  rw [show i+(a+a) = i+a+a by omega, Nat.add_zero, Nat.ascFactorial_zero, mul_one] at hi
  rw [show r-(i+a)+a = r-i by omega] at hj
  rw [Nat.add_zero, show r-(i+a+a)+(a+a) = r-i by omega,
    Nat.ascFactorial_zero, one_mul] at hl
  have eq : (r-(i+a+a)+1).ascFactorial (a+a) + (i+1).ascFactorial (a+a) =
      2 * ((i+a+1).ascFactorial a * (r-(i+a)+1).ascFactorial a) := by
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    apply mul_left_cancel₀ (show (2:ℤ)^a * 2^a ≠ 0 by positivity)
    rw [cross]
    ring
  apply mul_right_cancel₀ (Nat.mul_pos (Nat.factorial_pos (i+a+a))
    (Nat.factorial_pos (r-i))).ne'
  rw [mul_assoc, hj, add_comm (r.choose i), add_mul, hl, hi, ← mul_add, eq, mul_left_comm 2]

private lemma reflected_congr (s : Finset ℕ) (P A B : ℕ → ℤ) (M : ℤ)
    (h : ∀ i, M ∣ P i - A i * B i) :
    M ∣ (∏ i ∈ s, P i) - (∏ i ∈ s, A i) * (∏ i ∈ s, B i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi]
    have he :
        P i * (∏ j ∈ s, P j) - (A i * ∏ j ∈ s, A j) * (B i * ∏ j ∈ s, B j) =
        (P i - A i * B i) * (∏ j ∈ s, P j) +
        A i * B i * ((∏ j ∈ s, P j) - (∏ j ∈ s, A j) * (∏ j ∈ s, B j)) := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left (h i) _) (dvd_mul_of_dvd_right ih _)

private lemma not_pronic (b : ℤ) : b * (b + 1) % 3 ≠ 1 := by
  have h : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rw [Int.mul_emod, Int.add_emod]
  rcases h with h | h | h <;> norm_num [h]

lemma reflected_exact (r t : ℤ) (a : ℕ) (ha : 3 ≤ a)
    (cross : (∏ v ∈ range (a+a), (r + t + 2*((v:ℤ)+1-a))) +
      (∏ v ∈ range (a+a), (r - t + 2*((v:ℤ)+1-a))) =
      2*(∏ v ∈ range a, (r + t + 2*((v:ℤ)+1))) *
        (∏ v ∈ range a, (r - t + 2*((v:ℤ)+1)))) :
    ∃ u : ℤ, 1 ≤ u ∧ u ≤ 3 ∧ (t^2-r-2*u)%3 = 1 ∧
      let P := ∏ v ∈ range (a+a), 2*(((v:ℤ)+1-a-u)*((v:ℤ)+1-a-u+1) - (t^2-r-2*u))
      P ≠ 0 ∧ r+t+2*u ∣ P ∧ |P| ≤ (2 * ((2*(a:ℤ)+5)^2 + 6 + |t^2-r|))^(a+a) := by
  have hu : ∃ u : ℤ, 1 ≤ u ∧ u ≤ 3 ∧ (t^2-r-2*u)%3 = 1 := by
    have h : (t^2-r)%3 = 0 ∨ (t^2-r)%3 = 1 ∨ (t^2-r)%3 = 2 := by omega
    rcases h with h | h | h
    · exact ⟨1, by omega, by omega, by omega⟩
    · exact ⟨3, by omega, by omega, by omega⟩
    · exact ⟨2, by omega, by omega, by omega⟩
  obtain ⟨u,hu,hu',hmod⟩ := hu
  let M := r+t+2*u
  let b : ℕ → ℤ := fun v => (v:ℤ)+1-a-u
  let A : ℕ → ℤ := fun v => r-t+2*((v:ℤ)+1-a)
  let B : ℕ → ℤ := fun v => b v+1+t
  let P : ℕ → ℤ := fun v => 2*(b v*(b v+1) - (t^2-r-2*u))
  refine ⟨u,hu,hu',hmod, ?_⟩
  change (∏ v ∈ range (a+a), P v) ≠ 0 ∧ M ∣ (∏ v ∈ range (a+a), P v) ∧
    |∏ v ∈ range (a+a), P v| ≤ (2 * ((2*(a:ℤ)+5)^2 + 6 + |t^2-r|))^(a+a)
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro v _
    have hn : b v*(b v+1) ≠ t^2-r-2*u := by
      intro e
      exact not_pronic (b v) (by rw [e, hmod])
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn)
  · let z := (u-1).toNat
    have hz : (z:ℤ) = u-1 := by dsimp [z]; omega
    have hz1 : z ∈ range a := mem_range.mpr (by omega)
    have hz2 : z+a ∈ range (a+a) := mem_range.mpr (by omega)
    have h1 : M ∣ ∏ v ∈ range a, (r+t+2*((v:ℤ)+1)) := by
      have h := dvd_prod_of_mem (fun v : ℕ => r+t+2*((v:ℤ)+1)) hz1
      rwa [show r+t+2*((z:ℤ)+1) = M by dsimp [M]; omega] at h
    have h2 : M ∣ ∏ v ∈ range (a+a), (r+t+2*((v:ℤ)+1-a)) := by
      have h := dvd_prod_of_mem (fun v : ℕ => r+t+2*((v:ℤ)+1-a)) hz2
      rwa [show r+t+2*(((z+a:ℕ):ℤ)+1-a) = M by dsimp [M]; omega] at h
    have h3 : M ∣ ∏ v ∈ range (a+a), A v := by
      apply (dvd_add_right h2).mp
      dsimp [A]
      rw [cross]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
    have h4 := reflected_congr (range (a+a)) P A B M (by
      intro v
      refine ⟨2-B v, ?_⟩
      dsimp [P,A,B,b,M]
      ring)
    exact (dvd_sub_left (dvd_mul_of_dvd_left h3 _)).mp h4
  · let L := 2 * ((2*(a:ℤ)+5)^2 + 6 + |t^2-r|)
    rw [Finset.abs_prod]
    have hb : ∀ v ∈ range (a+a), |P v| ≤ L := by
      intro v hv
      have hv' := mem_range.mp hv
      have h0 : |b v| ≤ 2*(a:ℤ)+5 := by rw [abs_le]; dsimp [b]; omega
      have h1 : |b v+1| ≤ 2*(a:ℤ)+5 := by rw [abs_le]; dsimp [b]; omega
      have h2 : |b v * (b v+1)| ≤ (2*(a:ℤ)+5)^2 := by
        rw [abs_mul,sq]
        exact mul_le_mul h0 h1 (abs_nonneg _) (by omega)
      have h3 := abs_le.mp h2
      have h4 := abs_le.mp (le_refl |t^2-r|)
      dsimp [P,L]
      rw [abs_le]
      omega
    have h := Finset.prod_le_prod (fun v _ => abs_nonneg (P v)) hb
    rw [prod_const,card_range] at h
    exact h


-- Adapted from the equal-gap case of main by @MonMothma1ABY.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a062730.R1.H2.R1.lean#L530-L572 (via LTS Wiki)
open OMA.R_oeis_a062730_R1_H2_R1 in
lemma originals (target : OMA.R_oeis_a062730_R1_H2_R1.H3) (r i a : ℕ)
    (ha : 3 ≤ a) (even : Even a) (hr : 24 ≤ r) (h : 2*(i+a+a) ≤ r)
    (ap : 2*r.choose (i+a) = r.choose i + r.choose (i+a+a)) :
    IsSquare (r+2) ∨ IsSquare (r+4) := by
  let j := i+a
  let k := j+a
  have hij : i < j := by omega
  have hjk : j < k := by omega
  have hi := left_strict r i j hij (by omega)
  have hj := left_strict r j k hjk h
  have ht := (local_test r i j k hij hjk h hi hj).mp ap
  have he : Even (j-i) := by rwa [show j-i = a by omega]
  have shift := equal_shift r i j k hij hjk (by omega) ap he (by omega)
  rw [show k-i = a+a by omega, show j-i = a by omega] at shift ht
  rw [show k-j = a by omega] at ht
  have hd := transfer (r+3) i (a+a) (r-2*k+3) (2*a^2) (by omega)
    (by rw [mul_comm]; exact shift)
  have hs := target a (r-2*k) (r+3) (by omega) even ha
    (by omega) (by omega) ⟨k, by omega⟩ hd
  dsimp only at hs
  rw [show r+3-3 = r by omega, show (r-(r-2*k))/2 = k by omega,
    show k-a = j by omega, show j-a = i by omega, show r+3-1 = r+2 by omega] at hs
  exact hs ht

/-- Apply the slope test to both sides of the midpoint at once. -/
lemma paired_slope (f : ℕ → ℤ) (i a : ℕ) (ha : 0 < a)
    (ap : 2*f (i+a) = f i + f (i+a+a)) :
    let j := i+a
    let D := fun u => f (u-1) + f (u+1) - 2*f u
    ∃ s < a, D (j+s) + D (j-s) ≤ 0 := by
  intro j D
  let F := fun k => f k + f (2*j-k)
  have symm : 2*F (i+a) = F i + F (i+a+a) := by
    unfold F
    rw [show 2*j-(i+a) = i+a by omega, show 2*j-i = i+a+a by omega,
      show 2*j-(i+a+a) = i by omega]
    omega
  obtain ⟨k,lo,hi,h⟩ := ap_slope F i a ha symm
  let v := 2*j-(k+1)
  have sum : D (k+1) + D v ≤ 0 := by
    unfold F at h
    unfold D
    rw [show k+1-1 = k by omega, show k+1+1 = k+2 by omega,
      show v-1 = 2*j-(k+2) by omega, show v+1 = 2*j-k by omega]
    unfold v
    omega
  by_cases le : k+1 ≤ j
  · refine ⟨j-(k+1), by omega, ?_⟩
    rw [show j+(j-(k+1)) = v by omega, show j-(j-(k+1)) = k+1 by omega, add_comm]
    exact sum
  · refine ⟨k+1-j, by omega, ?_⟩
    rw [show j+(k+1-j) = k+1 by omega, show j-(k+1-j) = v by omega]
    exact sum

lemma weighted_curve (r l : ℕ) (lo : 0 < l) (hi : 2*l ≤ r) :
    ((r:ℤ)+1)*(r+2) * ((r.choose (l-1):ℤ) + r.choose (l+1) - 2*r.choose l) =
      ((r+2).choose (l+1):ℤ) * (((r:ℤ)-2*l)^2 - (r+2)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lo.ne'
  have q := choose_curve r k hi
  rw [Nat.cast_sub hi] at q
  push_cast at q
  have b := Nat.choose_mul_succ_eq r (k+1)
  have c := Nat.add_one_mul_choose_eq (r+1) (k+1)
  zify [show k+1 ≤ r+1 by omega] at b c
  have W : ((r:ℤ)+1)*(r+2)*r.choose (k+1) =
      ((r:ℤ)-k)*(k+2)*((r+2).choose (k+2):ℤ) := by
    linear_combination ((r:ℤ)+2)*b + ((r:ℤ)-k)*c
  have pos : 0 < ((r:ℤ)-k)*(k+2) := mul_pos (by omega) (by omega)
  apply mul_left_cancel₀ pos.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  push_cast
  linear_combination ((r:ℤ)+1)*(r+2)*q + (((r:ℤ)-2*((k:ℤ)+1))^2 - (r+2))*W


lemma pair_formula (r j s : ℕ) (hs : s < j) (hj : 2*(j+s) ≤ r) :
    let f := fun u => (r.choose u : ℤ)
    let D := fun u => f (u-1) + f (u+1) - 2*f u
    let t : ℤ := (r:ℤ)-2*j
    let U : ℤ := (r+2).choose (j+1+s)
    let V : ℤ := (r+2).choose (j+1-s)
    ((r:ℤ)+1)*(r+2) * (D (j+s) + D (j-s)) =
      (t^2-r-2+4*s^2)*(U+V) - 4*s*t*(U-V) := by
  intro f D t U V
  unfold D f
  rw [mul_add _ (f _ + _ - _) _, weighted_curve r (j+s) (by omega) hj,
    weighted_curve r (j-s) (by omega) (by omega),
    show j+s+1 = j+1+s by omega, show j-s+1 = j+1-s by omega,
    Nat.cast_sub hs.le, Nat.cast_add]
  unfold t U V
  ring

lemma pair_upper (r a s t U V : ℤ)
    (hr : 0 < r) (hs : 0 ≤ s) (hsa : s ≤ a) (ht : 0 ≤ t)
    (hu : 0 < U) (hv : 0 < V) (size : t^2 ≤ 8*r)
    (diff : r*(U-V) ≤ 8*s*t*U)
    (curve : (t^2-r-2+4*s^2)*(U+V) - 4*s*t*(U-V) ≤ 0) :
    t^2-r ≤ 2+256*a^2 := by
  have bound : 4*s*t*(U-V) ≤ 256*a^2*(U+V) := by
    apply le_of_mul_le_mul_left _ hr
    calc
      r * (4*s*t*(U-V)) = 4*s*t*(r*(U-V)) := by ring
      _ ≤ 4*s*t*(8*s*t*U) := mul_le_mul_of_nonneg_left diff (by positivity)
      _ = 32*s^2*U*t^2 := by ring
      _ ≤ 32*s^2*U*(8*r) := mul_le_mul_of_nonneg_left size (by positivity)
      _ = r*(256*s^2*U) := by ring
      _ ≤ r*(256*a^2*(U+V)) := by
        have : 0 ≤ a := hs.trans hsa
        gcongr
        omega
  have q := le_of_mul_le_mul_right ((sub_nonpos.mp curve).trans bound) (add_pos hu hv)
  linarith only [q, sq_nonneg s]


/-- The center defect is bounded in terms of the spacing alone. -/
lemma narrow_band (r i a : ℕ) (ha : 0 < a) (hr : 24 ≤ r)
    (h : 2*(i+a+a) ≤ r) (ap : 2*r.choose (i+a) = r.choose i + r.choose (i+a+a)) :
    let t : ℤ := (r:ℤ)-2*((i:ℤ)+a)
    2-4*(a:ℤ)^2 ≤ t^2-r ∧ t^2-r ≤ 2+256*(a:ℤ)^2 := by
  intro t
  let j := i+a
  let f := fun u => (r.choose u : ℤ)
  let D := fun u => f (u-1) + f (u+1) - 2*f u
  have base : 2*f (i+a) = f i + f (i+a+a) := by unfold f; exact_mod_cast ap
  have tpos : 0 ≤ t := by omega
  have rpos : (0:ℤ) < r := by omega
  have pair (s : ℕ) (hs : s < a) :
      ∃ U V : ℤ, 0 < U ∧ 0 < V ∧ 0 ≤ U-V ∧ (r:ℤ)*(U-V) ≤ 8*s*t*U ∧
        ((r:ℤ)+1)*(r+2)*(D (j+s) + D (j-s)) =
          (t^2-r-2+4*s^2)*(U+V) - 4*s*t*(U-V) := by
    have hj : 2*(j+s) ≤ r := by omega
    have ht : t = (r:ℤ)-2*j := by omega
    rw [ht]
    obtain ⟨hn,hb⟩ := weight_diff r j s (by omega) hj
    refine ⟨_,_,?_,?_,hn,hb,pair_formula r j s (by omega) hj⟩
    · exact_mod_cast Nat.choose_pos (by omega : j+1+s ≤ r+2)
    · exact_mod_cast Nat.choose_pos (by omega : j+1-s ≤ r+2)
  have w : 0 < ((r:ℤ)+1)*(r+2) := by positivity
  constructor
  · obtain ⟨s,hs,e⟩ := paired_slope (fun u => -f u) i a ha (by linarith only [base])
    have nonneg : 0 ≤ D (j+s) + D (j-s) := by
      unfold D j
      linarith only [e]
    obtain ⟨U,V,hu,hv,hn,_,eq⟩ := pair s hs
    have sum := mul_nonneg w.le nonneg
    rw [eq] at sum
    have aux : 0 ≤ (t^2-r-2+4*s^2)*(U+V) :=
      le_trans (show 0 ≤ 4*(s:ℤ)*t*(U-V) from mul_nonneg (by positivity) hn)
        (sub_nonneg.mp sum)
    have lo := nonneg_of_mul_nonneg_left aux (add_pos hu hv)
    have le : (s:ℤ)^2 ≤ (a:ℤ)^2 := by gcongr
    linarith only [lo, le]
  by_cases small : t < 4*a
  · have le : t^2 ≤ (4*(a:ℤ))^2 := by gcongr
    nlinarith only [le, rpos, sq_nonneg (a:ℤ)]
  have cap := (center_bound r i a ha h ap).1
  have hh : t-2*a = ((r-2*(i+a+a):ℕ):ℤ) := by omega
  have cap' : (t-2*a)^2 ≤ (r:ℤ)+2 := by rw [hh]; exact_mod_cast cap
  have size : t^2 ≤ 8*r := by
    have lt : t^2 ≤ (2*(t-2*a))^2 := by gcongr; omega
    have big : (24:ℤ) ≤ r := by omega
    linarith only [lt, cap', big]
  obtain ⟨s,hs,e⟩ := paired_slope f i a ha base
  obtain ⟨U,V,hu,hv,_,diff,eq⟩ := pair s hs
  apply pair_upper _ _ (s:ℤ) _ U V rpos (by omega) (by omega) tpos hu hv size diff
  rw [← eq]
  exact mul_nonpos_of_nonneg_of_nonpos w.le e


lemma band_proved : H1 := narrow_band

lemma divisor_proved : H2 := reflected_exact

lemma recover_root (t : ℤ) (ht : 0 ≤ t) :
    ((t^2+t).toNat.sqrt : ℤ) = t := by
  lift t to ℕ using ht
  rw [show (((t:ℤ)^2+t).toNat) = t^2+t by norm_cast]
  rw [Nat.sqrt_add_eq' t (by omega)]

/-- Quantitative finiteness without having to enumerate the divisors. -/
lemma row_bound (r i a : ℕ) (ha : 3 ≤ a) (hr : 24 ≤ r)
    (h : 2*(i+a+a) ≤ r) (ap : 2*r.choose (i+a) = r.choose i + r.choose (i+a+a)) :
    r < (550*a^2)^(a+a) := by
  let t : ℤ := (r:ℤ)-2*((i:ℤ)+a)
  obtain ⟨lo,hi⟩ := narrow_band r i a (by omega) hr h ap
  obtain ⟨u,hu,_,_,P⟩ := reflected_exact r t a ha (cross_ap r i a (by omega) h ap)
  let c := t^2-r
  let Z := ∏ v ∈ range (a+a), 2*(((v:ℤ)+1-a-u)*((v:ℤ)+1-a-u+1) - (c-2*u))
  obtain ⟨ne,dvd,lim⟩ := P
  have hZ : ((r:ℤ)+t+2*u).natAbs ≤ Z.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natAbs_dvd_natAbs.mpr dvd)
  have lt : (r:ℤ) < |Z| := by
    rw [← Int.natCast_natAbs]
    omega
  have size : |c| ≤ 2+256*(a:ℤ)^2 := by
    rw [abs_le]
    unfold c t
    constructor
    · linarith only [lo,sq_nonneg (a:ℤ)]
    · exact hi
  have big : (3:ℤ) ≤ a := by omega
  have cmp : 2*((2*(a:ℤ)+5)^2 + 6 + |c|) ≤ 550*(a:ℤ)^2 := by
    nlinarith only [size, big, mul_nonneg (sub_nonneg.mpr big) (show 0 ≤ (a:ℤ)+3 by omega)]
  have res : (r:ℤ) < (550*(a:ℤ)^2)^(a+a) :=
    lt.trans_le (lim.trans (pow_le_pow_left₀ (by positivity) cmp _))
  exact_mod_cast res

lemma classify (band : H1) (divisor : H2) (test : H3) (r i a : ℕ)
    (ha : 3 ≤ a) (he : Even a) (hr : 24 ≤ r) (h : 2*(i+a+a) ≤ r)
    (ap : 2*r.choose (i+a) = r.choose i + r.choose (i+a+a)) :
    IsSquare (r+2) ∨ IsSquare (r+4) := by
  let t : ℤ := (r:ℤ)-2*((i:ℤ)+a)
  let c := t^2-r
  have tc : t^2-c = (r:ℤ) := by unfold c; ring
  have pos : 0 ≤ t := by omega
  have eq := cross_ap r i a (by omega) h ap
  have mem : c ∈ Icc (2-4*(a:ℤ)^2) (2+256*(a:ℤ)^2) :=
    mem_Icc.mpr (band r i a (by omega) hr h ap)
  obtain ⟨u,lo,hi,res,ne,dvd,_⟩ := divisor r t a ha eq
  let d := ((r:ℤ)+t+2*u).natAbs
  have hd : (d:ℤ) = (r:ℤ)+t+2*u := by unfold d; omega
  have ok := test a ha he c mem u (mem_Icc.mpr ⟨lo,hi⟩) res d
    (Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr dvd, Int.natAbs_ne_zero.mpr ne⟩)
  have arg : (d:ℤ)+c-2*u = t^2+t := by omega
  dsimp only at ok
  rw [arg, recover_root t pos, tc] at ok
  simpa using ok hd.symm (by omega) (by omega) (by omega)
    ⟨(i:ℤ)+a, by omega⟩ eq


lemma converse (orig : OMA.R_oeis_a062730_R1_H2_R1.H3) : H3 := by
  intro a ha he c _ u _ _ P d _ t r _ hr low high parity eq
  obtain ⟨w, hw⟩ := parity
  let i := (w-a).toNat
  have row : (r.toNat:ℤ) = r := by omega
  have ht : (r.toNat:ℤ)-2*((i:ℤ)+a) = t := by omega
  have pos : 2*(i+a+a) ≤ r.toNat := by omega
  apply originals orig r.toNat i a ha he (by omega) pos
  apply cross_back _ _ _ (by omega) pos
  dsimp only
  rw [ht,row]
  exact eq

lemma forward (hb : H1) (hd : H2) (test : H3) : OMA.R_oeis_a062730_R1_H2_R1.H3 := by
  intro a x m ha he ha3 hm hx parity _ r k j i check
  obtain ⟨v,hv⟩ := parity
  have hij : i < j := by omega
  have hjk : j < k := by omega
  have hk : 2*k ≤ r := by omega
  have h1 := OMA.R_oeis_a062730_R1_H2_R1.left_strict r i j hij (by omega)
  have h2 := OMA.R_oeis_a062730_R1_H2_R1.left_strict r j k hjk hk
  have ap : 2*r.choose j = r.choose i + r.choose k := by
    apply (OMA.R_oeis_a062730_R1_H2_R1.local_test r i j k hij hjk hk h1 h2).mpr
    rwa [show k-i = a+a by omega, show j-i = a by omega, show k-j = a by omega]
  have e := classify hb hd test r i a ha3 he (by omega) (by omega)
    (by rwa [show i+a+a = k by omega, show i+a = j by omega])
  rwa [show m-1 = r+2 by omega, show m+1 = r+4 by omega]

/-- For the equal gaps in the assigned step the finite test is exact. -/
lemma criterion_iff : H3 ↔ OMA.R_oeis_a062730_R1_H2_R1.H3 :=
  ⟨forward band_proved divisor_proved, converse⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a062730_R1_H2_R1.H3 := forward

end OMA.R_oeis_a062730_R1_H2_R1_H3_R1

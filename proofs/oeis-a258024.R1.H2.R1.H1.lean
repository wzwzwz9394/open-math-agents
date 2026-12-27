import OMAReductions.R_oeis_a258024_R1_H2_R1
import Mathlib

/-!
# Stabilization of the floor-tangent map from 0 through 300

Credit: @ddanila. Source: https://oeis.org/A258024.
The formalization of the sequence is due to Sudharsan Rajendiran.

We prove the stronger fact that every one of these orbits has reached
0 or 1 and stays there by its eighth step. In particular any recurrence
along such an orbit must already be a fixed point.

To certify the floor table, start at n/2^32, bound sine and cosine
there, and double 32 times. Each step stays within a single branch of
the rational doubling map. Endpoints are rounded outwards in units of
2^(-110). Strict floor bounds at positive arguments also determine the
floors at negative arguments, by oddness of the tangent. The kernel
checks every bound and that all intermediate lookups are in range.
-/

open OMA.S_oeis_a258024
namespace OrbitTan

/-- An interval contained in one branch of the tangent doubling map. -/
def Safe (x y : ℝ) : Prop :=
  (-1 < x ∧ y < 1) ∨ 1 < x ∨ y < -1

noncomputable def dbl (x : ℝ) : ℝ := 2*x/(1-x^2)

theorem Safe.sub {l u x y : ℝ} (h : Safe l u) (a : l ≤ x) (b : y ≤ u) : Safe x y := by
  rcases h with ⟨hl,hu⟩|hl|hu
  · exact .inl ⟨hl.trans_le a, b.trans_lt hu⟩
  · exact .inr (.inl (hl.trans_le a))
  · exact .inr (.inr (b.trans_lt hu))

theorem Safe.nonzero {x : ℝ} (h : Safe x x) : 1 - x^2 ≠ 0 := by
  rcases h with ⟨hx,hy⟩|hx|hy
  · nlinarith
  · nlinarith
  · nlinarith

theorem dbl_mono {x y : ℝ} (h : Safe x y) (hle : x ≤ y) : dbl x ≤ dbl y := by
  have cmp (hp : 0 ≤ 1 + x*y) : 2*x*(1-y^2) ≤ 2*y*(1-x^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hp]
  unfold dbl
  rcases h with ⟨hl,hu⟩|hl|hu
  · have hx : 0 < 1-x^2 := by nlinarith
    have hy : 0 < 1-y^2 := by nlinarith
    exact (div_le_div_iff₀ hx hy).mpr (cmp (by nlinarith [sq_nonneg (x+y)]))
  · have hx : 0 < -(1-x^2) := by nlinarith
    have hy : 0 < -(1-y^2) := by nlinarith
    rw [← neg_div_neg_eq (2*x), ← neg_div_neg_eq (2*y)]
    exact (div_le_div_iff₀ hx hy).mpr (by simpa only [neg_mul_neg] using cmp (by nlinarith))
  · have hx : 0 < -(1-x^2) := by nlinarith
    have hy : 0 < -(1-y^2) := by nlinarith
    rw [← neg_div_neg_eq (2*x), ← neg_div_neg_eq (2*y)]
    exact (div_le_div_iff₀ hx hy).mpr (by simpa only [neg_mul_neg] using cmp (by nlinarith))

def Q : ℤ := 2^110
noncomputable def val (z : ℤ) := (z : ℝ) / (Q : ℝ)

theorem qpos : 0 < (Q : ℝ) := by norm_num [Q]

def flo (a b : ℤ) := if 0 < b then a / b else (-a) / (-b)

theorem floor_div_pos (a b : ℤ) (h : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a:ℝ) / b ∧ (a:ℝ) / b < ((a / b : ℤ) : ℝ) + 1 := by
  have hb : (0:ℝ) < b := by exact_mod_cast h
  rw [le_div_iff₀ hb, div_lt_iff₀ hb]
  exact_mod_cast And.intro (Int.ediv_mul_le a h.ne') (Int.lt_ediv_add_one_mul_self a h)

theorem floor_div (a b : ℤ) (h : b ≠ 0) :
    (flo a b : ℝ) ≤ (a:ℝ) / b ∧ (a:ℝ) / b < (flo a b : ℝ) + 1 := by
  unfold flo
  split
  · exact floor_div_pos _ _ (by assumption)
  · simpa only [Int.cast_neg,neg_div_neg_eq] using floor_div_pos (-a) (-b) (by omega)

def roundD (z : ℤ) : ℤ := flo (2*z*Q^2) (Q^2-z^2)

theorem roundD_spec (z : ℤ) (h : Safe (val z) (val z)) :
    val (roundD z) ≤ dbl (val z) ∧ dbl (val z) ≤ val (roundD z + 1) := by
  have hq := qpos
  have hn := h.nonzero
  unfold val at hn
  have hne : (Q:ℝ)^2 - (z:ℝ)^2 ≠ 0 := by
    intro hz
    apply hn
    rw [div_pow, ← sub_eq_zero.mp hz, div_self (by positivity), sub_self]
  have hz : Q^2-z^2 ≠ 0 := by exact_mod_cast hne
  have hs : (Q:ℝ) * dbl (val z) = ((2*z*Q^2:ℤ):ℝ) / ((Q^2-z^2:ℤ):ℝ) := by
    push_cast
    unfold dbl val
    field_simp
  unfold val at hs
  unfold val roundD
  rw [le_div_iff₀ hq, div_le_iff₀ hq, Int.cast_add, Int.cast_one]
  rw [mul_comm _ (Q:ℝ), hs]
  exact ⟨(floor_div _ _ hz).1, (floor_div _ _ hz).2.le⟩

/-- Start with a radian argument smaller than 2⁻²³. Taylor bounds
for sine and cosine suffice to control its tangent to within 2⁻⁶⁶. -/
theorem small_tan {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1/2^23) :
    x - 1/2^66 ≤ Real.tan x ∧ Real.tan x ≤ x + 1/2^66 := by
  have hx : |x| ≤ 1 := by rw [abs_of_nonneg a]; linarith
  have hs := Real.sin_bound hx
  have hc := Real.cos_bound hx
  rw [abs_of_nonneg a, abs_le] at hs hc
  have hp (n : ℕ) : x ^ n ≤ ((1:ℝ)/2^23)^n := pow_le_pow_left₀ a b n
  have hca : 1 - 1/2^46 ≤ Real.cos x := by linarith [hc.1, hp 2, hp 4]
  have hcb : Real.cos x ≤ 1 := Real.cos_le_one x
  have hcp : 0 < Real.cos x := by linarith
  have hsa : x - 1/2^69 ≤ Real.sin x := by linarith [hs.1, hp 3, hp 5]
  have hsb : Real.sin x ≤ x + 1/2^69 := by
    linarith [hs.2, hp 5, pow_nonneg a 3]
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcp, div_le_iff₀ hcp]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hcb a]
  · linarith [mul_le_mul_of_nonneg_left hca a]

def startLo (n : ℕ) : ℤ := n * (2:ℤ)^78 - 2^44
def startHi (n : ℕ) : ℤ := n * (2:ℤ)^78 + 2^44

theorem starting {n : ℕ} (h : n ≤ 300) :
    val (startLo n) ≤ Real.tan (n / 2^32) ∧ Real.tan (n / 2^32) ≤ val (startHi n) := by
  have hn : (n:ℝ) ≤ 300 := by exact_mod_cast h
  have H := small_tan (x := n / 2^32) (by positivity) (by linarith)
  unfold val startLo startHi Q
  push_cast
  constructor <;> linarith [H.1, H.2]

def safeI (l u : ℤ) := decide ((-Q < l ∧ u < Q) ∨ Q < l ∨ u < -Q)

theorem safe_spec {l u : ℤ} (h : safeI l u = true) : Safe (val l) (val u) := by
  unfold Safe val
  rcases of_decide_eq_true h with ⟨hl,hu⟩|hl|hu
  · left
    rw [lt_div_iff₀ qpos, div_lt_iff₀ qpos, neg_one_mul, one_mul]
    exact_mod_cast And.intro hl hu
  · right; left
    rw [lt_div_iff₀ qpos, one_mul]
    exact_mod_cast hl
  · right; right
    rw [div_lt_iff₀ qpos, neg_one_mul]
    exact_mod_cast hu

theorem bound_next {l u : ℤ} {x : ℝ} (h : safeI l u = true)
    (a : val l ≤ Real.tan x) (b : Real.tan x ≤ val u) :
    val (roundD l) ≤ Real.tan (2*x) ∧ Real.tan (2*x) ≤ val (roundD u + 1) := by
  rw [Real.tan_two_mul]
  have p := safe_spec h
  have lu := a.trans b
  exact ⟨(roundD_spec _ (p.sub le_rfl lu)).1.trans (dbl_mono (p.sub le_rfl b) a),
    (dbl_mono (p.sub a le_rfl) b).trans (roundD_spec _ (p.sub lu le_rfl)).2⟩

/-- Check each doubling stays in one branch. At the end check
strict floor bounds, so that the negative argument is covered too. -/
def valid (v : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, l, u => decide (v*Q < l ∧ u < (v+1)*Q)
  | j+1, l, u => safeI l u && valid v j (roundD l) (roundD u + 1)

theorem valid_spec {v l u : ℤ} {j : ℕ} {x : ℝ} (h : valid v j l u = true)
    (a : val l ≤ Real.tan x) (b : Real.tan x ≤ val u) :
    (v:ℝ) < Real.tan (2^j*x) ∧ Real.tan (2^j*x) < v+1 := by
  induction j generalizing l u x with
  | zero =>
    rw [pow_zero, one_mul]
    rw [valid,decide_eq_true_eq] at h
    refine ⟨lt_of_lt_of_le ?_ a, lt_of_le_of_lt b ?_⟩
    · rw [val, lt_div_iff₀ qpos]
      exact_mod_cast h.1
    · rw [val, div_lt_iff₀ qpos]
      exact_mod_cast h.2
  | succ j ih =>
    rw [valid,Bool.and_eq_true] at h
    have H := bound_next h.1 a b
    rw [pow_succ, mul_assoc]
    exact ih h.2 H.1 H.2

def checks (n : ℕ) (v : ℤ) : Bool := valid v 32 (startLo n) (startHi n)

theorem checks_spec {n : ℕ} {v : ℤ} (hn : n ≤ 300) (h : checks n v = true) :
    g n = v ∧ g (-(n:ℤ)) = -v-1 := by
  have H := starting hn
  have b := valid_spec h H.1 H.2
  rw [show (2:ℝ)^32 * (n / 2^32) = n by field_simp] at b
  simp only [g,Int.cast_natCast,Int.cast_neg,Real.tan_neg,Int.floor_eq_iff,Int.cast_sub,
    Int.cast_one]
  constructor
  · exact ⟨b.1.le, b.2⟩
  · constructor <;> linarith [b.1,b.2]

def table : List ℤ :=
  [0, 1, -3, -1, 1, -4, -1, 0, -7, -1, 0, -226, -1, 0, 7, -1, 0, 3, -2,
    0, 2, -2, 0, 1, -3, -1, 1, -4, -1, 0, -7, -1, 0, -76, -1, 0, 7, -1,
    0, 3, -2, 0, 2, -2, 0, 1, -3, -1, 1, -4, -1, 0, -7, -1, 0, -46, -1,
    0, 8, -1, 0, 3, -2, 0, 2, -2, 0, 1, -3, -1, 1, -4, -1, 0, -6, -1,
    0, -33, -1, 0, 9, -1, 0, 3, -2, 0, 2, -2, 0, 1, -2, -1, 1, -3, -1,
    0, -6, -1, 0, -26, -1, 0, 9, -1, 0, 4, -2, 0, 2, -2, 0, 1, -2, -1,
    1, -3, -1, 0, -6, -1, 0, -21, -1, 0, 10, -1, 0, 4, -2, 0, 2, -2, 0,
    1, -2, -1, 1, -3, -1, 0, -5, -1, 0, -18, -1, 0, 11, -1, 0, 4, -2, 0,
    2, -2, 0, 1, -2, -1, 1, -3, -1, 0, -5, -1, 0, -16, -1, 0, 13, -1, 0,
    4, -2, 0, 2, -2, 0, 1, -2, -1, 1, -3, -1, 1, -5, -1, 0, -14, -1, 0,
    15, -1, 0, 4, -1, 0, 2, -2, 0, 1, -2, -1, 1, -3, -1, 1, -5, -1, 0,
    -12, -1, 0, 17, -1, 0, 4, -1, 0, 2, -2, 0, 1, -2, -1, 1, -3, -1, 1,
    -5, -1, 0, -11, -1, 0, 20, -1, 0, 5, -1, 0, 2, -2, 0, 1, -2, -1, 1,
    -3, -1, 1, -5, -1, 0, -10, -1, 0, 25, -1, 0, 5, -1, 0, 2, -2, 0, 1,
    -2, -1, 1, -3, -1, 1, -4, -1, 0, -10, -1, 0, 32, -1, 0, 5, -1, 0, 3,
    -2, 0, 2, -2, -1, 1, -3, -1, 1, -4, -1, 0, -9, -1, 0, 45]

def lookup (i : ℕ) : ℤ := table.getD i 0

def walk (z : ℤ) := if 0 ≤ z then lookup z.natAbs else -(lookup z.natAbs) - 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem table_ok : ∀ i : Fin 300, checks (i.val+1) (lookup (i.val+1)) = true := by
  decide +kernel

theorem agrees {z : ℤ} (hz : z.natAbs ≤ 300) : g z = walk z := by
  by_cases h : z = 0
  · subst z
    have e : walk 0 = 0 := by decide +kernel
    rw [e]
    simp [g]
  have h₁ : z.natAbs - 1 < 300 := by omega
  have H := table_ok ⟨z.natAbs - 1,h₁⟩
  change checks (z.natAbs - 1 + 1) (lookup (z.natAbs - 1 + 1)) = true at H
  rw [show z.natAbs - 1 + 1 = z.natAbs by omega] at H
  have w := checks_spec hz H
  unfold walk
  split
  · exact (congrArg g (show z = (z.natAbs:ℤ) by omega)).trans w.1
  · exact (congrArg g (show z = -(z.natAbs:ℤ) by omega)).trans w.2

def runOK : ℕ → ℤ → Bool
  | 0, z => (z == 0 || z == 1) && (walk z == z)
  | j+1, z => (z.natAbs ≤ 300 : Bool) && runOK j (walk z)

theorem run_spec {z : ℤ} {j : ℕ} (h : runOK j z = true) :
    (g^[j] z = 0 ∨ g^[j] z = 1) ∧ g (g^[j] z) = g^[j] z := by
  induction j generalizing z with
  | zero =>
    simp only [runOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨h.1, (agrees (z := z) (by rcases h.1 with h|h <;> omega)).trans h.2⟩
  | succ j ih =>
    rw [runOK,Bool.and_eq_true] at h
    rw [Function.iterate_succ_apply, agrees (of_decide_eq_true h.1)]
    exact ih h.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem run_ok : ∀ i : Fin 301, runOK 8 (i.val:ℤ) = true := by decide +kernel

/-- All 301 trajectories have stabilized at 0 or 1 by the eighth iterate. -/
theorem ends {n : ℕ} (hn : n ≤ 300) :
    (g^[8] (n:ℤ) = 0 ∨ g^[8] (n:ℤ) = 1) ∧
    g (g^[8] (n:ℤ)) = g^[8] (n:ℤ) :=
  run_spec (run_ok ⟨n,by omega⟩)

theorem periodic_fixed {n i p : ℕ} (hn : n ≤ 300) (hp : 1 < p)
    (h : g^[i+p] (n : ℤ) = g^[i] (n : ℤ)) :
    g (g^[i] (n : ℤ)) = g^[i] (n : ℤ) := by
  rw [add_comm, Function.iterate_add_apply] at h
  have h8 : g^[8*p+i] (n : ℤ) = g^[i] (n : ℤ) := by
    rw [Function.iterate_add_apply, Nat.mul_comm, Function.iterate_mul]
    exact Function.iterate_fixed h _
  have he := (ends hn).2
  have hlarge : g^[8*p+i] (n : ℤ) = g^[8] (n : ℤ) := by
    conv_lhs => rw [show 8*p+i = 8*p+i-8+8 by omega, Function.iterate_add_apply]
    exact Function.iterate_fixed he _
  rw [← h8, hlarge]
  exact he

end OrbitTan

theorem OMA.solution : OMA.R_oeis_a258024_R1_H2_R1.H1 := by
  intro n i period hn hp hper hne
  exact (hne (OrbitTan.periodic_fixed hn hp hper)).elim

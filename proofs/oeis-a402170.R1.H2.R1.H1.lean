import OMAReductions.R_oeis_a402170_R1_H2_R1

-- Step oeis-a402170.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a402170.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ S : ℕ → ℕ → ℕ, IsSumArray S → ∀ n : ℕ, 6 ≤ n →   ∀ v : ℕ, 0 < v → ∃ M : ℚ, ∀ T : ℕ,   let I := Icc 1 T   let U := I.filter fun k : ℕ => ∃ j ∈ Ico (1 : ℕ) k, v < S n j ∧ v + S 2 j = S 2 k + S n j   let g := fun k : ℕ =>     let f := 61 + 31 * (((S 3 k - 1 : ℕ) : ℚ) / k)^2     (if ∀ j ∈ range k, S 2 j ≤ S 2 k then f else min 137 f) / (k : ℚ)   let r := fun j : ℕ => if v < S n j ∧ S n j + 1 < S 3 j + v then     (61 + 31 * (((S 3 j + v - S n j - 1 : ℕ) : ℚ) / j)^2) / (j : ℚ) else 0   6 * (∑ k ∈ I, 1 / (k : ℚ)) + (∑ k ∈ U, 137 / (k : ℚ)) + (∑ j ∈ I, r j) ≤     (∑ k ∈ I, g k) + M

/-!
# Harmonic separation of the first two possible donor rows

We prove the full scalar estimate with M = 1820. The main estimate
`uniform402` works already at n ≥ 2, without any hypotheses on earlier
rows beyond the greedy rule. H2 and H3 are separate questions.

At a source j put x = (S 3 j - 1)/j and y = (S n j - v)/j for a positive
drop. The Beatty swap bounds each row-two hit by 685/(13-8y) in units
of 1/j, and forces a record at its source. The row-three term is
61 + 31(x-y)^2 when y < x. We pay for both with the prescribed potential
and reciprocal costs of four injective lists. The coefficients 21, 43,
29 and 3 add to 96, leaving 6 out of the pointwise charge of 102.
Zero displacement occurs at most once and costs at most 500.

The extra ingredient is a signed adjustment `fee`. On low columns k every
integer above 2k skipped by the greedy rule for row three must occur in
one of three lists. Weight their lengths by 1/k - 1/(k+1), then count
the same pairs from the earlier column. At most two of any five columns
are low. This gives a factor of 2/5 and explains the coefficients 66
and 165. Summing the endpoint errors costs at most 1320. The polynomial
certificates below implement the remaining pointwise comparison in ℚ.

Statement by @mradon1337, R1 lemmas by @masmt555, Beatty argument from
@mariebks's R2, and harmonic separation target by @JinhyeokYun.
Proof developed and checked with Codex (gpt-6.3-astra).
-/

open Finset OMA.S_oeis_a402170 OMA.R_oeis_a402170_R1
open scoped Classical
namespace OMA.Harmonic402

/-! Beatty geometry. An index is low exactly when it is not a record in row two. -/

def Low (S : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
  ¬ ∀ j ∈ range k, S 2 j ≤ S 2 k

structure Geometry (S : ℕ → ℕ → ℕ) : Prop where
  inv : ∀ {j k d : ℕ}, j < k → 0 < d → S 2 j = S 2 k+d →
    ¬ Low S j ∧ d ≤ j ∧ 5*d + 13*(j-d) ≤ 5*k
  gap : ∀ {j k : ℕ}, 0 < j → j < k → Low S k →
    S 2 k + j ≤ S 2 j + k ∧ (¬ Low S j → S 2 k + 3*j ≤ S 2 j + 2*k)
  spaced : ∀ {a b c : ℕ}, Low S a → Low S b → Low S c → a < b → b < c → a+5 ≤ c

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a402170.R2.lean (via LTS Wiki)
-- The derivation of the swap formula and the inversion bound below is adapted
-- from @mariebks's R2, based on arXiv:2503.19696. We also need the source
-- record, both slope comparisons, and a three-index spacing conclusion.
set_option maxHeartbeats 3000000 in
theorem geometry {S : ℕ → ℕ → ℕ} (h : IsSumArray S) : Geometry S := by
  let phi : ℝ := (1 + Real.sqrt 5) / 2
  let A (r : ℕ) : ℕ := ⌊phi * r⌋₊
  let B (r : ℕ) : ℕ := A r + r

  have phi_bounds : 8 < 5 * phi ∧ phi < 2 := by
    unfold phi
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have hn := Real.sqrt_nonneg 5
    constructor <;> nlinarith

  have phi_gt : 1 < phi := by linarith only [phi_bounds.1]
  have phi_pos : 0 < phi := by linarith only [phi_gt]

  have phi_sq : phi * phi = phi + 1 := by
    unfold phi
    linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

  have phi_mul (r : ℕ) : phi * (phi * r) = phi * r + r := by
    rw [← mul_assoc, phi_sq, add_mul, one_mul]

  -- If φr were an integer n, then φ(n-r) = r would give a smaller example.
  have phi_ne_nat (r : ℕ) : 0 < r → ∀ n : ℕ, phi * r ≠ n := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr n he
      have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
      have h₁ : r < n := by
        have : (r : ℝ) < n := by linarith only [he, mul_lt_mul_of_pos_right phi_gt hr']
        exact_mod_cast this
      have h₂ : n < 2 * r := by
        have : (n : ℝ) < 2 * r := by
          linarith only [he, mul_lt_mul_of_pos_right phi_bounds.2 hr']
        exact_mod_cast this
      apply ih (n - r) (by omega) (by omega) r
      rw [Nat.cast_sub h₁.le, ← he]
      linarith only [phi_mul r]

  have A_lower (r : ℕ) : (A r : ℝ) ≤ phi * r :=
    Nat.floor_le (mul_nonneg phi_pos.le (Nat.cast_nonneg r))

  have A_upper (r : ℕ) : phi * r < (A r : ℝ) + 1 :=
    Nat.lt_floor_add_one _

  have le_A (r : ℕ) : r ≤ A r := by
    apply Nat.le_floor
    simpa only [one_mul] using mul_le_mul_of_nonneg_right phi_gt.le (Nat.cast_nonneg r)

  have A_succ (r : ℕ) : A r + 1 ≤ A (r + 1) := by
    apply Nat.le_floor
    push_cast
    linarith only [A_lower r, phi_gt]

  have A_strictMono : StrictMono A :=
    strictMono_nat_of_lt_succ fun r => A_succ r

  have B_strictMono : StrictMono B := by
    intro r t h
    exact Nat.add_lt_add (A_strictMono h) h

  have A_growth {r t : ℕ} (h : r ≤ t) : 5 * (A t - A r + 1) ≥ 8 * (t - r) := by
    have ht : (r : ℝ) ≤ t := by exact_mod_cast h
    have hs := mul_le_mul_of_nonneg_right phi_bounds.1.le (sub_nonneg.mpr ht)
    have hu : 8 * (t : ℝ) + 5 * A r ≤ 5 * ((A t : ℝ) + 1) + 8 * r := by
      linarith only [hs, A_lower r, A_upper t]
    have hu' : 8 * t + 5 * A r ≤ 5 * (A t + 1) + 8 * r := by exact_mod_cast hu
    omega

  -- The fractional part of φr lies strictly between 0 and 1. Multiplication
  -- by φ-1 puts φA(r) in the interval (B(r)+1-φ, B(r)).
  have nested_bounds {r : ℕ} (hr : 0 < r) :
      (B r : ℝ) + 1 - phi < phi * A r ∧ phi * A r < (B r : ℝ) := by
    have hp : 0 < phi - 1 := sub_pos.mpr phi_gt
    have hl := (A_lower r).lt_of_ne (phi_ne_nat r hr (A r)).symm
    unfold B
    push_cast
    constructor
    · linarith only [phi_mul r, mul_lt_mul_of_pos_left (A_upper r) hp]
    · linarith only [phi_mul r, mul_lt_mul_of_pos_left hl hp]

  have A_A {r : ℕ} (hr : 0 < r) : A (A r) + 1 = B r := by
    obtain ⟨hl, hu⟩ := nested_bounds hr
    have h₁ : A (A r) < B r := by exact_mod_cast (A_lower (A r)).trans_lt hu
    have h₂ : B r < A (A r) + 2 := by
      have : (B r : ℝ) < (A (A r) : ℝ) + 2 := by
        linarith only [hl, phi_bounds.2, A_upper (A r)]
      exact_mod_cast this
    omega

  have A_ne_B {r t : ℕ} (_hr : 0 < r) (ht : 0 < t) : A r ≠ B t := by
    rcases le_or_gt r (A t) with h | h
    · have := A_strictMono.monotone h
      have he := A_A ht
      omega
    · have hm := A_strictMono.monotone (show A t + 1 ≤ r from h)
      have hs : B t + 1 ≤ A (A t + 1) := by
        apply Nat.le_floor
        push_cast
        linarith only [(nested_bounds ht).1]
      omega

  have B_floor (s : ℕ) : ⌊(phi + 1) * s⌋₊ = B s := by
    have h : 0 ≤ phi + 1 := by linarith only [phi_pos]
    apply (Nat.floor_eq_iff (mul_nonneg h (Nat.cast_nonneg s))).mpr
    unfold B
    push_cast
    constructor <;> linarith only [A_lower s, A_upper s]

  /- The first index r with φr > k either gives k directly or leaves
  the complementary index s = k + 1 - r to give k in the other sequence. -/
  have beatty_partition {k : ℕ} (hk : 0 < k) :
      (∃ r, 0 < r ∧ A r = k) ∨ (∃ r, 0 < r ∧ B r = k) := by
    let r := A k + 1 - k
    have hle := le_A k
    have hr : 0 < r := by dsimp [r]; omega
    have hrc : (r : ℝ) = (A k : ℝ) + 1 - k := by
      dsimp [r]
      rw [Nat.cast_sub (show k ≤ A k + 1 by omega), Nat.cast_add, Nat.cast_one]
    have hlo : (k : ℝ) < phi * r := by
      rw [hrc]
      linarith only [phi_mul k, mul_lt_mul_of_pos_left (A_upper k) phi_pos]
    have hne := phi_ne_nat r hr (k + 1)
    rw [Nat.cast_add, Nat.cast_one] at hne
    rcases lt_or_gt_of_ne hne with h | h
    · left
      refine ⟨r, hr, ?_⟩
      exact (Nat.floor_eq_iff (mul_nonneg phi_pos.le (Nat.cast_nonneg r))).mpr ⟨hlo.le, h⟩
    · right
      have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
      have hlt : A k < 2 * k := by
        exact_mod_cast (A_lower k).trans_lt (mul_lt_mul_of_pos_right phi_bounds.2 hk')
      let s := 2 * k - A k
      have hsc : (s : ℝ) = 2 * (k : ℝ) - A k := by
        dsimp [s]
        rw [Nat.cast_sub hlt.le]
        push_cast
        rfl
      refine ⟨s, Nat.sub_pos_of_lt hlt, ?_⟩
      rw [← B_floor]
      have hp : 0 ≤ phi + 1 := by linarith only [phi_pos]
      apply (Nat.floor_eq_iff (mul_nonneg hp (Nat.cast_nonneg s))).mpr
      rw [hsc]
      constructor
      · linarith only [phi_mul k, mul_le_mul_of_nonneg_left (A_lower k) hp]
      · rw [hrc] at h
        linarith only [phi_sq, phi_mul k, phi_mul (A k), mul_lt_mul_of_pos_left h phi_pos]

  have mono_gap {r t : ℕ} (h : r ≤ t) : A r + (t-r) ≤ A t := by
    induction t, h using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      have := A_succ t
      omega

  have back {r t : ℕ} (ht : 0 < t) (h : t+r ≤ A r) : B t < A r := by
    have lt : A t < r := by
      by_contra! ge
      have := mono_gap ge
      have eq := A_A ht
      unfold B at eq
      omega
    unfold B
    omega

  have bpos {r : ℕ} (h : 0 < r) : 0 < B r := by unfold B; omega
  have apos {r : ℕ} (h : 0 < r) : 0 < A r := lt_of_lt_of_le h (le_A _)

  let Formula (S : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
    (∀ r, 0 < r → A r = k → S 2 k = B r + 1) ∧
    (∀ r, 0 < r → B r = k → S 2 k = A r + 1)

  have choices {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {k : ℕ}
      (hk : 0 < k) (ih : ∀ j < k, Formula S j) :
      (∀ r, 0 < r → A r < k → S 2 k ≠ B r + 1 ∧ S 2 k ≠ k+r+1) ∧
      (∀ r, 0 < r → B r < k → S 2 k ≠ A r + 1 ∧ S 2 k + r ≠ k+1) := by
    constructor
    · intro r hr hl
      have e := (ih _ hl).1 r hr rfl
      have f := (h.2.2 2 k (by decide) hk).1.2 1 (by decide) _ hl
      rw [first h, first h] at f
      have g := (row_inj h (by decide : 1 ≤ 2)).ne hl.ne
      unfold B at *
      omega
    · intro r hr hl
      have e := (ih _ hl).2 r hr rfl
      have f := (h.2.2 2 k (by decide) hk).1.2 1 (by decide) _ hl
      rw [first h, first h] at f
      have g := (row_inj h (by decide : 1 ≤ 2)).ne hl.ne
      unfold B at *
      omega

  have upper {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {k x : ℕ}
      (hk : 0 < k) (ih : ∀ j < k, Formula S j) (hx : 0 < x) (hne : x ≠ k)
      (hA : ∀ t, 0 < t → A t < k → x ≠ B t ∧ x ≠ k+t)
      (hB : ∀ t, 0 < t → B t < k → x ≠ A t ∧ x+t ≠ k) : S 2 k ≤ x+1 := by
    apply (h.2.2 2 k (by decide) hk).2
    refine ⟨by omega,?_⟩
    intro i hi j hj
    have e : x+1 ≠ S 2 j ∧ x+1+j ≠ k+S 2 j := by
      by_cases hj0 : j=0
      · rw [hj0,h.1]; omega
      rcases beatty_partition (by omega : 0 < j) with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · have v := hA t ht hj
        rw [(ih _ hj).1 t ht rfl]
        unfold B at *
        omega
      · have v := hB t ht hj
        rw [(ih _ hj).2 t ht rfl]
        unfold B at *
        omega
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · rw [h.2.1,h.2.1]; omega
    · rw [first h,first h]; omega

  have formula {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (k : ℕ) : Formula S k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : 0 < k
      · have av := choices h hk ih
        have hp := pos h (n:=2) (k:=k)
        have diff := (row_inj h (by decide : 1 ≤ 2)).ne hk.ne
        rw [h.1] at diff
        have nd := (h.2.2 2 k (by decide) hk).1.2 1 (by decide) 0 hk
        rw [first h,first h,h.1] at nd
        constructor
        · intro r hr eq
          have le : S 2 k ≤ B r+1 := by
            refine upper h hk ih (bpos hr) (by unfold B; omega) ?_ ?_
            · intro t ht hl
              have lt : t < r := A_strictMono.lt_iff_lt.mp (by omega)
              have := B_strictMono lt
              unfold B at *
              omega
            · intro t ht hl
              unfold B at *
              omega
          have lo : r+1 ≤ S 2 k := by
            by_contra! c
            rcases beatty_partition (by omega : 0 < S 2 k-1) with ⟨t,ht,ha⟩ | ⟨t,ht,hb⟩
            · have lt := A_strictMono (by omega : A t < r)
              have notEq := A_ne_B hr ht
              have := A_A ht
              exact (av.2 t ht (by omega)).1 (by omega)
            · have l := le_A r
              exact (av.1 t ht (by unfold B at hb; omega)).1 (by omega)
          by_contra neq
          by_cases high : k+1 < S 2 k
          · let t := S 2 k-(k+1)
            have lt : t < r := by dsimp [t]; unfold B at le neq; omega
            exact (av.1 t (by dsimp [t]; omega) (by rw [← eq]; exact A_strictMono lt)).2
              (by dsimp [t]; omega)
          · let t := k+1-S 2 k
            have ht : 0 < t := by dsimp [t]; omega
            have lt := back ht (by dsimp [t]; omega : t+r ≤ A r)
            exact (av.2 t ht (by omega)).2 (by dsimp [t]; omega)
        · intro r hr eq
          have le : S 2 k ≤ A r+1 := by
            refine upper h hk ih (apos hr) (by unfold B at eq; omega) ?_ ?_
            · intro t ht _
              exact ⟨A_ne_B hr ht,by unfold B at eq; omega⟩
            · intro t ht hl
              have lt : t < r := B_strictMono.lt_iff_lt.mp (by omega)
              have := A_strictMono lt
              unfold B at *
              omega
          by_contra neq
          rcases beatty_partition (by omega : 0 < S 2 k-1) with ⟨t,ht,ha⟩ | ⟨t,ht,hb⟩
          · have lt : t < r := A_strictMono.lt_iff_lt.mp (by omega)
            exact (av.2 t ht (by rw [← eq]; exact B_strictMono lt)).1 (by omega)
          · exact (av.1 t ht (by unfold B at hb eq; omega)).1 (by omega)
      · constructor
        · intro r hr e
          have := apos hr
          omega
        · intro r hr e
          have := bpos hr
          omega

  have second {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {r : ℕ} (hr : 0 < r) :
      S 2 (A r) = B r+1 ∧ S 2 (B r) = A r+1 :=
    ⟨(formula h _).1 r hr rfl,(formula h _).2 r hr rfl⟩

  have high {r : ℕ} (hr : 0 < r) : ¬ Low S (A r) := by
    intro hh
    apply hh
    intro j hj
    simp only [mem_range] at hj
    rw [(second h hr).1]
    by_cases z : j = 0
    · rw [z,h.1]; omega
    rcases beatty_partition (by omega : 0 < j) with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · rw [(second h ht).1]
      have := B_strictMono (A_strictMono.lt_iff_lt.mp hj)
      omega
    · rw [(second h ht).2]
      unfold B at *
      omega
  have low {t : ℕ} (ht : 0 < t) : Low S (B t) := by
    intro hh
    have he := hh (A t) (mem_range.mpr (by unfold B; omega))
    rw [(second h ht).1, (second h ht).2] at he
    unfold B at he
    omega
  have witness {k : ℕ} (hk : Low S k) : ∃ r, 0 < r ∧ k = B r := by
    have hp : 0 < k := by
      by_contra! h0
      apply hk
      simp [show k = 0 by omega]
    rcases beatty_partition hp with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩
    · exact (high hr hk).elim
    · exact ⟨r,hr,rfl⟩
  constructor
  · intro j k d hjk hd he
    have hj : 0 < j := by
      by_contra! c
      rw [show j=0 by omega,h.1] at he
      have := pos h (n:=2) (k:=k)
      omega
    rcases beatty_partition hj with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩ <;>
      rcases beatty_partition (by omega : 0 < k) with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · have lt := B_strictMono (A_strictMono.lt_iff_lt.mp hjk)
      rw [(second h hr).1,(second h ht).1] at he
      omega
    · refine ⟨high hr, ?_⟩
      rw [(second h hr).1,(second h ht).2] at he
      have fib := A_A ht
      have le := A_strictMono.le_iff_le.mp (by omega : A r ≤ A (A t))
      have g := A_growth le
      unfold B at he
      omega
    · rw [(second h hr).2,(second h ht).1] at he
      unfold B at *
      omega
    · have lt := A_strictMono (B_strictMono.lt_iff_lt.mp hjk)
      rw [(second h hr).2,(second h ht).2] at he
      omega
  · intro j k hj hjk hk
    obtain ⟨t,ht,rfl⟩ := witness hk
    rw [(second h ht).2]
    rcases beatty_partition hj with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩
    · rw [(second h hr).1]
      have fib := A_A ht
      have le := A_strictMono.le_iff_le.mp (by omega : A r ≤ A (A t))
      have hg := A_growth le
      have hmono := A_strictMono.monotone le
      unfold B at *
      constructor
      · omega
      · intro _; omega
    · rw [(second h hr).2]
      have := B_strictMono.lt_iff_lt.mp hjk
      have hl := low hr
      unfold B at *
      constructor
      · omega
      · exact fun hn => (hn hl).elim
  · intro a b c ha hb hc hab hbc
    obtain ⟨r,_,rfl⟩ := witness ha
    obtain ⟨s,_,rfl⟩ := witness hb
    obtain ⟨t,_,rfl⟩ := witness hc
    have hrs := B_strictMono.lt_iff_lt.mp hab
    have hst := B_strictMono.lt_iff_lt.mp hbc
    have hg := A_growth (show r ≤ t by omega)
    unfold B
    omega

/-! Rational certificates for the source prices. No approximations are used. -/

theorem quad402 {a b c : ℚ} (hc : 0 < c) (hd : b^2 ≤ 4*a*c) (t : ℚ) :
    0 ≤ a + b*t + c*t^2 := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*c by positivity)
  linarith only [sq_nonneg (b+2*c*t),hd]

theorem box402 (a b c d e f s u t : ℚ) (ht : t ≤ u) (hf : f ≤ 0)
    (hs : 0 < s) (he : 0 < e+f*u)
    (h₁ : b^2 ≤ 4*a*s) (h₂ : d^2 ≤ 4*(c-s)*(e+f*u)) :
    0 ≤ a + b*t + c*t^2 + d*t^3 + e*t^4 + f*t^5 := by
  have h := quad402 hs h₁ t
  have g := mul_nonneg (sq_nonneg t) (quad402 he h₂ t)
  have k := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hf (sub_nonpos.mpr ht))
    (sq_nonneg (t^2))
  linarith only [h,g,k]

def priceY (y : ℚ) : ℚ := 43/y + 29/(1-y) - 685/(13-8*y)

theorem small402 {y : ℚ} (hy : 0 < y) (hy' : y < 1) :
    102 + 31*y^2 ≤ priceY y + (137*y-75*y^2) := by
  have h := box402 (16421/3125) (-3622/125) (23401/25) (-151) 778 (-848)
    100 (2/5) (y-3/5) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have e : 0 < 1-y := by linarith
  have b : 0 < 13-8*y := by linarith
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < y*(1-y)*(13-8*y) by positivity)
  unfold priceY
  have b' : 13-y*8 ≠ 0 := by linarith
  convert! h using 1
  field_simp [b', b.ne']
  ring

theorem large402 {y : ℚ} (hy : 0 < y) (hy' : y < 1) :
    102 + 31*y^2 ≤ priceY y + (-48 + 186*y - (124*y-67)^2/216) := by
  have h := box402 (12575647/2400000) (-2146901/108000) (3044743/2700)
    (-20005/9) (65069/27) (-22072/27) 100 (11/20) (y-9/20)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : 0 < 1-y := by linarith
  have b : 0 < 13-8*y := by linarith
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < y*(1-y)*(13-8*y) by positivity)
  unfold priceY
  have b' : 13-y*8 ≠ 0 := by linarith
  convert! h using 1
  field_simp [b', b.ne']
  ring

theorem low402 {y : ℚ} (hy : 0 < y) (hy' : y < 1) :
    221+31*y^2 ≤ 43/y + 29/(1-y) + 186*y := by
  have e : 0 < 1-y := by linarith
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < y*(1-y) by positivity)
  let t := y-2/5
  have q := quad402 (a:=1) (b:=-6) (c:=20) (by norm_num) (by norm_num) t
  have u : t ≤ 3/5 := by dsimp [t]; linarith
  have v : 0 ≤ (3/5-t)*t^2 := mul_nonneg (sub_nonneg.mpr u) (sq_nonneg t)
  have h : 0 ≤ 43-235*y+407*y^2-217*y^3+31*y^4 := by
    have z := sq_nonneg (t^2)
    have w := sq_nonneg (10*t+1/50)
    dsimp [t] at z v w q
    linarith only [z,v,w,q,sq_nonneg (y-2/5)]
  convert! h using 1
  field_simp
  ring

theorem firstBand402 {s : ℚ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    199 - 119*s + 31*s^2 ≤ 153/(2+s) + 132/(1+s) := by
  have h : 0 ≤ 19-74*s+96*s^2+26*s^3-31*s^4 := by
    have g := quad402 (a:=19) (b:=-74) (c:=91) (by norm_num) (by norm_num) s
    linarith only [g,mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg s),
      mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hs 3)]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < (2+s)*(1+s) by positivity)
  convert! h using 1
  field_simp
  ring

theorem secondBand402 {s : ℚ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    193 - 165*s + 31*(1/2+s)^2 ≤ 153/(2+s) + 132/(1+s) := by
  have h : 0 ≤ 31/2-197/4*s+557/4*s^2+41*s^3-31*s^4 := by
    have g := quad402 (a:=31/2) (b:=-197/4) (c:=557/4) (by norm_num) (by norm_num) s
    linarith only [g,mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hs 3),pow_nonneg hs 3]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < (2+s)*(1+s) by positivity)
  convert! h using 1
  field_simp
  ring

def pot (x : ℚ) : ℚ := 61+31*x^2

def upperCost (x : ℚ) : ℚ := 66*((x-2)/x + (x-2)/(x-1))

/-- A global minorant for the geometric mean, chosen tangent up to slack
near the worst small drop. -/
theorem geometric402 {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (hu : y < 1) :
    137*y-75*y^2 ≤ 21/x + 62*x*y := by
  have hc : y*(137-75*y)^2 ≤ 5208 := by
    have h := mul_nonneg (sq_nonneg (137-225*y)) (show 0 ≤ 548-225*y by linarith)
    linarith only [h]
  have hd : (-(137*y-75*y^2))^2 ≤ 4*21*(62*y) := by
    linarith only [mul_le_mul_of_nonneg_left hc hy.le]
  have h := quad402 (show 0 < 62*y by positivity) hd x
  rw [add_comm, ← sub_le_iff_le_add', le_div_iff₀ hx]
  linarith only [h]

theorem highNear402 {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (hu : y < 1) :
    pot (x-y) + 685/(13-8*y) ≤ pot x + 21/x - 102 + 43/y + 29/(1-y) := by
  have h := small402 hy hu
  unfold priceY at h
  unfold pot
  linarith only [h, geometric402 hx hy hu]

theorem highFar402 {x y : ℚ} (hl : 2 ≤ x) (hh : x ≤ 3) (hy : 0 < y) (hu : y < 1) :
    pot (x-y) + 685/(13-8*y) ≤ pot x + 21/x - 102 - upperCost x + 43/y + 29/(1-y) := by
  have hx : 0 < x := by linarith
  have hx' : 0 < x-1 := by linarith
  have hc := pow_nonneg (sub_nonneg.mpr hh) 3
  have h₀ : 51 + 17*(3-x) + 17/3*(3-x)^2 ≤ 153/x := by
    rw [le_div_iff₀ hx]
    linarith only [hc]
  have h₁ : 33 + 33/2*(3-x) + 33/4*(3-x)^2 ≤ 66/(x-1) := by
    rw [le_div_iff₀ hx']
    linarith only [hc]
  have he : 21/x - upperCost x = 153/x + 66/(x-1) - 132 := by
    unfold upperCost
    field_simp
    ring
  have h := large402 hy hu
  unfold priceY at h
  unfold pot
  linarith only [he,h₀,h₁,h,sq_nonneg (3-x),sq_nonneg (54*(3-x)-(124*y-67))]

theorem topNear402 {x y : ℚ} (hy : 1 < y) (hxy : y ≤ x) :
    pot (x-y) ≤ pot x + 21/x - 102 + 43/y + 3/(y-1) := by
  have hx : 0 < x := by linarith
  have hp : 0 < y := by linarith
  have ht : 0 < y-1 := by linarith
  have h₀ : 21/y + 31*y^2 ≤ 21/x + 62*x*y - 31*y^2 := by
    have hh : 1 ≤ y^2 := by nlinarith
    have hr : 0 ≤ 62*x*y^2-21 := by
      have he : 1 ≤ x := by linarith
      linarith only [one_le_mul_of_one_le_of_one_le he hh]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) hr]
  have h₁ : 64*(2-y) ≤ 64/y := by
    rw [le_div_iff₀ hp]
    linarith only [sq_nonneg (y-1)]
  have h₂ : 13 - 16*(y-1) ≤ 3/(y-1) := by
    rw [le_div_iff₀ ht]
    linarith only [sq_nonneg (32*(y-1)-13)]
  have h₃ : 21/y + 43/y = 64/y := by rw [← add_div]; norm_num
  unfold pot
  linarith only [h₀,h₁,h₂,h₃,sq_nonneg (31*(y-1)-9)]

theorem topFar402 {x y : ℚ} (hl : 2 ≤ x) (hy : 1 < y) (hxy : y ≤ x) :
    pot (x-y) ≤ pot x + 21/x - 102 - upperCost x + 43/y + 3/(y-1) := by
  have hx : 0 < x := by linarith
  have hp : 0 < y := by linarith
  have ht : 0 < y-1 := by linarith
  have hx' : 0 < x-1 := by linarith
  have he : 21/x - upperCost x + 43/x = 196/x + 66/(x-1) - 132 := by
    unfold upperCost
    field_simp
    ring
  have h₀ : 155-31*x ≤ 196/x := by
    rw [le_div_iff₀ hx]
    linarith only [sq_nonneg (2*x-5)]
  have h₁ : 90-31*(x-1) ≤ 66/(x-1) := by
    rw [le_div_iff₀ hx']
    linarith only [sq_nonneg (31*(x-1)-45)]
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 43) hp hxy
  have h₃ := mul_nonneg ht.le (show 0 ≤ 2*x-y-1 by linarith)
  unfold pot
  linarith only [he,h₀,h₁,h₂,h₃,show (0:ℚ) ≤ 3/(y-1) by positivity]

def lowerCost (x : ℚ) : ℚ :=
  66*((x-2)/x + 2*((x-2)/(x-1))) - 165*(x-2)

theorem capped402 {x y : ℚ} (hl : 2 ≤ x) (hh : x ≤ 3) (hy : 0 < y) (hu : y < 1) :
    pot (x-y) ≤ 35 + 21/x - lowerCost x + 43/y + 29/(1-y) := by
  have hx : 0 < x := by linarith
  have hx' : 0 < x-1 := by linarith
  have h₀ : 17 ≤ 51/x := (le_div_iff₀ hx).mpr (by linarith)
  have h₁ : 90-31*(x-1) ≤ 66/(x-1) := by
    rw [le_div_iff₀ hx']
    linarith only [sq_nonneg (31*(x-1)-45)]
  have h : 0 ≤ -165+31*(x+3)+51/x+66/(x-1)-62*y := by linarith
  have he : 35+21/x-lowerCost x-pot (x-y)-(-221+186*y-31*y^2) =
      (3-x)*(-165+31*(x+3)+51/x+66/(x-1)-62*y) := by
    unfold lowerCost pot
    field_simp
    ring
  linarith only [he,mul_nonneg (sub_nonneg.mpr hh) h,low402 hy hu]

theorem lowBand402 {s t : ℚ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (ht : 0 < t) (hts : t ≤ 1+s) :
    224 + 31*(1+s-t)^2 ≤ 165*s + 153/(2+s) + 132/(1+s) + 43/(1+t) + 3/t := by
  have hp : 0 < 1+t := by positivity
  rcases le_total t (1/2) with hl | hl
  · have h₀ : 41-55/2*t ≤ 43/(1+t) := by
      rw [le_div_iff₀ hp]
      linarith only [sq_nonneg (110*t-27)]
    have h₁ : 15+16*s-(19+62*s)*t ≤ 3/t := by
      have hd : (-(15+16*s))^2 ≤ 4*3*(19+62*s) := by
        linarith only [hs,mul_nonneg hs (sub_nonneg.mpr hu)]
      rw [le_div_iff₀ ht]
      linarith only [quad402 (by positivity : 0 < 19+62*s) hd t]
    linarith only [h₀,h₁,firstBand402 hs hu,mul_nonneg ht.le (sub_nonneg.mpr hl)]
  · have h₀ : 32-11*t ≤ 43/(1+t) := by
      rw [le_div_iff₀ hp]
      linarith only [sq_nonneg (22*t-21)]
    have h₁ : 6-3*t ≤ 3/t := by
      rw [le_div_iff₀ ht]
      linarith only [sq_nonneg (t-1)]
    have h₂ := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 31*(3/2+2*s-t)-14 by linarith)
    linarith only [h₀,h₁,h₂,secondBand402 hs hu]

theorem cappedTop402 {x y : ℚ} (hl : 2 ≤ x) (hh : x ≤ 3) (hy : 1 < y) (hxy : y ≤ x) :
    pot (x-y) ≤ 35 + 21/x - lowerCost x + 43/y + 3/(y-1) := by
  have hx : 0 < x := by linarith
  have hx' : 0 < x-1 := by linarith
  have he : 21/x - lowerCost x = 153/x + 132/(x-1) - 198 + 165*(x-2) := by
    unfold lowerCost
    field_simp
    ring
  have h := lowBand402 (s:=x-2) (t:=y-1) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [show 2+(x-2)=x by ring,show 1+(x-2)=x-1 by ring,show 1+(y-1)=y by ring] at h
  unfold pot
  linarith only [he,h]

/-! The columnwise inequality. B says the column is low. -/

noncomputable def fee (B : Prop) (x : ℚ) : ℚ :=
  if 2 < x then if B then lowerCost x else upperCost x else 0

noncomputable def cap (B : Prop) (x : ℚ) : ℚ := if B then min 137 (pot x) else pot x

noncomputable def reserve (B : Prop) (x : ℚ) : ℚ := cap B x + 21/x - 102 - fee B x

noncomputable def swapPay (B : Prop) (y : ℚ) : ℚ := if B then 0 else 685/(13-8*y)

theorem cap_eq {x : ℚ} (hx : 2 < x) : min 137 (pot x) = 137 := by
  apply min_eq_left
  unfold pot
  nlinarith

theorem le_pot_two {x y : ℚ} (hx : x ≤ 2) (hy : y ≤ x) :
    pot (x-y) ≤ pot (2-y) := by
  unfold pot
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2+x-2*y by linarith)]

theorem smallPrice402 (B : Prop) {x y : ℚ} (hx : 0 < x) (hh : x ≤ 3)
    (hy : 0 < y) (hu : y < 1) (hxy : y ≤ x) :
    pot (x-y) + swapPay B y ≤ reserve B x + 43/y + 29/(1-y) := by
  unfold reserve cap fee swapPay
  by_cases hl : 2 < x
  · rw [if_pos hl,cap_eq hl]
    by_cases hb : B
    · simp only [if_pos hb,add_zero]
      linarith only [capped402 hl.le hh hy hu]
    · simp only [if_neg hb]
      exact highFar402 hl.le hh hy hu
  rw [if_neg hl,sub_zero]
  have h := highNear402 hx hy hu
  by_cases hb : B
  · simp only [if_pos hb,add_zero]
    have hp : 0 ≤ 685/(13-8*y) := by
      have : 0 < 13-8*y := by linarith
      positivity
    rcases min_choice (137:ℚ) (pot x) with he | he <;> rw [he]
    · have h₂ := capped402 (x:=2) le_rfl (by norm_num) hy hu
      have hv : lowerCost 2 = 0 := by norm_num [lowerCost]
      have hq := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 21) hx (le_of_not_gt hl)
      linarith only [h₂,hv,hq,le_pot_two (le_of_not_gt hl) hxy]
    · linarith only [h,hp]
  · simp only [if_neg hb]
    exact h

theorem bigPrice402 (B : Prop) {x y : ℚ} (hx : 0 < x) (hh : x ≤ 3)
    (hy : 1 < y) (hxy : y ≤ x) :
    pot (x-y) ≤ reserve B x + 43/y + 3/(y-1) := by
  unfold reserve cap fee
  by_cases hl : 2 < x
  · rw [if_pos hl,cap_eq hl]
    by_cases hb : B
    · simp only [if_pos hb]
      linarith only [cappedTop402 hl.le hh hy hxy]
    · simp only [if_neg hb]
      exact topFar402 hl.le hy hxy
  rw [if_neg hl,sub_zero]
  have h := topNear402 hy hxy
  by_cases hb : B
  · rw [if_pos hb]
    rcases min_choice (137:ℚ) (pot x) with he | he <;> rw [he]
    · have h₂ := cappedTop402 (x:=2) le_rfl (by norm_num) hy (hxy.trans (le_of_not_gt hl))
      have hv : lowerCost 2 = 0 := by norm_num [lowerCost]
      have hq := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 21) hx (le_of_not_gt hl)
      linarith only [h₂,hv,hq,le_pot_two (le_of_not_gt hl) hxy]
    · exact h
  · rw [if_neg hb]
    exact h

theorem reserve_pos (B : Prop) {x : ℚ} (hx : 0 < x) (hh : x ≤ 3) : 0 ≤ reserve B x := by
  by_cases hl : 2 < x
  · have h := bigPrice402 B hx hh (show 1 < x by linarith) le_rfl
    rw [sub_self,show pot 0 = 61 by norm_num [pot]] at h
    have h₀ : 43/x ≤ 22 := (div_le_iff₀ hx).mpr (by linarith)
    have h₁ : 3/(x-1) ≤ 3 := (div_le_iff₀ (by linarith : 0 < x-1)).mpr (by linarith)
    linarith only [h,h₀,h₁]
  have h₀ : 60-43*x ≤ 21/x := by
    rw [le_div_iff₀ hx]
    linarith only [sq_nonneg (43*x-30)]
  have h₁ : 102 ≤ pot x + 21/x := by
    unfold pot
    linarith only [h₀,sq_nonneg (62*x-43)]
  have h₂ : 102 ≤ 137 + 21/x := by linarith [show 0 ≤ 21/x by positivity]
  unfold reserve fee cap
  rw [if_neg hl,sub_zero]
  split
  · rcases min_choice (137:ℚ) (pot x) with he | he <;> rw [he] <;> linarith only [h₁,h₂]
  · exact sub_nonneg.mpr h₁

theorem swapBudget (B : Prop) {y : ℚ} (hy : 0 < y) (hu : y < 1) :
    swapPay B y ≤ 43/y + 29/(1-y) := by
  have e : 0 < 1-y := by linarith
  have h : 137 ≤ 43/y+29/(1-y) := by
    field_simp
    linarith only [sq_nonneg (274*y-151)]
  apply le_trans _ h
  unfold swapPay
  split
  · norm_num
  · apply (div_le_iff₀ (by linarith : 0 < 13-8*y)).mpr
    linarith

/-! A discrete averaging kernel, the consecutive difference of reciprocal
weights. Every block of five consecutive indices contains at most two lows. -/

def wt (k : ℕ) : ℚ := 1/(k : ℚ)
def dk (k : ℕ) : ℚ := wt k - wt (k+1)

theorem wt_mono {j k : ℕ} (hj : 0 < j) (h : j ≤ k) : wt k ≤ wt j :=
  one_div_le_one_div_of_le (by exact_mod_cast hj) (by exact_mod_cast h)

theorem wt_nonneg (k : ℕ) : 0 ≤ wt k := by unfold wt; positivity

theorem dk_eq {j : ℕ} (hj : 0 < j) : dk j = 1/((j:ℚ)*(j+1)) := by
  have : 0 < (j:ℚ) := by exact_mod_cast hj
  simp only [dk,wt,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem dk_pos {j : ℕ} (hj : 0 < j) : 0 ≤ dk j :=
  sub_nonneg.mpr (wt_mono hj (Nat.le_succ _))

theorem dk_mono {j k : ℕ} (hj : 0 < j) (h : j ≤ k) : dk k ≤ dk j := by
  rw [dk_eq hj,dk_eq (hj.trans_le h)]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

theorem dk_sum {j m : ℕ} (hm : j ≤ m) : ∑ l ∈ Ico j m, dk l = wt j - wt m := by
  have h := sum_Ico_sub wt hm
  simp only [sum_sub_distrib] at h
  unfold dk
  rw [sum_sub_distrib]
  linarith only [h]

theorem dk_total (T : ℕ) : ∑ k ∈ Icc 1 T, dk k ≤ 1 := by
  rw [← Ico_add_one_right_eq_Icc,dk_sum (by omega)]
  have : wt 1 = 1 := by norm_num [wt]
  linarith only [this,wt_nonneg (T+1)]

theorem shortLows {S : ℕ → ℕ → ℕ} (G : Geometry S) {l : ℕ} {s : Finset ℕ}
    (hs : ∀ k ∈ s, Low S k ∧ l < k ∧ k ≤ l+5) : s.card ≤ 2 := by
  by_contra! hc
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp hc
  obtain ⟨la,_,_⟩ := hs a ha
  obtain ⟨lb,_,_⟩ := hs b hb
  obtain ⟨lc,_,_⟩ := hs c hc
  have h₁ := G.spaced la lb lc
  have h₂ := G.spaced la lc lb
  have h₃ := G.spaced lb la lc
  have h₄ := G.spaced lb lc la
  have h₅ := G.spaced lc la lb
  have h₆ := G.spaced lc lb la
  have ha' := (hs a ha).2
  have hb' := (hs b hb).2
  have hc' := (hs c hc).2
  omega

theorem tilt402 {s : Finset ℕ} {l j : ℕ} (hj : 0 < j) (hl : j ≤ l)
    (hb : ∀ k ∈ s, l < k) (hc : s.card ≤ 2) : ∑ k ∈ s, dk k ≤ 2*dk l := by
  have hp := hj.trans_le hl
  calc
    _ ≤ ∑ _k ∈ s, dk l := sum_le_sum fun k hk => dk_mono hp (hb k hk).le
    _ = (s.card : ℚ)*dk l := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 2*dk l := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (dk_pos hp)

theorem lateLows {S : ℕ → ℕ → ℕ} (G : Geometry S) {j m : ℕ} {s : Finset ℕ}
    (hj : 0 < j) (hm : j ≤ m) (hs : ∀ k ∈ s, Low S k ∧ j+5 ≤ k ∧ k ≤ m) :
    5*(∑ k ∈ s, dk k) ≤ 2*(wt j - wt m) := by
  let hit := fun (l k : ℕ) => l < k ∧ k ≤ l+5
  rw [← dk_sum hm]
  calc
    _ = ∑ k ∈ s, ∑ l ∈ Ico j m, if hit l k then dk k else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨_,hjk,hkm⟩ := hs k hk
      have e : (Ico j m).filter (fun l => hit l k) = Ico (k-5) k := by
        ext l
        simp only [mem_filter,mem_Ico,hit]
        omega
      rw [← sum_filter,e,sum_const,Nat.card_Ico,show k-(k-5)=5 by omega,nsmul_eq_mul]
      norm_num
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun l hl => ?_
      rw [← sum_filter]
      refine tilt402 hj (mem_Ico.mp hl).1 (fun k hk => (mem_filter.mp hk).2.1) ?_
      refine shortLows (l:=l) G fun k hk => ?_
      exact ⟨(hs k (mem_filter.mp hk).1).1,(mem_filter.mp hk).2⟩

theorem sparse402 {S : ℕ → ℕ → ℕ} (G : Geometry S) {j m : ℕ} {s : Finset ℕ}
    (hj : 0 < j) (hm : j ≤ m) (hs : ∀ k ∈ s, Low S k ∧ j < k ∧ k ≤ m) :
    ∑ k ∈ s, dk k ≤ 2/5*(wt j - wt m) + 2*dk j := by
  have he : ∑ k ∈ s.filter (fun k => k < j+5), dk k ≤ 2*dk j := by
    refine tilt402 hj le_rfl (fun k hk => (hs k (mem_filter.mp hk).1).2.1) ?_
    refine shortLows (l:=j) G fun k hk => ?_
    obtain ⟨ha,hb⟩ := mem_filter.mp hk
    exact ⟨(hs k ha).1,(hs k ha).2.1,hb.le⟩
  have hl := lateLows (s:=s.filter (fun k => ¬k < j+5)) G hj hm (by
    intro k hk
    obtain ⟨ha,hb⟩ := mem_filter.mp hk
    exact ⟨(hs k ha).1,le_of_not_gt hb,(hs k ha).2.2⟩)
  have eq := sum_filter_add_sum_filter_not s (fun k => k < j+5) dk
  linarith only [eq,he,hl]

/-! Count the entries above 2k excluded before the third row takes its
least admissible value. The three lists correspond to earlier rows 0, 1, 2.
An earlier high cannot contribute in direction 2 by Geometry.gap. -/

def p3 (S : ℕ → ℕ → ℕ) (j : ℕ) : ℕ := S 3 j - 1

def ratio3 (S : ℕ → ℕ → ℕ) (j : ℕ) : ℚ := (p3 S j : ℚ) / j

theorem p3_pos {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {j : ℕ} (hj : 0 < j) :
    0 < p3 S j := by
  have hn : S 3 j ≠ 1 := by
    intro e
    have := row_inj h (n:=3) (by decide) (show S 3 j = S 3 0 by rw [h.1,e])
    omega
  have := pos h (n:=3) (k:=j)
  unfold p3
  omega

theorem ratioBounds {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {j : ℕ} (hj : 0 < j) :
    0 < ratio3 S j ∧ ratio3 S j ≤ 3 := by
  have hj' : 0 < (j:ℚ) := by exact_mod_cast hj
  have h₃ : p3 S j ≤ 3*j := by
    unfold p3
    have := entry_upper h 3 j
    omega
  unfold ratio3
  exact ⟨div_pos (by exact_mod_cast p3_pos h hj) hj',
    (div_le_iff₀ hj').mpr (by exact_mod_cast h₃)⟩

theorem ratioCut {S : ℕ → ℕ → ℕ} {j : ℕ} (hj : 0 < j) :
    2 < ratio3 S j ↔ 2*j < p3 S j := by
  unfold ratio3
  rw [lt_div_iff₀ (show 0 < (j:ℚ) by exact_mod_cast hj)]
  norm_cast

def dir0 (S : ℕ → ℕ → ℕ) (j k : ℕ) : Prop :=
  Low S k ∧ j < k ∧ 2*k < p3 S j
def dir1 (S : ℕ → ℕ → ℕ) (j k : ℕ) : Prop :=
  Low S k ∧ j < k ∧ k+j < p3 S j
def dir2 (S : ℕ → ℕ → ℕ) (j k : ℕ) : Prop := dir1 S j k ∧ Low S j

noncomputable def parcel (S : ℕ → ℕ → ℕ) (j k : ℕ) : ℚ :=
  (if dir0 S j k then dk k else 0) + (if dir1 S j k then dk k else 0) +
  (if dir2 S j k then dk k else 0)

theorem slotCount {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (G : Geometry S) {T k : ℕ}
    (hk : k ∈ Icc 1 T) (hl : Low S k) :
    S 3 k - (2*k+2) ≤
    ((Icc 1 T).filter fun j => dir0 S j k).card +
    ((Icc 1 T).filter fun j => dir1 S j k).card +
    ((Icc 1 T).filter fun j => dir2 S j k).card := by
  let A := (Icc 1 T).filter fun j => dir0 S j k
  let B := (Icc 1 T).filter fun j => dir1 S j k
  let C := (Icc 1 T).filter fun j => dir2 S j k
  let f := fun (i j : ℕ) => S i k + S 3 j - S i j
  obtain ⟨hk,hT⟩ := mem_Icc.mp hk
  have hs : Ico (2*k+2) (S 3 k) ⊆ A.image (f 0) ∪ B.image (f 1) ∪ C.image (f 2) := by
    intro v hv
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hv
    have bad : ∃ i < 3, ∃ j < k, v + S i j = S i k + S 3 j := by
      by_contra! hc
      have := (h.2.2 3 k (by decide) hk).2 ⟨by omega,hc⟩
      omega
    obtain ⟨i,hi,j,hj,e⟩ := bad
    have hjp : 0 < j := by
      by_contra! h0
      rw [show j=0 by omega,h.1,h.1] at e
      have := entry_upper h i k
      have := Nat.mul_le_mul_right k (show i ≤ 2 by omega)
      omega
    have hjT := mem_Icc.mpr (show 1 ≤ j ∧ j ≤ T by omega)
    have hp : f i j = v := by unfold f; omega
    simp only [mem_union]
    interval_cases i
    · left; left
      rw [h.2.1,h.2.1] at e
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hjT,hl,hj,by unfold p3; omega⟩,hp⟩
    · left; right
      rw [first h,first h] at e
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hjT,hl,hj,by unfold p3; omega⟩,hp⟩
    · right
      obtain ⟨h₁,h₂⟩ := G.gap hjp hj hl
      have hjl : Low S j := by
        by_contra hh
        have := h₂ hh
        have := entry_upper h 3 j
        omega
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hjT,⟨hl,hj,by unfold p3; omega⟩,hjl⟩,hp⟩
  have hc := card_le_card hs
  rw [Nat.card_Ico] at hc
  exact hc.trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le))

noncomputable def need (S : ℕ → ℕ → ℕ) (k : ℕ) : ℚ :=
  if Low S k ∧ 2 < ratio3 S k then (ratio3 S k-2)*wt k else 0

theorem parcel_nonneg {S : ℕ → ℕ → ℕ} {j k : ℕ} (hk : 0 < k) : 0 ≤ parcel S j k := by
  have hd := dk_pos hk
  unfold parcel
  exact add_nonneg (add_nonneg (ite_nonneg hd le_rfl) (ite_nonneg hd le_rfl)) (ite_nonneg hd le_rfl)

theorem receive402 {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (G : Geometry S) {T k : ℕ}
    (hk : k ∈ Icc 1 T) :
    need S k ≤ (∑ j ∈ Icc 1 T, parcel S j k) + 2*dk k := by
  have hp : 0 < k := (mem_Icc.mp hk).1
  have hd := dk_pos hp
  unfold need
  split
  next hc =>
    have he := slotCount h G hk hc.1
    have hg := (ratioCut hp).mp hc.2
    let N := S 3 k - (2*k+2)
    have ht : ((N:ℕ):ℚ) + 1 = p3 S k - 2*(k:ℚ) := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast (show N+1+2*k=p3 S k by unfold N; unfold p3 at *; omega)
    have hl : (N:ℚ)*dk k ≤ ∑ j ∈ Icc 1 T, parcel S j k := by
      simp only [parcel,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) hd
    have hz : (ratio3 S k-2)*wt k = ((N:ℚ)+1+(ratio3 S k-2))*dk k := by
      have hx : 0 < (k:ℚ) := by exact_mod_cast hp
      rw [ht,dk_eq hp]
      unfold ratio3 wt
      field_simp
    have hu := (ratioBounds h hp).2
    linarith only [hz,hl,mul_nonneg (sub_nonneg.mpr hu) hd]
  next =>
    exact add_nonneg (sum_nonneg fun _ _ => parcel_nonneg hp) (by positivity)

/-! Reverse the summation. For a fixed earlier column j the first list
stops at p3(j)/2, and the other two stop at p3(j)-j. -/

theorem donors402 {S : ℕ → ℕ → ℕ} (G : Geometry S) {j : ℕ} (hj : 0 < j)
    (T : ℕ) :
    165*(∑ k ∈ Icc 1 T, parcel S j k) ≤
      fee (Low S j) (ratio3 S j)*wt j + 165*need S j + 990*dk j := by
  have hd := dk_pos hj
  by_cases hx : 2 < ratio3 S j
  case neg =>
    have hp : p3 S j ≤ 2*j := le_of_not_gt (mt (ratioCut hj).mpr hx)
    have he (k : ℕ) : parcel S j k = 0 := by
      have e₀ : ¬dir0 S j k := by unfold dir0; omega
      have e₁ : ¬dir1 S j k := by unfold dir1; omega
      simp [parcel,e₀,e₁,dir2]
    simp only [he,sum_const_zero,fee,need,hx,and_false,if_false]
    linarith
  have hp := (ratioCut hj).mp hx
  have hj' : 0 < (j:ℚ) := by exact_mod_cast hj
  have hp' : 0 < (p3 S j:ℚ) := by exact_mod_cast (show 0 < p3 S j by omega)
  have hsub : 0 < (p3 S j:ℚ)-j := sub_pos.mpr (by exact_mod_cast
    (show j < p3 S j by omega))
  have h₀ : wt j - wt (p3 S j / 2) ≤ (ratio3 S j-2)/ratio3 S j * wt j := by
    have hu : 2/(p3 S j:ℚ) ≤ wt (p3 S j / 2) := by
      have hm : 0 < (↑(p3 S j / 2 : ℕ):ℚ) := by exact_mod_cast
        (show 0 < p3 S j / 2 by omega)
      unfold wt
      rw [div_le_div_iff₀ hp' hm,one_mul]
      exact_mod_cast (show 2*(p3 S j / 2) ≤ p3 S j by omega)
    have e : wt j - 2/(p3 S j:ℚ) = (ratio3 S j-2)/ratio3 S j * wt j := by
      unfold ratio3 wt
      field_simp
    exact (sub_le_sub_left hu _).trans e.le
  have h₁ : wt j - wt (p3 S j-j) = (ratio3 S j-2)/(ratio3 S j-1) * wt j := by
    unfold ratio3 wt
    rw [Nat.cast_sub (show j ≤ p3 S j by omega)]
    field_simp
    ring
  have e₀ := sparse402 (s:=(Icc 1 T).filter (dir0 S j)) (m:=p3 S j / 2) G hj
    (by omega) (by
      intro k hk
      obtain ⟨hl,hjk,hn⟩ := (mem_filter.mp hk).2
      exact ⟨hl,hjk,by omega⟩)
  have e₁ := sparse402 (s:=(Icc 1 T).filter (dir1 S j)) (m:=p3 S j-j) G hj
    (by omega) (by
      intro k hk
      obtain ⟨hl,hjk,hn⟩ := (mem_filter.mp hk).2
      exact ⟨hl,hjk,by omega⟩)
  rw [h₁] at e₁
  by_cases hb : Low S j
  · simp only [parcel,dir2,hb,and_true,sum_add_distrib,← sum_filter,fee,need,hx,if_true]
    unfold lowerCost
    linarith only [h₀,e₀,e₁]
  · simp only [parcel,dir2,hb,and_false,if_false,add_zero,sum_add_distrib,← sum_filter,
      fee,need,hx,if_true,false_and]
    unfold upperCost
    linarith only [h₀,e₀,e₁,hd]

theorem fee_total {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (G : Geometry S) (T : ℕ) :
    -(1320:ℚ) ≤ ∑ j ∈ Icc 1 T, fee (Low S j) (ratio3 S j)*wt j := by
  have h₀ := sum_le_sum (s:=Icc 1 T) (fun k hk => receive402 h G hk)
  have h₁ := sum_le_sum (s:=Icc 1 T)
    (fun j hj => donors402 G (show 0 < j from (mem_Icc.mp hj).1) T)
  simp only [sum_add_distrib,← mul_sum] at h₀ h₁
  rw [sum_comm] at h₀
  linarith only [h₀,h₁,dk_total T]

/-! Four injective lists and the exceptional displacement zero. -/

theorem harmonic_list (T : ℕ) (f : ℕ → ℕ)
    (hinj : ∀ a b, 0 < f a → f a = f b → a = b) :
    ∑ j ∈ Icc 1 T, wt (f j) ≤ ∑ j ∈ Icc 1 T, wt j := by
  by_cases h0 : T = 0
  · subst T; simp
  let I := Icc 1 T
  let A := I.filter fun j => f j ∈ I
  have hs : A.image f ⊆ I := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact (mem_filter.mp hj).2
  have hi : Set.InjOn f A := by
    intro j hj k _ e
    exact hinj j k (mem_Icc.mp (mem_filter.mp hj).2).1 e
  have H : ∑ j ∈ I, (wt (f j) - wt T) ≤ ∑ j ∈ I, (wt j - wt T) := by
    calc
      _ ≤ ∑ j ∈ I, if f j ∈ I then wt (f j) - wt T else 0 := by
        refine sum_le_sum fun j _ => ?_
        split
        · exact le_rfl
        next hn =>
          apply sub_nonpos.mpr
          by_cases hj : f j = 0
          · rw [hj,show wt 0 = 0 by norm_num [wt]]
            exact wt_nonneg T
          · simp only [I,mem_Icc] at hn
            exact wt_mono (by omega) (by omega)
      _ = ∑ j ∈ A.image f, (wt j-wt T) := by rw [sum_image hi,← sum_filter]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun j hj _ =>
        sub_nonneg.mpr (wt_mono (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
  rw [sum_sub_distrib,sum_sub_distrib] at H
  unfold I at H
  linarith only [H]

def allowance (S : ℕ → ℕ → ℕ) (n v j : ℕ) : ℚ :=
  43*wt (S n j-v) + 29*wt (j+v-S n j) + 3*wt (S n j-(v+j)) +
    (if S n j = v+j then 500*wt j else 0)

theorem allowance_sum {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (n v T : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ Icc 1 T, allowance S n v j ≤ 75*(∑ j ∈ Icc 1 T, wt j) + 500 := by
  have h₀ := harmonic_list T (fun j => S n j-v) (by
    intro a b hp eq
    apply row_inj h (n:=n) (by omega)
    omega)
  have hi := displacement_injective h hn
  have h₁ := harmonic_list T (fun j => j+v-S n j) (by
    intro a b hp eq
    apply hi
    dsimp at *
    omega)
  have h₂ := harmonic_list T (fun j => S n j-(v+j)) (by
    intro a b hp eq
    apply hi
    dsimp at *
    omega)
  have he : (∑ j ∈ Icc 1 T, if S n j = v+j then 500*wt j else 0) ≤ 500 := by
    let A := (Icc 1 T).filter fun j => S n j = v+j
    have hc : A.card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      apply hi
      dsimp
      omega
    rw [← sum_filter]
    calc
      _ ≤ ∑ _j ∈ A, (500:ℚ) := by
        refine sum_le_sum fun j hj => ?_
        have hm := wt_mono (show 0 < 1 by decide) (mem_Icc.mp (mem_filter.mp hj).1).1
        rw [show wt 1 = 1 by norm_num [wt]] at hm
        linarith only [hm]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        linarith only [show (A.card:ℚ) ≤ 1 by exact_mod_cast hc]
  simp only [allowance,sum_add_distrib,← mul_sum]
  linarith only [h₀,h₁,h₂,he]

theorem p3_sum {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (T : ℕ) :
    ∑ j ∈ Icc 1 T, wt (p3 S j) ≤ ∑ j ∈ Icc 1 T, wt j := by
  refine harmonic_list T _ fun a b hp eq => ?_
  apply row_inj h (n:=3) (by decide)
  unfold p3 at hp eq
  omega

/-! The two charges normalized to unit column index. -/

def source3 (x y : ℚ) : ℚ := if y < x then pot (x-y) else 0
noncomputable def source2 (B : Prop) (y : ℚ) : ℚ := if y ≤ 1 then swapPay B y else 0

def priceDrop (y : ℚ) : ℚ :=
  43/y + (if y < 1 then 29/(1-y) else if 1 < y then 3/(y-1) else 500)

theorem normalized402 (B : Prop) {x y : ℚ} (hx : 0 < x) (hh : x ≤ 3) (hy : 0 < y) :
    source2 B y + source3 x y ≤ reserve B x + priceDrop y := by
  have hp := reserve_pos B hx hh
  rcases lt_trichotomy y 1 with hl | rfl | hl
  · simp only [source2,source3,priceDrop,if_pos hl.le,if_pos hl]
    split
    next hs => linarith only [smallPrice402 B hx hh hy hl hs.le]
    next => linarith only [hp,swapBudget B hy hl]
  · have h₂ : source2 B 1 ≤ 137 := by
      by_cases hb : B <;> norm_num [source2,swapPay,hb]
    have h₃ : source3 x 1 ≤ 185 := by
      unfold source3 pot
      split
      · nlinarith
      · norm_num
    have he : priceDrop 1 = 543 := by norm_num [priceDrop]
    linarith only [hp,h₂,h₃,he]
  · simp only [source2,source3,priceDrop,if_neg (not_le.mpr hl),
      if_neg (not_lt.mpr hl.le),if_pos hl,zero_add]
    split
    next hs => linarith only [bigPrice402 B hx hh hl hs.le]
    next =>
      have : 0 < y-1 := by linarith
      positivity

def slope (S : ℕ → ℕ → ℕ) (n v j : ℕ) : ℚ := ((S n j-v : ℕ):ℚ)/j

noncomputable def bill2 (S : ℕ → ℕ → ℕ) (n v j : ℕ) : ℚ :=
  if v < S n j then source2 (Low S j) (slope S n v j) * wt j else 0

def bill3 (S : ℕ → ℕ → ℕ) (n v j : ℕ) : ℚ :=
  if v < S n j then source3 (ratio3 S j) (slope S n v j) * wt j else 0

theorem coverDrop {S : ℕ → ℕ → ℕ} {n v j : ℕ} (hj : 0 < j) (hv : v < S n j) :
    priceDrop (slope S n v j) * wt j = allowance S n v j := by
  let d := S n j - v
  have hp : 0 < d := by dsimp [d]; omega
  have hd : 0 < (d:ℚ) := by exact_mod_cast hp
  have hk : 0 < (j:ℚ) := by exact_mod_cast hj
  have hu : slope S n v j = (d:ℚ)/j := rfl
  have he : 43/slope S n v j * wt j = 43*wt d := by
    rw [hu]
    unfold wt
    field_simp
  unfold priceDrop allowance
  rw [add_mul,he]
  change 43*wt d + _ = 43*wt d + _ + _ + _
  rcases lt_trichotomy d j with hl | hq | hl
  · have hy : slope S n v j < 1 := by
      rw [hu,div_lt_iff₀ hk,one_mul]
      exact_mod_cast hl
    have e₀ : j+v-S n j = j-d := by dsimp [d] at *; omega
    have e₁ : S n j-(v+j)=0 := by dsimp [d] at *; omega
    have e₂ : S n j ≠ v+j := by dsimp [d] at *; omega
    have hm : 0 < (j:ℚ)-d := sub_pos.mpr (by exact_mod_cast hl)
    rw [if_pos hy,e₀,e₁,if_neg e₂,show wt 0 = 0 by norm_num [wt]]
    simp only [mul_zero,add_zero,add_right_inj]
    rw [hu]
    unfold wt
    rw [Nat.cast_sub hl.le]
    field_simp
  · have hy : slope S n v j = 1 := by rw [hu,hq,div_self hk.ne']
    have e : S n j = v+j := by dsimp [d] at *; omega
    rw [hy,if_pos e,e,show j+v-(v+j)=0 by omega]
    norm_num [wt]
  · have hy : 1 < slope S n v j := by
      rw [hu,lt_div_iff₀ hk,one_mul]
      exact_mod_cast hl
    have e₀ : j+v-S n j = 0 := by dsimp [d] at *; omega
    have e₁ : S n j-(v+j)=d-j := by dsimp [d] at *; omega
    have e₂ : S n j ≠ v+j := by dsimp [d] at *; omega
    have hm : 0 < (d:ℚ)-j := sub_pos.mpr (by exact_mod_cast hl)
    rw [if_neg (not_lt.mpr hy.le),if_pos hy,e₀,e₁,if_neg e₂,show wt 0 = 0 by norm_num [wt]]
    simp only [mul_zero,add_zero,add_right_inj]
    rw [hu]
    unfold wt
    rw [Nat.cast_sub hl.le]
    field_simp

theorem charge402 {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (n v : ℕ) {j : ℕ} (hj : 0 < j) :
    bill2 S n v j + bill3 S n v j ≤
      reserve (Low S j) (ratio3 S j) * wt j + allowance S n v j := by
  obtain ⟨hx,hh⟩ := ratioBounds h hj
  unfold bill2 bill3
  by_cases hv : v < S n j
  · rw [if_pos hv,if_pos hv,← add_mul,← coverDrop hj hv,← add_mul]
    have hy : 0 < slope S n v j := by
      unfold slope
      exact div_pos (by exact_mod_cast (show 0 < S n j-v by omega)) (by exact_mod_cast hj)
    exact mul_le_mul_of_nonneg_right (normalized402 _ hx hh hy) (wt_nonneg j)
  rw [if_neg hv,if_neg hv,add_zero]
  apply add_nonneg (mul_nonneg (reserve_pos _ hx hh) (wt_nonneg j))
  unfold allowance wt
  split <;> positivity

/-! Pay each row-two target from a separate column. -/

theorem bill2_nonneg (S : ℕ → ℕ → ℕ) (n v j : ℕ) : 0 ≤ bill2 S n v j := by
  unfold bill2 source2 swapPay
  have hp := wt_nonneg j
  split
  · apply mul_nonneg _ hp
    split
    next hy =>
      have : 0 < 13-8*slope S n v j := by linarith
      split <;> positivity
    next => exact le_rfl
  · exact le_rfl

theorem assign_one {S : ℕ → ℕ → ℕ} (G : Geometry S) {n v j k : ℕ}
    (hj : 0 < j) (hjk : j < k) (hv : v < S n j) (he : v + S 2 j = S 2 k + S n j) :
    137/(k:ℚ) ≤ bill2 S n v j := by
  let d := S n j-v
  have hd : 0 < d := by dsimp [d]; omega
  obtain ⟨hb,hdj,hc⟩ := G.inv hjk hd (by dsimp [d]; omega)
  have hp : 0 < (j:ℚ) := by exact_mod_cast hj
  have hk : 0 < (k:ℚ) := by exact_mod_cast hj.trans hjk
  have hy : slope S n v j ≤ 1 := by
    unfold slope
    rw [div_le_iff₀ hp,one_mul]
    exact_mod_cast hdj
  have hh : (13:ℚ)*j-8*d ≤ 5*k := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show 13*j ≤ 5*k+8*d by omega)
  have hz : 0 < (13:ℚ)*j-8*d := by
    have h : (d:ℚ) ≤ j := by exact_mod_cast hdj
    linarith
  unfold bill2 source2 swapPay
  rw [if_pos hv,if_pos hy,if_neg hb]
  change 137/(k:ℚ) ≤ 685/(13-8*((d:ℚ)/j)) * (1/(j:ℚ))
  have e : 13-8*((d:ℚ)/j) = (13*j-8*(d:ℚ))/j := by field_simp
  rw [e,div_div_eq_mul_div]
  calc
    _ ≤ 685/(13*j-8*(d:ℚ)) := by
      rw [div_le_div_iff₀ hk hz]
      linarith only [hh]
    _ = _ := by field_simp

noncomputable def rowTwoHeads (S : ℕ → ℕ → ℕ) (n v T : ℕ) :=
  (Icc 1 T).filter fun k => ∃ j ∈ Ico (1 : ℕ) k, v < S n j ∧ v + S 2 j = S 2 k + S n j

theorem assigned402 {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (G : Geometry S) (n v T : ℕ) :
    ∑ k ∈ rowTwoHeads S n v T, 137/(k:ℚ) ≤ ∑ j ∈ Icc 1 T, bill2 S n v j := by
  let U := rowTwoHeads S n v T
  have hs : ∀ k ∈ U, ∃ j ∈ Icc 1 T,
      v + S 2 j = S 2 k + S n j ∧ 137/(k:ℚ) ≤ bill2 S n v j := by
    intro k hk
    obtain ⟨hk,j,hj,hv,he⟩ := mem_filter.mp hk
    obtain ⟨hj,hjk⟩ := mem_Ico.mp hj
    exact ⟨j,mem_Icc.mpr ⟨hj,hjk.le.trans (mem_Icc.mp hk).2⟩,he,
      assign_one G hj hjk hv he⟩
  choose a ha using hs
  let f := fun k => if hk : k ∈ U then a k hk else 0
  have hf : ∀ k ∈ U, f k ∈ Icc 1 T ∧
      v + S 2 (f k) = S 2 k + S n (f k) ∧ 137/(k:ℚ) ≤ bill2 S n v (f k) := by
    intro k hk
    simpa only [f,dif_pos hk] using ha k hk
  have hi : Set.InjOn f U := by
    intro k hk l hl eq
    have ek := (hf k hk).2.1
    have el := (hf l hl).2.1
    rw [eq] at ek
    exact row_inj h (n:=2) (by decide) (by omega)
  calc
    _ ≤ ∑ k ∈ U, bill2 S n v (f k) := sum_le_sum fun k hk => (hf k hk).2.2
    _ = ∑ j ∈ U.image f, bill2 S n v j := (sum_image hi).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => bill2_nonneg S n v j
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact (hf k hk).1

theorem column402 {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (n v : ℕ) {j : ℕ} (hj : 0 < j) :
    102*wt j + bill2 S n v j + bill3 S n v j + fee (Low S j) (ratio3 S j)*wt j ≤
    cap (Low S j) (ratio3 S j)*wt j + 21*wt (p3 S j) + allowance S n v j := by
  have hq := charge402 h n v hj
  have e : 21/ratio3 S j * wt j = 21*wt (p3 S j) := by
    have hp : 0 < (j:ℚ) := by exact_mod_cast hj
    unfold ratio3 wt
    field_simp
  unfold reserve at hq
  rw [sub_mul,sub_mul,add_mul,e] at hq
  linarith only [hq]

theorem uniform402 {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (n v T : ℕ) (hn : 2 ≤ n) :
    6*(∑ k ∈ Icc 1 T, wt k) + (∑ k ∈ rowTwoHeads S n v T, 137/(k:ℚ)) +
      (∑ j ∈ Icc 1 T, bill3 S n v j) ≤
    (∑ j ∈ Icc 1 T, cap (Low S j) (ratio3 S j)*wt j) + 1820 := by
  have G := geometry h
  have hc := sum_le_sum (s:=Icc 1 T)
    (fun j hj => column402 h n v (show 0 < j from (mem_Icc.mp hj).1))
  simp only [sum_add_distrib,← mul_sum] at hc
  linarith only [hc,p3_sum h T,allowance_sum h n v T hn,fee_total h G T,
    assigned402 h G n v T]

theorem uncap402 (S : ℕ → ℕ → ℕ) (k : ℕ) :
    cap (Low S k) (ratio3 S k)*wt k =
    (let f := 61 + 31 * (((S 3 k - 1 : ℕ) : ℚ) / k)^2
     (if ∀ j ∈ range k, S 2 j ≤ S 2 k then f else min 137 f) / (k : ℚ)) := by
  simp only [cap,pot,ratio3,p3,wt,mul_one_div]
  by_cases hh : ∀ j ∈ range k, S 2 j ≤ S 2 k
  · have he : ¬ Low S k := fun hn => hn hh
    rw [if_neg he,if_pos hh]
  · have he : Low S k := hh
    rw [if_pos he,if_neg hh]

theorem unnormalize402 (S : ℕ → ℕ → ℕ) (n v : ℕ) {j : ℕ} (hj : 0 < j) :
    bill3 S n v j = (if v < S n j ∧ S n j + 1 < S 3 j + v then
      (61 + 31 * (((S 3 j + v - S n j - 1 : ℕ) : ℚ) / j)^2) / (j : ℚ) else 0) := by
  have hj' : 0 < (j:ℚ) := by exact_mod_cast hj
  unfold bill3
  by_cases hv : v < S n j
  · rw [if_pos hv]
    unfold source3
    have e : slope S n v j < ratio3 S j ↔ S n j + 1 < S 3 j + v := by
      unfold slope ratio3 p3
      rw [div_lt_div_iff_of_pos_right hj']
      norm_cast
      omega
    by_cases hk : S n j + 1 < S 3 j + v
    · rw [if_pos (e.mpr hk),if_pos ⟨hv,hk⟩]
      have u : ratio3 S j - slope S n v j = ((S 3 j + v - S n j - 1 : ℕ):ℚ)/j := by
        unfold ratio3 slope p3
        rw [← sub_div,← Nat.cast_sub (show S n j-v ≤ S 3 j-1 by omega),
          show S 3 j-1-(S n j-v)=S 3 j+v-S n j-1 by omega]
      rw [u,wt,mul_one_div,pot]
    · rw [if_neg (mt e.mp hk),if_neg (fun g => hk g.2),zero_mul]
  · rw [if_neg hv,if_neg (fun g => hv g.1)]

theorem uniformStep : OMA.R_oeis_a402170_R1_H2_R1.H1 := by
  intro S h n hn v _
  refine ⟨1820, fun T => ?_⟩
  have H := uniform402 h n v T (by omega)
  have e : ∑ j ∈ Icc 1 T, bill3 S n v j =
      ∑ j ∈ Icc 1 T, if v < S n j ∧ S n j + 1 < S 3 j + v then
        (61 + 31 * (((S 3 j + v - S n j - 1 : ℕ) : ℚ) / j)^2) / (j : ℚ) else 0 :=
    sum_congr rfl fun j hj => unnormalize402 S n v (mem_Icc.mp hj).1
  rw [e] at H
  simp only [uncap402] at H
  exact H

end OMA.Harmonic402

theorem OMA.solution : OMA.R_oeis_a402170_R1_H2_R1.H1 := by
  exact OMA.Harmonic402.uniformStep

import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1

/- Chebyshev-product reformulation and structural eliminations for the hyperbolic
cross-row intersection H3 of Arxiv.1601.03081.crystals_components_unique.R3.H3.R1.

For any q >= 5, the linear recurrence w(q, 0) = 1, w(q, 1) = q - 1,
w(q, j + 2) = (q - 2) * w(q, j + 1) - w(q, j) + 1 satisfies the exact identity
  v(q, j) = 2 * q * w(q, j) * (2 * w(q, j) - 1) - 1.
Hence v(q, j) = v(Q, J) is equivalent to the symmetric product equation
  q * w(q, j) * (2 * w(q, j) - 1) = Q * w(Q, J) * (2 * w(Q, J) - 1).

From this reformulation we prove unconditionally:
  1. q < Q implies strict reversed ordering w(Q, J) < w(q, j);
  2. Exact 2-adic valuation matching: 2^k | q * w(q, j) <-> 2^k | Q * w(Q, J) for all k;
  3. Exact mod-2 and mod-3 periodicity laws of w(q, j), which eliminate
     q % 2 = 1 with 3 | j for both J = 1 and J = 2, and additionally eliminate
     (q % 3 = 1 with 3 | j) and (q % 3 = 2 with j % 4 in {0, 1}) for J = 2;
  4. Explicit polynomial reductions and tail cutoffs for the cubic crossing J = 1
     (Q >= 629962) and quintic crossing J = 2 (Q >= 3019), leaving the higher-index
     crossing J >= 3 in simplified Chebyshev-product form. -/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1_H3_R1

/-- Cubic row crossing (J = 1): Q * (Q - 1) * (2 * Q - 3) cannot meet
q * w(q, j) * (2 * w(q, j) - 1) for 5 <= q < Q, 629962 <= Q, 2 <= j,
after enforcing 2 | q * w, Q <= w, and the universal (q - 1)-periodicity
exclusions at 2, 3, 5, 7 when 3 | j. -/
def H1 : Prop :=
  let w := fun q j : ℕ =>
    ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1
  ∀ q Q j : ℕ, 5 ≤ q → q < Q → 629962 ≤ Q → 2 ≤ j →
    (Q : ℤ) ≤ w q j →
    (q % 2 = 1 → j % 3 ≠ 0) →
    (q % 3 = 1 → j % 3 ≠ 0) →
    (q % 5 = 1 → j % 3 ≠ 0) →
    (q % 7 = 1 → j % 3 ≠ 0) →
    (2 : ℤ) ∣ (q : ℤ) * w q j →
    10^18 < 2 * (q : ℤ) * w q j * (2 * w q j - 1) - 1 →
    (q : ℤ) * w q j * (2 * w q j - 1) ≠ (Q : ℤ) * ((Q : ℤ) - 1) * (2 * (Q : ℤ) - 3)

/-- Quintic row crossing (J = 2): Q * (Q - 1) * (Q - 2) * (2 * (Q - 1) * (Q - 2) - 1)
cannot meet q * w(q, j) * (2 * w(q, j) - 1) for 5 <= q < Q, 3019 <= Q, 3 <= j,
after enforcing 6 | q * w * (2 * w - 1) and the mod-2, mod-3, and mod-5 exclusions. -/
def H2 : Prop :=
  let w := fun q j : ℕ =>
    ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1
  ∀ q Q j : ℕ, 5 ≤ q → q < Q → 3019 ≤ Q → 3 ≤ j →
    ((Q : ℤ) - 1) * ((Q : ℤ) - 2) < w q j →
    (q % 2 = 1 → j % 3 ≠ 0) →
    (q % 3 = 1 → j % 3 ≠ 0) →
    (q % 5 = 1 → j % 3 ≠ 0) →
    (q % 3 = 2 → j % 4 = 2 ∨ j % 4 = 3) →
    (6 : ℤ) ∣ (q : ℤ) * w q j * (2 * w q j - 1) →
    10^18 < 2 * (q : ℤ) * w q j * (2 * w q j - 1) - 1 →
    (q : ℤ) * w q j * (2 * w q j - 1) ≠
      (Q : ℤ) * ((Q : ℤ) - 1) * ((Q : ℤ) - 2) * (2 * ((Q : ℤ) - 1) * ((Q : ℤ) - 2) - 1)

/-- Higher-index Chebyshev-product crossing (3 <= J < j): simplified product equation
q * w(q, j) * (2 * w(q, j) - 1) = Q * w(Q, J) * (2 * w(Q, J) - 1) with strict reversed
ordering 1 <= w(Q, J) < w(q, j) and matching 2-adic valuations. -/
def H3 : Prop :=
  let w := fun q j : ℕ =>
    ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1
  ∀ q Q j J : ℕ, 5 ≤ q → q < Q → 3 ≤ J → J < j →
    1 ≤ w Q J → w Q J < w q j →
    (∀ k : ℕ, (2 : ℤ)^k ∣ (q : ℤ) * w q j ↔ (2 : ℤ)^k ∣ (Q : ℤ) * w Q J) →
    10^18 < 2 * (q : ℤ) * w q j * (2 * w q j - 1) - 1 →
    (q : ℤ) * w q j * (2 * w q j - 1) ≠ (Q : ℤ) * w Q J * (2 * w Q J - 1)

section

private theorem T_props (q : ℕ) (hq : 5 ≤ q) (j : ℕ) :
    let row := (fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)
    let tp := (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[j] (1, (q : ℤ) - 3)
    let wp := (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)
    1 ≤ tp.1 ∧ tp.1 < tp.2 ∧
    ((q : ℤ) - 4) * wp.1 = tp.2 - 1 ∧
    ((q : ℤ) - 4) * wp.2 = ((q : ℤ) - 2) * tp.2 - tp.1 - 1 ∧
    tp.2^2 - ((q : ℤ) - 2) * tp.2 * tp.1 + tp.1^2 = 4 - (q : ℤ) ∧
    ((q : ℤ) - 4) * (row.1 : ℤ) = 2 * (tp.2 + tp.1) - (q : ℤ) ∧
    ((q : ℤ) - 4) * (row.2 : ℤ) = 2 * (((q : ℤ) - 2) * tp.2 - tp.1 + tp.2) - (q : ℤ) := by
  induction j with
  | zero =>
    dsimp only [Function.iterate_zero_apply]
    have hqZ : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    refine ⟨le_rfl, by omega, by ring, by ring, by ring, ?_, ?_⟩
    · push_cast; ring
    · have h2q : ((2 * q - 1 : ℕ) : ℤ) = 2 * (q : ℤ) - 1 := by omega
      rw [h2q]; ring
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    rcases ih with ⟨h1, hlt, hw1, hw2, hcas, hr1, hr2⟩
    set r := (fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)
    set t := (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[j] (1, (q : ℤ) - 3)
    set wp := (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)
    have hqZ : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hlt2 : t.2 < ((q : ℤ) - 2) * t.2 - t.1 := by nlinarith
    have hw3 : ((q : ℤ) - 4) * (((q : ℤ) - 2) * wp.2 - wp.1 + 1) =
        ((q : ℤ) - 2) * (((q : ℤ) - 2) * t.2 - t.1) - t.2 - 1 := by
      linear_combination ((q : ℤ) - 2) * hw2 - hw1
    have hcas' : (((q : ℤ) - 2) * t.2 - t.1)^2 -
        ((q : ℤ) - 2) * (((q : ℤ) - 2) * t.2 - t.1) * t.2 + t.2^2 = 4 - (q : ℤ) := by
      linear_combination hcas
    have hle : r.1 ≤ (q - 2) * r.2 + q := by
      have hdiff : ((q : ℤ) - 4) * (((q : ℤ) - 2) * (r.2 : ℤ) + (q : ℤ) - (r.1 : ℤ)) =
          2 * (((q : ℤ) - 2) * (((q : ℤ) - 2) * t.2 - t.1) - t.2 +
            (((q : ℤ) - 2) * t.2 - t.1)) - (q : ℤ) := by
        linear_combination ((q : ℤ) - 2) * hr2 - hr1
      have hstep : 2 * t.2 ≤ ((q : ℤ) - 2) * (((q : ℤ) - 2) * t.2 - t.1) - t.2 := by nlinarith
      have hpos : (0 : ℤ) ≤ 2 * (((q : ℤ) - 2) * (((q : ℤ) - 2) * t.2 - t.1) - t.2 +
          (((q : ℤ) - 2) * t.2 - t.1)) - (q : ℤ) := by nlinarith
      have hsub : (0 : ℤ) ≤ ((q : ℤ) - 2) * (r.2 : ℤ) + (q : ℤ) - (r.1 : ℤ) := by nlinarith
      have hq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
      have hmul : (((q - 2) * r.2 : ℕ) : ℤ) = ((q : ℤ) - 2) * (r.2 : ℤ) := by
        rw [Nat.cast_mul, hq2]
      omega
    have hcast : (((q - 2) * r.2 + q - r.1 : ℕ) : ℤ) =
        ((q : ℤ) - 2) * (r.2 : ℤ) + (q : ℤ) - (r.1 : ℤ) := by
      have hq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
      have hmul : (((q - 2) * r.2 : ℕ) : ℤ) = ((q : ℤ) - 2) * (r.2 : ℤ) := by
        rw [Nat.cast_mul, hq2]
      omega
    refine ⟨by omega, hlt2, hw2, hw3, hcas', hr2, ?_⟩
    rw [hcast]
    linear_combination ((q : ℤ) - 2) * hr2 - hr1

private theorem v_eq_w (q j : ℕ) (hq : 5 ≤ q) :
    let row := (fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)
    let w := ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1
    1 ≤ w ∧ ((row.1 * row.2 : ℕ) : ℤ) = 2 * (q : ℤ) * w * (2 * w - 1) - 1 := by
  dsimp only
  have htp := T_props q hq j
  rcases htp with ⟨h1, hlt, hw1, _, hcas, hr1, hr2⟩
  set r := (fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)
  set t := (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[j] (1, (q : ℤ) - 3)
  set w := ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1
  have hqZ : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  refine ⟨by nlinarith, ?_⟩
  have hmul : ((q : ℤ) - 4)^2 * ((r.1 : ℤ) * (r.2 : ℤ)) =
      ((q : ℤ) - 4)^2 * (2 * (q : ℤ) * w * (2 * w - 1) - 1) := by
    have hprod : ((q : ℤ) - 4) * (r.1 : ℤ) * (((q : ℤ) - 4) * (r.2 : ℤ)) =
        (2 * (t.2 + t.1) - (q : ℤ)) * (2 * (((q : ℤ) - 2) * t.2 - t.1 + t.2) - (q : ℤ)) := by
      rw [hr1, hr2]
    have hid : (2 * (t.2 + t.1) - (q : ℤ)) * (2 * (((q : ℤ) - 2) * t.2 - t.1 + t.2) - (q : ℤ)) =
        4 * (q : ℤ) * (t.2 - 1)^2 - 2 * (q : ℤ) * ((q : ℤ) - 4) * (t.2 - 1) - ((q : ℤ) - 4)^2 -
          4 * (t.2^2 - ((q : ℤ) - 2) * t.2 * t.1 + t.1^2 - (4 - (q : ℤ))) := by ring
    rw [hcas, sub_self, mul_zero, sub_zero, ← hw1] at hid
    linear_combination hprod + hid
  have hq4sq : ((q : ℤ) - 4)^2 ≠ 0 := by nlinarith
  have hres := mul_left_cancel₀ hq4sq hmul
  push_cast
  exact hres

private theorem w_mod_q_sub_one (q : ℕ) (j : ℕ) :
    let wp := (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)
    (j % 3 = 0 → ((q : ℤ) - 1) ∣ (wp.1 - 1) ∧ ((q : ℤ) - 1) ∣ wp.2) ∧
    (j % 3 = 1 → ((q : ℤ) - 1) ∣ wp.1 ∧ ((q : ℤ) - 1) ∣ wp.2) ∧
    (j % 3 = 2 → ((q : ℤ) - 1) ∣ wp.1 ∧ ((q : ℤ) - 1) ∣ (wp.2 - 1)) := by
  induction j with
  | zero =>
    dsimp only [Function.iterate_zero_apply]
    refine ⟨fun _ => ⟨⟨0, by ring⟩, ⟨1, by ring⟩⟩, fun h => by omega, fun h => by omega⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    rcases ih with ⟨h0, h1, h2⟩
    set wp := (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)
    refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
    · rcases h2 (by omega) with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨⟨b, hb⟩, ⟨wp.2 - b - a, ?_⟩⟩
      linear_combination -hb - ha
    · rcases h0 (by omega) with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨⟨b, hb⟩, ⟨((q : ℤ) - 2) * b - a, ?_⟩⟩
      linear_combination ((q : ℤ) - 2) * hb - ha
    · rcases h1 (by omega) with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨⟨b, hb⟩, ⟨((q : ℤ) - 2) * b - a, ?_⟩⟩
      linear_combination ((q : ℤ) - 2) * hb - ha

private theorem lhs_mod_of_dvd_q_sub_one (q j : ℕ) (m : ℤ)
    (hm : m ∣ ((q : ℤ) - 1)) (hj0 : j % 3 = 0) :
    let w := ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1
    m ∣ ((q : ℤ) * w * (2 * w - 1) - 1) := by
  dsimp only
  have hw := dvd_trans hm ((w_mod_q_sub_one q j).1 hj0).1
  rcases hm with ⟨a, ha⟩
  rcases hw with ⟨b, hb⟩
  refine ⟨a * ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1 *
      (2 * ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1 - 1) +
      b * (2 * ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1 + 1), ?_⟩
  set w := ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1
  linear_combination w * (2 * w - 1) * ha + (2 * w + 1) * hb

private theorem w_mod3_2 (q : ℕ) (hq : q % 3 = 2) (j : ℕ) :
    let wp := (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)
    (j % 4 = 0 → wp.1 % 3 = 1 ∧ wp.2 % 3 = 1) ∧
    (j % 4 = 1 → wp.1 % 3 = 1 ∧ wp.2 % 3 = 0) ∧
    (j % 4 = 2 → wp.1 % 3 = 0 ∧ wp.2 % 3 = 0) ∧
    (j % 4 = 3 → wp.1 % 3 = 0 ∧ wp.2 % 3 = 1) := by
  induction j with
  | zero =>
    dsimp only [Function.iterate_zero_apply]
    refine ⟨fun _ => ⟨by omega, by omega⟩, fun h => by omega, fun h => by omega, fun h => by omega⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    rcases ih with ⟨h0, h1, h2, h3⟩
    set wp := (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (q : ℤ) = 3 * m + 2 := ⟨(q : ℤ) / 3, by omega⟩
    refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
    · rcases h3 (by omega) with ⟨ha, hb⟩
      refine ⟨hb, ?_⟩
      have hstep : ((q : ℤ) - 2) * wp.2 - wp.1 + 1 = 3 * (m * wp.2) - wp.1 + 1 := by rw [hm]; ring
      rw [hstep]; omega
    · rcases h0 (by omega) with ⟨ha, hb⟩
      refine ⟨hb, ?_⟩
      have hstep : ((q : ℤ) - 2) * wp.2 - wp.1 + 1 = 3 * (m * wp.2) - wp.1 + 1 := by rw [hm]; ring
      rw [hstep]; omega
    · rcases h1 (by omega) with ⟨ha, hb⟩
      refine ⟨hb, ?_⟩
      have hstep : ((q : ℤ) - 2) * wp.2 - wp.1 + 1 = 3 * (m * wp.2) - wp.1 + 1 := by rw [hm]; ring
      rw [hstep]; omega
    · rcases h2 (by omega) with ⟨ha, hb⟩
      refine ⟨hb, ?_⟩
      have hstep : ((q : ℤ) - 2) * wp.2 - wp.1 + 1 = 3 * (m * wp.2) - wp.1 + 1 := by rw [hm]; ring
      rw [hstep]; omega

private theorem pow2_dvd_cancel_odd {a b : ℤ} (hb : b % 2 = 1) (k : ℕ) :
    (2 : ℤ)^k ∣ a * b ↔ (2 : ℤ)^k ∣ a := by
  constructor
  · induction k generalizing a with
    | zero => intro _; simp
    | succ k ih =>
      intro hd
      have h2 : (2 : ℤ) ∣ a * b := dvd_trans (dvd_pow_self 2 (by omega)) hd
      have ha2 : (2 : ℤ) ∣ a := by
        rcases h2 with ⟨c, hc⟩
        have hmod := Int.mul_emod a b 2
        have : (a * b) % 2 = 0 := by omega
        rw [hb] at hmod
        exact Int.dvd_of_emod_eq_zero (by omega)
      rcases ha2 with ⟨a', rfl⟩
      have hd' : (2 : ℤ)^k ∣ a' * b := by
        rcases hd with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [pow_succ'] at hc
        exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by linear_combination hc)
      rcases ih hd' with ⟨d, hd''⟩
      refine ⟨d, ?_⟩
      rw [pow_succ', hd'']; ring
  · intro hd
    exact dvd_mul_of_dvd_left hd b

private theorem poly_J1_mod_dvd (Q r p : ℤ) (hQ : p ∣ Q - r)
    (hd : p ∣ Q * (Q - 1) * (2 * Q - 3) - 1) :
    p ∣ r * (r - 1) * (2 * r - 3) - 1 := by
  rcases hQ with ⟨k, hk⟩
  rcases hd with ⟨a, ha⟩
  refine ⟨a - k * (2 * (Q^2 + Q * r + r^2) - 5 * (Q + r) + 3), ?_⟩
  linear_combination ha - (2 * (Q^2 + Q * r + r^2) - 5 * (Q + r) + 3) * hk

private theorem poly_J1_not_dvd_357 (Q : ℤ) :
    ¬ ((3 : ℤ) ∣ Q * (Q - 1) * (2 * Q - 3) - 1) ∧
    ¬ ((5 : ℤ) ∣ Q * (Q - 1) * (2 * Q - 3) - 1) ∧
    ¬ ((7 : ℤ) ∣ Q * (Q - 1) * (2 * Q - 3) - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have hrem := poly_J1_mod_dvd Q (Q % 3) 3 ⟨Q / 3, by omega⟩ hd
    have hQ3 : Q % 3 = 0 ∨ Q % 3 = 1 ∨ Q % 3 = 2 := by omega
    rcases hQ3 with h | h | h <;> (rw [h] at hrem; rcases hrem with ⟨c, hc⟩; norm_num at hc; omega)
  · intro hd
    have hrem := poly_J1_mod_dvd Q (Q % 5) 5 ⟨Q / 5, by omega⟩ hd
    have hQ5 : Q % 5 = 0 ∨ Q % 5 = 1 ∨ Q % 5 = 2 ∨ Q % 5 = 3 ∨ Q % 5 = 4 := by omega
    rcases hQ5 with h | h | h | h | h <;> (rw [h] at hrem; rcases hrem with ⟨c, hc⟩; norm_num at hc; omega)
  · intro hd
    have hrem := poly_J1_mod_dvd Q (Q % 7) 7 ⟨Q / 7, by omega⟩ hd
    have hQ7 : Q % 7 = 0 ∨ Q % 7 = 1 ∨ Q % 7 = 2 ∨ Q % 7 = 3 ∨
        Q % 7 = 4 ∨ Q % 7 = 5 ∨ Q % 7 = 6 := by omega
    rcases hQ7 with h | h | h | h | h | h | h <;> (rw [h] at hrem; rcases hrem with ⟨c, hc⟩; norm_num at hc; omega)

private theorem poly_J2_not_dvd_5 (Q : ℤ) :
    ¬ ((5 : ℤ) ∣ Q * (Q - 1) * (Q - 2) * (2 * (Q - 1) * (Q - 2) - 1) - 1) := by
  rintro ⟨a, ha⟩
  set r : ℤ := Q % 5
  have hk : Q - r = 5 * (Q / 5) := by omega
  have hrem : (5 : ℤ) ∣ r * (r - 1) * (r - 2) * (2 * (r - 1) * (r - 2) - 1) - 1 := by
    refine ⟨a - (Q / 5) * (2 * (Q^4 + Q^3 * r + Q^2 * r^2 + Q * r^3 + r^4) -
        12 * (Q^3 + Q^2 * r + Q * r^2 + r^3) + 25 * (Q^2 + Q * r + r^2) -
        21 * (Q + r) + 6), ?_⟩
    linear_combination ha - (2 * (Q^4 + Q^3 * r + Q^2 * r^2 + Q * r^3 + r^4) -
        12 * (Q^3 + Q^2 * r + Q * r^2 + r^3) + 25 * (Q^2 + Q * r + r^2) -
        21 * (Q + r) + 6) * hk
  have hQ5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hQ5 with h | h | h | h | h <;> (rw [h] at hrem; rcases hrem with ⟨c, hc⟩; norm_num at hc; omega)

private theorem main_J1 (h1 : H1) {q Q j : ℕ} (hq : 5 ≤ q) (hqQ : q < Q) (hj : 2 ≤ j)
    (hWlt : (Q : ℤ) - 1 < ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1)
    (h2adic : ∀ k : ℕ, (2 : ℤ)^k ∣ (q : ℤ) * ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1 ↔
      (2 : ℤ)^k ∣ (Q : ℤ) * ((Q : ℤ) - 1))
    (hbigZ : (10^18 : ℤ) < 2 * (q : ℤ) * ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1 *
      (2 * ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1 - 1) - 1)
    (hprod1 : (q : ℤ) * ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1 *
      (2 * ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1 - 1) =
      (Q : ℤ) * ((Q : ℤ) - 1) * (2 * (Q : ℤ) - 3)) : False := by
  set w := ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1
  have hQlew : (Q : ℤ) ≤ w := by omega
  have hQbig : 629962 ≤ Q := by
    by_contra h
    have hQle : (Q : ℤ) ≤ 629961 := by omega
    have hQ1 : 2 * (Q : ℤ) * ((Q : ℤ) - 1) ≤ 2 * 629961 * 629960 :=
      mul_le_mul (by omega) (by omega) (by omega) (by norm_num)
    have hQ2 : 2 * (Q : ℤ) * ((Q : ℤ) - 1) * (2 * (Q : ℤ) - 3) ≤
        2 * 629961 * 629960 * (2 * 629961 - 3) :=
      mul_le_mul hQ1 (by omega) (by omega) (by norm_num)
    have hQeq : 2 * (q : ℤ) * w * (2 * w - 1) =
        2 * (Q : ℤ) * ((Q : ℤ) - 1) * (2 * (Q : ℤ) - 3) := by linear_combination 2 * hprod1
    have hnum : (2 * 629961 * 629960 * (2 * 629961 - 3) : ℤ) - 1 ≤ 10^18 := by norm_num
    linarith
  have h2dvdQ : (2 : ℤ) ∣ (Q : ℤ) * ((Q : ℤ) - 1) := by
    have hQ2 : (Q : ℤ) % 2 = 0 ∨ (Q : ℤ) % 2 = 1 := by omega
    rcases hQ2 with h | h
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, (Q : ℤ) = 2 * m := ⟨(Q : ℤ) / 2, by omega⟩
      exact ⟨m * ((Q : ℤ) - 1), by rw [hm]; ring⟩
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, (Q : ℤ) = 2 * m + 1 := ⟨(Q : ℤ) / 2, by omega⟩
      exact ⟨(Q : ℤ) * m, by rw [hm]; ring⟩
  have h2dvdq : (2 : ℤ) ∣ (q : ℤ) * w := by
    have h2a := h2adic 1
    rw [pow_one] at h2a
    exact h2a.mpr h2dvdQ
  obtain ⟨hnd3, hnd5, hnd7⟩ := poly_J1_not_dvd_357 (Q : ℤ)
  have hmod2 : q % 2 = 1 → j % 3 ≠ 0 := by
    intro hq1 hj0
    have h1m : (2 : ℤ) ∣ (q : ℤ) * w * (2 * w - 1) - 1 :=
      lhs_mod_of_dvd_q_sub_one q j 2 (⟨(q : ℤ) / 2, by omega⟩) hj0
    rcases h1m with ⟨a, ha⟩
    rcases h2dvdq with ⟨b, hb⟩
    have : (q : ℤ) * w * (2 * w - 1) = 2 * (b * (2 * w - 1)) := by linear_combination (2 * w - 1) * hb
    omega
  have hmod3 : q % 3 = 1 → j % 3 ≠ 0 := by
    intro hq1 hj0
    have h1m : (3 : ℤ) ∣ (q : ℤ) * w * (2 * w - 1) - 1 :=
      lhs_mod_of_dvd_q_sub_one q j 3 (⟨(q : ℤ) / 3, by omega⟩) hj0
    rw [hprod1] at h1m
    exact hnd3 h1m
  have hmod5 : q % 5 = 1 → j % 3 ≠ 0 := by
    intro hq1 hj0
    have h1m : (5 : ℤ) ∣ (q : ℤ) * w * (2 * w - 1) - 1 :=
      lhs_mod_of_dvd_q_sub_one q j 5 (⟨(q : ℤ) / 5, by omega⟩) hj0
    rw [hprod1] at h1m
    exact hnd5 h1m
  have hmod7 : q % 7 = 1 → j % 3 ≠ 0 := by
    intro hq1 hj0
    have h1m : (7 : ℤ) ∣ (q : ℤ) * w * (2 * w - 1) - 1 :=
      lhs_mod_of_dvd_q_sub_one q j 7 (⟨(q : ℤ) / 7, by omega⟩) hj0
    rw [hprod1] at h1m
    exact hnd7 h1m
  exact h1 q Q j hq hqQ hQbig hj hQlew hmod2 hmod3 hmod5 hmod7 h2dvdq hbigZ hprod1

private theorem main_J2 (h2 : H2) {q Q j : ℕ} (hq : 5 ≤ q) (hqQ : q < Q) (hj : 3 ≤ j)
    (hWlt : ((Q : ℤ) - 1) * ((Q : ℤ) - 2) <
      ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1)
    (hbigZ : (10^18 : ℤ) < 2 * (q : ℤ) * ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1 *
      (2 * ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1 - 1) - 1)
    (hprod2 : (q : ℤ) * ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1 *
      (2 * ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1 - 1) =
      (Q : ℤ) * ((Q : ℤ) - 1) * ((Q : ℤ) - 2) * (2 * ((Q : ℤ) - 1) * ((Q : ℤ) - 2) - 1)) : False := by
  set w := ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1
  have hQbig : 3019 ≤ Q := by
    by_contra h
    have hQ5 : (5 : ℤ) ≤ (Q : ℤ) := by omega
    have hQle : (Q : ℤ) ≤ 3018 := by omega
    have hWpos : 1 ≤ ((Q : ℤ) - 1) * ((Q : ℤ) - 2) := by nlinarith
    have hWle : ((Q : ℤ) - 1) * ((Q : ℤ) - 2) ≤ 3017 * 3016 :=
      mul_le_mul (by omega) (by omega) (by omega) (by norm_num)
    have hQW : 2 * (Q : ℤ) * (((Q : ℤ) - 1) * ((Q : ℤ) - 2)) ≤ 2 * 3018 * (3017 * 3016) :=
      mul_le_mul (by omega) hWle (by omega) (by norm_num)
    have hP : 2 * (Q : ℤ) * (((Q : ℤ) - 1) * ((Q : ℤ) - 2)) * (2 * (((Q : ℤ) - 1) * ((Q : ℤ) - 2)) - 1) ≤
        2 * 3018 * (3017 * 3016) * (2 * (3017 * 3016) - 1) :=
      mul_le_mul hQW (by omega) (by omega) (by norm_num)
    have hPeq : 2 * (q : ℤ) * w * (2 * w - 1) =
        2 * (Q : ℤ) * (((Q : ℤ) - 1) * ((Q : ℤ) - 2)) * (2 * (((Q : ℤ) - 1) * ((Q : ℤ) - 2)) - 1) := by
      linear_combination 2 * hprod2
    have hnum : (2 * 3018 * (3017 * 3016) * (2 * (3017 * 3016) - 1) : ℤ) - 1 ≤ 10^18 := by
      norm_num
    linarith
  have h2dvdQ : (2 : ℤ) ∣ (Q : ℤ) * ((Q : ℤ) - 1) * ((Q : ℤ) - 2) := by
    have hQ2 : (Q : ℤ) % 2 = 0 ∨ (Q : ℤ) % 2 = 1 := by omega
    rcases hQ2 with h | h
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, (Q : ℤ) = 2 * m := ⟨(Q : ℤ) / 2, by omega⟩
      exact ⟨m * ((Q : ℤ) - 1) * ((Q : ℤ) - 2), by rw [hm]; ring⟩
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, (Q : ℤ) = 2 * m + 1 := ⟨(Q : ℤ) / 2, by omega⟩
      exact ⟨(Q : ℤ) * m * ((Q : ℤ) - 2), by rw [hm]; ring⟩
  have h6dvd : (6 : ℤ) ∣ (q : ℤ) * w * (2 * w - 1) := by
    rw [hprod2]
    have hQ3 : (Q : ℤ) % 3 = 0 ∨ (Q : ℤ) % 3 = 1 ∨ (Q : ℤ) % 3 = 2 := by omega
    have h3dvd : (3 : ℤ) ∣ (Q : ℤ) * ((Q : ℤ) - 1) * ((Q : ℤ) - 2) := by
      rcases hQ3 with h | h | h
      · obtain ⟨m, hm⟩ : ∃ m : ℤ, (Q : ℤ) = 3 * m := ⟨(Q : ℤ) / 3, by omega⟩
        exact ⟨m * ((Q : ℤ) - 1) * ((Q : ℤ) - 2), by rw [hm]; ring⟩
      · obtain ⟨m, hm⟩ : ∃ m : ℤ, (Q : ℤ) = 3 * m + 1 := ⟨(Q : ℤ) / 3, by omega⟩
        exact ⟨(Q : ℤ) * m * ((Q : ℤ) - 2), by rw [hm]; ring⟩
      · obtain ⟨m, hm⟩ : ∃ m : ℤ, (Q : ℤ) = 3 * m + 2 := ⟨(Q : ℤ) / 3, by omega⟩
        exact ⟨(Q : ℤ) * ((Q : ℤ) - 1) * m, by rw [hm]; ring⟩
    rcases h3dvd with ⟨a, ha⟩
    rcases h2dvdQ with ⟨b, hb⟩
    have h6 : (6 : ℤ) ∣ (Q : ℤ) * ((Q : ℤ) - 1) * ((Q : ℤ) - 2) := ⟨2 * a - b, by linarith⟩
    exact dvd_mul_of_dvd_left h6 _
  have hmod2 : q % 2 = 1 → j % 3 ≠ 0 := by
    intro hq1 hj0
    have h1m : (2 : ℤ) ∣ (q : ℤ) * w * (2 * w - 1) - 1 :=
      lhs_mod_of_dvd_q_sub_one q j 2 (⟨(q : ℤ) / 2, by omega⟩) hj0
    rcases h1m with ⟨a, ha⟩
    rcases h6dvd with ⟨k, hk⟩
    omega
  have hmod3_1 : q % 3 = 1 → j % 3 ≠ 0 := by
    intro hq1 hj0
    have h1m : (3 : ℤ) ∣ (q : ℤ) * w * (2 * w - 1) - 1 :=
      lhs_mod_of_dvd_q_sub_one q j 3 (⟨(q : ℤ) / 3, by omega⟩) hj0
    rcases h1m with ⟨a, ha⟩
    rcases h6dvd with ⟨k, hk⟩
    omega
  have hmod5_1 : q % 5 = 1 → j % 3 ≠ 0 := by
    intro hq1 hj0
    have h1m : (5 : ℤ) ∣ (q : ℤ) * w * (2 * w - 1) - 1 :=
      lhs_mod_of_dvd_q_sub_one q j 5 (⟨(q : ℤ) / 5, by omega⟩) hj0
    rw [hprod2] at h1m
    exact poly_J2_not_dvd_5 (Q : ℤ) h1m
  have hmod3_2 : q % 3 = 2 → j % 4 = 2 ∨ j % 4 = 3 := by
    intro hq2
    by_contra h
    have hj01 : j % 4 = 0 ∨ j % 4 = 1 := by omega
    have hw1m : w % 3 = 1 := by
      rcases hj01 with hj0 | hj1
      · exact ((w_mod3_2 q hq2 j).1 hj0).1
      · exact ((w_mod3_2 q hq2 j).2.1 hj1).1
    rcases h6dvd with ⟨k, hk⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (q : ℤ) = 3 * m + 2 := ⟨(q : ℤ) / 3, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n : ℤ, w = 3 * n + 1 := ⟨w / 3, by omega⟩
    have hmod3_val : (q : ℤ) * w * (2 * w - 1) =
        3 * (18 * m * n^2 + 9 * m * n + m + 12 * n^2 + 6 * n) + 2 := by rw [hm, hn]; ring
    omega
  exact h2 q Q j hq hqQ hQbig hj hWlt hmod2 hmod3_1 hmod5_1 hmod3_2 h6dvd hbigZ hprod2

end

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1.H3 := by
  intro h1 h2 h3 q Q j J hq hqQ hJ hJj hbig heq
  have hQ : 5 ≤ Q := by omega
  obtain ⟨hw1, hvq⟩ := v_eq_w q j hq
  obtain ⟨hW1, hvQ⟩ := v_eq_w Q J hQ
  set w := ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1 + 1))^[j] (1, (q : ℤ) - 1)).1
  set W := ((fun z : ℤ × ℤ => (z.2, ((Q : ℤ) - 2) * z.2 - z.1 + 1))^[J] (1, (Q : ℤ) - 1)).1
  have hprod : (q : ℤ) * w * (2 * w - 1) = (Q : ℤ) * W * (2 * W - 1) := by
    have hnat : ((((fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)).1 *
        ((fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)).2 : ℕ) : ℤ) =
        ((((fun z : ℕ × ℕ => (z.2, (Q - 2) * z.2 + Q - z.1))^[J] (1, 2 * Q - 1)).1 *
        ((fun z : ℕ × ℕ => (z.2, (Q - 2) * z.2 + Q - z.1))^[J] (1, 2 * Q - 1)).2 : ℕ) : ℤ) := by
      exact_mod_cast heq
    linarith
  have hbigZ : (10^18 : ℤ) < 2 * (q : ℤ) * w * (2 * w - 1) - 1 := by
    have : (10^18 : ℤ) < ((((fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)).1 *
        ((fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)).2 : ℕ) : ℤ) := by
      exact_mod_cast hbig
    linarith
  have hWlt : W < w := by
    by_contra hle
    have h1' : w ≤ W := by omega
    have h2' : w * (2 * w - 1) ≤ W * (2 * W - 1) :=
      mul_le_mul h1' (by omega) (by omega) (by omega)
    have hqlt : (q : ℤ) < (Q : ℤ) := by exact_mod_cast hqQ
    have h3' : (q : ℤ) * (w * (2 * w - 1)) < (Q : ℤ) * (W * (2 * W - 1)) := by
      calc
        (q : ℤ) * (w * (2 * w - 1)) ≤ (q : ℤ) * (W * (2 * W - 1)) :=
          mul_le_mul_of_nonneg_left h2' (by omega)
        _ < (Q : ℤ) * (W * (2 * W - 1)) :=
          mul_lt_mul_of_pos_right hqlt (by nlinarith)
    have hprod' : (q : ℤ) * (w * (2 * w - 1)) = (Q : ℤ) * (W * (2 * W - 1)) := by
      linear_combination hprod
    linarith
  have h2adic : ∀ k : ℕ, (2 : ℤ)^k ∣ (q : ℤ) * w ↔ (2 : ℤ)^k ∣ (Q : ℤ) * W := by
    intro k
    calc (2 : ℤ)^k ∣ (q : ℤ) * w
        ↔ (2 : ℤ)^k ∣ (q : ℤ) * w * (2 * w - 1) :=
          (pow2_dvd_cancel_odd (a := (q : ℤ) * w) (show (2 * w - 1) % 2 = 1 by omega) k).symm
      _ ↔ (2 : ℤ)^k ∣ (Q : ℤ) * W * (2 * W - 1) := by rw [hprod]
      _ ↔ (2 : ℤ)^k ∣ (Q : ℤ) * W :=
          pow2_dvd_cancel_odd (a := (Q : ℤ) * W) (show (2 * W - 1) % 2 = 1 by omega) k
  by_cases hJ1 : J = 1
  · subst hJ1
    have hW1_val : W = (Q : ℤ) - 1 := rfl
    have hprod1 : (q : ℤ) * w * (2 * w - 1) = (Q : ℤ) * ((Q : ℤ) - 1) * (2 * (Q : ℤ) - 3) := by
      rw [hprod, hW1_val]; ring
    rw [hW1_val] at hWlt h2adic
    exact main_J1 h1 hq hqQ (by omega) hWlt h2adic hbigZ hprod1
  · by_cases hJ2 : J = 2
    · subst hJ2
      have hW2_val : W = ((Q : ℤ) - 1) * ((Q : ℤ) - 2) := by
        have hstep1 : (fun z : ℤ × ℤ => (z.2, ((Q : ℤ) - 2) * z.2 - z.1 + 1))^[1] (1, (Q : ℤ) - 1) =
            ((Q : ℤ) - 1, ((Q : ℤ) - 2) * ((Q : ℤ) - 1) - 1 + 1) := rfl
        have hstep2 : (fun z : ℤ × ℤ => (z.2, ((Q : ℤ) - 2) * z.2 - z.1 + 1))^[2] (1, (Q : ℤ) - 1) =
            (((Q : ℤ) - 2) * ((Q : ℤ) - 1) - 1 + 1,
             ((Q : ℤ) - 2) * (((Q : ℤ) - 2) * ((Q : ℤ) - 1) - 1 + 1) - ((Q : ℤ) - 1) + 1) := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', hstep1]
        dsimp only [W]
        rw [hstep2]
        dsimp only
        ring
      have hprod2 : (q : ℤ) * w * (2 * w - 1) =
          (Q : ℤ) * ((Q : ℤ) - 1) * ((Q : ℤ) - 2) * (2 * ((Q : ℤ) - 1) * ((Q : ℤ) - 2) - 1) := by
        rw [hprod, hW2_val]; ring
      rw [hW2_val] at hWlt
      exact main_J2 h2 hq hqQ (by omega) hWlt hbigZ hprod2
    · exact h3 q Q j J hq hqQ (by omega) hJj hW1 hWlt h2adic hbigZ hprod

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1_H3_R1

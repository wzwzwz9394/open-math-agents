import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1

/- Chebyshev-Pell reformulation and structural eliminations for the quartic-hyperbolic
intersection H2 of Arxiv.1601.03081.crystals_components_unique.R3.H3.R1.

For any q >= 5, the homogeneous Chebyshev recurrence T_0 = 1, T_1 = q - 3,
T_{m+2} = (q - 2) * T_{m+1} - T_m satisfies (q - 4) | (T_{j+1} - 1). Setting
w = (T_{j+1} - 1) / (q - 4) yields the exact identity
  v(q, j) = 2 * q * w * (2 * w - 1) - 1,
while the quartic row satisfies v(4, J) = (2 * J^2 + 6 * J + 3)^2 - 2.
Thus v(q, j) = v(4, J) is equivalent to the generalized Pell equation
  q * (4 * w - 1)^2 - 4 * (2 * J^2 + 6 * J + 3)^2 = q - 4.

From this reformulation we prove unconditionally:
  1. 4 | q * w (2-adic obstruction from M^2 = 1 mod 8), forcing q % 4 != 3 at j = 2
     and 2 | q at j = 3;
  2. No perfect square q = k^2 >= 9 can occur for any j >= 2 (strict square sandwich);
  3. No q = t^2 + 4 whose t has no prime factor congruent to 3 mod 4 can occur
     (in particular q = 5, 8, 20, 29, ... are eliminated for all j);
  4. q = 6 is impossible for all j (via Pell descent on 3 * Y^2 - 2 * M^2 = 1 mod 4);
  5. Explicit local residue exclusions and numerical tail lower bounds for j = 2, j = 3,
     and j >= 4. -/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1_H2_R1

/-- Genus-2 quintic hyperelliptic curve for the j = 2 row after square, norm,
and local residue eliminations in the tail q >= 3020. -/
def H1 : Prop :=
  ∀ q J : ℕ, 3020 ≤ q → 22360 ≤ J →
    q % 4 ≠ 3 → q % 5 ≠ 3 → q % 7 ≠ 5 →
    (∀ k : ℕ, q ≠ k^2) →
    (∀ t : ℕ, q = t^2 + 4 → ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ p % 4 = 3) →
    (2 * (J : ℤ)^2 + 6 * J + 3)^2 ≠
      4 * (q : ℤ)^5 - 24 * q^4 + 50 * q^3 - 42 * q^2 + 12 * q + 1

/-- Degree-7 hyperelliptic curve for the j = 3 row: 2-adic divisibility forces
q = 2 * r to be even, with local residue, square, and norm exclusions for r >= 154. -/
def H2 : Prop :=
  ∀ r J : ℕ, 154 ≤ r → 22360 ≤ J →
    (2 * r) % 5 ≠ 1 → (2 * r) % 5 ≠ 3 →
    (2 * r) % 7 ≠ 1 → (2 * r) % 7 ≠ 3 → (2 * r) % 7 ≠ 5 →
    (2 * r) % 9 ≠ 1 → (2 * r) % 9 ≠ 7 →
    (∀ k : ℕ, 2 * r ≠ k^2) →
    (∀ t : ℕ, 2 * r = t^2 + 4 → ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ p % 4 = 3) →
    (2 * (J : ℤ)^2 + 6 * J + 3)^2 ≠
      4 * (2 * (r : ℤ))^7 - 40 * (2 * r)^6 + 156 * (2 * r)^5 - 298 * (2 * r)^4 +
        286 * (2 * r)^3 - 126 * (2 * r)^2 + 20 * (2 * r) + 1

/-- Higher-index Chebyshev-Pell tail (j >= 4): generalized Pell equation
q * (4 * w - 1)^2 - 4 * (2 * J^2 + 6 * J + 3)^2 = q - 4 with q = 5, 6, 8,
all squares, all norm-obstructed t^2 + 4, and all 4 nmid q * w eliminated. -/
def H3 : Prop :=
  let T := fun q m : ℕ =>
    ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[m] (1, (q : ℤ) - 3)).1
  ∀ q j J w : ℕ, 7 ≤ q → q ≠ 8 → 4 ≤ j → j < J → 22360 ≤ J → 1 ≤ w →
    (∀ k : ℕ, q ≠ k^2) →
    (∀ t : ℕ, q = t^2 + 4 → ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ p % 4 = 3) →
    ((q : ℤ) - 4) * (w : ℤ) = T q (j + 1) - 1 →
    4 ∣ q * w →
    10^18 < 2 * q * w * (2 * w - 1) - 1 →
    q * (4 * w - 1)^2 ≠ 4 * (2 * J^2 + 6 * J + 3)^2 + (q - 4)

section

private theorem row4_formula (J : ℕ) :
    (fun z : ℕ × ℕ => (z.2, (4 - 2) * z.2 + 4 - z.1))^[J] (1, 2 * 4 - 1) =
      (2 * J^2 + 4 * J + 1, 2 * J^2 + 8 * J + 7) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [Prod.mk.injEq]
    constructor <;> ring_nf
    omega

private theorem v4_eq (J : ℕ) :
    let z := (fun z : ℕ × ℕ => (z.2, (4 - 2) * z.2 + 4 - z.1))^[J] (1, 2 * 4 - 1)
    ((z.1 * z.2 : ℕ) : ℤ) = (2 * (J : ℤ)^2 + 6 * J + 3)^2 - 2 := by
  dsimp only
  rw [row4_formula J]
  push_cast
  ring

private theorem T_props (q : ℕ) (hq : 5 ≤ q) (j : ℕ) :
    let row := (fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)
    let tp := (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[j] (1, (q : ℤ) - 3)
    1 ≤ tp.1 ∧ tp.1 < tp.2 ∧
    ((q : ℤ) - 4) ∣ (tp.1 - 1) ∧ ((q : ℤ) - 4) ∣ (tp.2 - 1) ∧
    tp.2^2 - ((q : ℤ) - 2) * tp.2 * tp.1 + tp.1^2 = 4 - (q : ℤ) ∧
    ((q : ℤ) - 4) * (row.1 : ℤ) = 2 * (tp.2 + tp.1) - (q : ℤ) ∧
    ((q : ℤ) - 4) * (row.2 : ℤ) = 2 * (((q : ℤ) - 2) * tp.2 - tp.1 + tp.2) - (q : ℤ) := by
  induction j with
  | zero =>
    dsimp only [Function.iterate_zero_apply]
    have hqZ : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    refine ⟨le_rfl, by omega, ⟨0, by ring⟩, ⟨1, by ring⟩, by ring, ?_, ?_⟩
    · push_cast; ring
    · have h2q : ((2 * q - 1 : ℕ) : ℤ) = 2 * (q : ℤ) - 1 := by omega
      rw [h2q]; ring
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    rcases ih with ⟨h1, hlt, hd1, hd2, hcas, hr1, hr2⟩
    set r := (fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)
    set t := (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[j] (1, (q : ℤ) - 3)
    have hqZ : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hlt2 : t.2 < ((q : ℤ) - 2) * t.2 - t.1 := by nlinarith
    have hd3 : ((q : ℤ) - 4) ∣ (((q : ℤ) - 2) * t.2 - t.1 - 1) := by
      rcases hd1 with ⟨k1, hk1⟩
      rcases hd2 with ⟨k2, hk2⟩
      refine ⟨t.2 + 2 * k2 - k1, ?_⟩
      linear_combination 2 * hk2 - hk1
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
    refine ⟨by omega, hlt2, hd2, hd3, hcas', hr2, ?_⟩
    rw [hcast]
    linear_combination ((q : ℤ) - 2) * hr2 - hr1

private theorem v_eq_w (q j : ℕ) (hq : 5 ≤ q) :
    let row := (fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)
    let T1 := ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[j + 1] (1, (q : ℤ) - 3)).1
    ∃ w : ℕ, 1 ≤ w ∧ ((q : ℤ) - 4) * (w : ℤ) = T1 - 1 ∧
      ((row.1 * row.2 : ℕ) : ℤ) = 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) - 1 := by
  dsimp only
  have htp := T_props q hq j
  rcases htp with ⟨h1, hlt, _, hd2, hcas, hr1, hr2⟩
  set r := (fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)
  set t := (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[j] (1, (q : ℤ) - 3)
  have hT1 : ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[j + 1] (1, (q : ℤ) - 3)).1 = t.2 := by
    rw [Function.iterate_succ_apply']
  rw [hT1]
  rcases hd2 with ⟨wZ, hwZ⟩
  have hqZ : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hwpos : 1 ≤ wZ := by nlinarith
  refine ⟨wZ.toNat, by omega, ?_, ?_⟩
  · have hwn : (wZ.toNat : ℤ) = wZ := Int.toNat_of_nonneg (by omega)
    rw [hwn]; linarith
  · have hwn : (wZ.toNat : ℤ) = wZ := Int.toNat_of_nonneg (by omega)
    rw [hwn]
    have hmul : ((q : ℤ) - 4)^2 * ((r.1 : ℤ) * (r.2 : ℤ)) =
        ((q : ℤ) - 4)^2 * (2 * (q : ℤ) * wZ * (2 * wZ - 1) - 1) := by
      have hprod : ((q : ℤ) - 4) * (r.1 : ℤ) * (((q : ℤ) - 4) * (r.2 : ℤ)) =
          (2 * (t.2 + t.1) - (q : ℤ)) * (2 * (((q : ℤ) - 2) * t.2 - t.1 + t.2) - (q : ℤ)) := by
        rw [hr1, hr2]
      have hid : (2 * (t.2 + t.1) - (q : ℤ)) * (2 * (((q : ℤ) - 2) * t.2 - t.1 + t.2) - (q : ℤ)) =
          4 * (q : ℤ) * (t.2 - 1)^2 - 2 * (q : ℤ) * ((q : ℤ) - 4) * (t.2 - 1) - ((q : ℤ) - 4)^2 -
            4 * (t.2^2 - ((q : ℤ) - 2) * t.2 * t.1 + t.1^2 - (4 - (q : ℤ))) := by ring
      rw [hcas, sub_self, mul_zero, sub_zero, hwZ] at hid
      linear_combination hprod + hid
    have hq4sq : ((q : ℤ) - 4)^2 ≠ 0 := by nlinarith
    have hres := mul_left_cancel₀ hq4sq hmul
    push_cast
    exact hres

private theorem T_eval_3 (q : ℕ) :
    ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[3] (1, (q : ℤ) - 3)) =
      (((q : ℤ) - 2) * (((q : ℤ) - 2) * ((q : ℤ) - 3) - 1) - ((q : ℤ) - 3),
       ((q : ℤ) - 2) * (((q : ℤ) - 2) * (((q : ℤ) - 2) * ((q : ℤ) - 3) - 1) - ((q : ℤ) - 3)) -
         (((q : ℤ) - 2) * ((q : ℤ) - 3) - 1)) := by
  have h1 : (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[1] (1, (q : ℤ) - 3) =
      ((q : ℤ) - 3, ((q : ℤ) - 2) * ((q : ℤ) - 3) - 1) := rfl
  have h2 : (fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[2] (1, (q : ℤ) - 3) =
      (((q : ℤ) - 2) * ((q : ℤ) - 3) - 1,
       ((q : ℤ) - 2) * (((q : ℤ) - 2) * ((q : ℤ) - 3) - 1) - ((q : ℤ) - 3)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', h1]
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', h2]

private theorem T_mono_ge2 (q j : ℕ) (hq : 5 ≤ q) (hj : 2 ≤ j) :
    let T1 := ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[j + 1] (1, (q : ℤ) - 3)).1
    ((q : ℤ) - 4) * (((q : ℤ) - 1) * ((q : ℤ) - 2)) ≤ T1 - 1 := by
  dsimp only
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction d with
  | zero =>
    rw [show 0 + 2 + 1 = 3 from rfl, T_eval_3 q]
    linarith [show ((q : ℤ) - 4) * (((q : ℤ) - 1) * ((q : ℤ) - 2)) =
      ((q : ℤ) - 2) * (((q : ℤ) - 2) * ((q : ℤ) - 3) - 1) - ((q : ℤ) - 3) - 1 by ring]
  | succ d ih =>
    have hstep := T_props q hq (d + 2 + 1)
    rcases hstep with ⟨_, hlt, _, _, _, _, _⟩
    have heq : ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[d + 1 + 2 + 1] (1, (q : ℤ) - 3)).1 =
        ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[d + 2 + 1] (1, (q : ℤ) - 3)).2 := by
      have : d + 1 + 2 + 1 = (d + 2 + 1) + 1 := by omega
      rw [this, Function.iterate_succ_apply']
    rw [heq]
    have ih' := ih (by omega)
    linarith

private theorem four_dvd_qw {q w J : ℕ}
    (heq : 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) + 1 = (2 * (J : ℤ)^2 + 6 * J + 3)^2) :
    4 ∣ q * w := by
  have hmod : ((2 * (J : ℤ)^2 + 6 * J + 3)^2 - 1) % 8 = 0 := by
    have hJ : (J : ℤ) % 2 = 0 ∨ (J : ℤ) % 2 = 1 := by omega
    rcases hJ with h | h <;>
      (obtain ⟨k, hk⟩ : ∃ k : ℤ, (J : ℤ) = 2 * k + (J : ℤ) % 2 := ⟨(J : ℤ) / 2, by omega⟩;
       rw [hk, h]; ring_nf; omega)
  have h8 : (8 : ℤ) ∣ 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) := by
    have hsub : 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) = (2 * (J : ℤ)^2 + 6 * J + 3)^2 - 1 := by linarith
    rw [hsub]
    exact Int.dvd_of_emod_eq_zero hmod
  rcases h8 with ⟨m, hm⟩
  have h4 : (4 : ℤ) ∣ (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) := ⟨m, by linarith⟩
  have h4' : (4 : ℤ) ∣ (q : ℤ) * (w : ℤ) := by
    rcases h4 with ⟨t, ht⟩
    have hmod4 : ((q : ℤ) * (w : ℤ)) % 4 = 0 := by
      have : ((q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1)) % 4 = 0 := by omega
      have hodd : (2 * (w : ℤ) - 1) % 4 = 1 ∨ (2 * (w : ℤ) - 1) % 4 = 3 := by omega
      have hmul := Int.mul_emod ((q : ℤ) * (w : ℤ)) (2 * (w : ℤ) - 1) 4
      rcases hodd with h1 | h3
      · rw [h1] at hmul; omega
      · rw [h3] at hmul; omega
    exact Int.dvd_of_emod_eq_zero hmod4
  exact_mod_cast h4'

private theorem no_square_q {q w M k : ℕ} (hq : 5 ≤ q) (hk : q = k^2)
    (hw : (q - 1) * (q - 2) ≤ w)
    (heq : 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) + 1 = (M : ℤ)^2) : False := by
  have hk3 : 3 ≤ k := by
    by_contra h
    interval_cases k <;> omega
  have hqZ : (q : ℤ) = (k : ℤ)^2 := by exact_mod_cast hk
  have hwZ : ((k : ℤ)^2 - 1) * ((k : ℤ)^2 - 2) ≤ (w : ℤ) := by
    have : ((q - 1 : ℕ) : ℤ) * ((q - 2 : ℕ) : ℤ) ≤ (w : ℤ) := by exact_mod_cast hw
    have h1 : ((q - 1 : ℕ) : ℤ) = (k : ℤ)^2 - 1 := by rw [Nat.cast_sub (by omega), hqZ]; simp
    have h2 : ((q - 2 : ℕ) : ℤ) = (k : ℤ)^2 - 2 := by rw [Nat.cast_sub (by omega), hqZ]; simp
    rw [h1, h2] at this
    exact this
  rw [hqZ] at heq
  have hkZ : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk3
  have hkw : (k : ℤ)^2 ≤ (w : ℤ) := by nlinarith [sq_nonneg ((k : ℤ)^2 - 2)]
  set r : ℤ := (k : ℤ) / 2
  have hrem : (k : ℤ) = 2 * r ∨ (k : ℤ) = 2 * r + 1 := by omega
  have hlo : (2 * (k : ℤ) * (w : ℤ) - r - 1)^2 < (M : ℤ)^2 := by
    rw [← heq]
    rcases hrem with he | ho
    · have hdiff : 2 * (k : ℤ)^2 * (w : ℤ) * (2 * (w : ℤ) - 1) + 1 - (2 * (k : ℤ) * (w : ℤ) - r - 1)^2 =
          8 * r * (w : ℤ) - r^2 - 2 * r := by rw [he]; ring
      nlinarith
    · have hdiff : 2 * (k : ℤ)^2 * (w : ℤ) * (2 * (w : ℤ) - 1) + 1 - (2 * (k : ℤ) * (w : ℤ) - r - 1)^2 =
          (4 * r + 2) * (w : ℤ) - r^2 - 2 * r := by rw [ho]; ring
      nlinarith
  have hhi : (M : ℤ)^2 < (2 * (k : ℤ) * (w : ℤ) - r)^2 := by
    rw [← heq]
    rcases hrem with he | ho
    · have hdiff : (2 * (k : ℤ) * (w : ℤ) - r)^2 - (2 * (k : ℤ)^2 * (w : ℤ) * (2 * (w : ℤ) - 1) + 1) =
          r^2 - 1 := by rw [he]; ring
      nlinarith
    · have hdiff : (2 * (k : ℤ) * (w : ℤ) - r)^2 - (2 * (k : ℤ)^2 * (w : ℤ) * (2 * (w : ℤ) - 1) + 1) =
          (4 * r + 2) * (w : ℤ) + r^2 - 1 := by rw [ho]; ring
      nlinarith
  have hpos : 0 ≤ 2 * (k : ℤ) * (w : ℤ) - r - 1 := by nlinarith
  have hM0 : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg M
  have hM1 : 2 * (k : ℤ) * (w : ℤ) - r - 1 < (M : ℤ) := by nlinarith
  have hM2 : (M : ℤ) < 2 * (k : ℤ) * (w : ℤ) - r := by nlinarith
  omega

private theorem exists_prime_3mod4_dvd {n : ℕ} (hn : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn1 : n ≠ 1 := by omega
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    by_cases hp3 : p % 4 = 3
    · exact ⟨p, hp, hpdvd, hp3⟩
    · have hp2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpdvd
        omega
      have hp1 : p % 4 = 1 := by
        have := hp.two_le
        have hodd : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with h | h
          · exact absurd h hp2
          · exact h
        omega
      rcases hpdvd with ⟨m, hm⟩
      have hm_lt : m < n := by
        have hp2le := hp.two_le
        have hn0 : 0 < n := by omega
        nlinarith
      have hm3 : m % 4 = 3 := by
        have : (p * m) % 4 = 3 := by rw [← hm]; exact hn
        rw [Nat.mul_mod, hp1] at this
        omega
      obtain ⟨r, hr, hrm, hr3⟩ := ih m hm_lt hm3
      exact ⟨r, hr, dvd_trans hrm ⟨p, by rw [hm, mul_comm]⟩, hr3⟩

private theorem prime_3mod4_dvd_of_dvd_sq_add_sq {p a t : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (hdvd : p ∣ a^2 + t^2) : p ∣ t := by
  by_contra ht
  have : Fact p.Prime := ⟨hp⟩
  have hzero : ((a : ZMod p)^2 + (t : ZMod p)^2) = 0 := by
    have hcast : ((a^2 + t^2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hcast
    exact hcast
  have ht0 : (t : ZMod p) ≠ 0 := by
    intro h
    exact ht ((ZMod.natCast_eq_zero_iff t p).mp h)
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(a : ZMod p) * (t : ZMod p)⁻¹, ?_⟩
    have h1 : (a : ZMod p)^2 = -((t : ZMod p)^2) := eq_neg_of_add_eq_zero_left hzero
    calc
      (-1 : ZMod p) = -((t : ZMod p)^2 * ((t : ZMod p)⁻¹)^2) := by
        rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
      _ = -((t : ZMod p)^2) * ((t : ZMod p)⁻¹)^2 := by ring
      _ = (a : ZMod p)^2 * ((t : ZMod p)⁻¹)^2 := by rw [← h1]
      _ = ((a : ZMod p) * (t : ZMod p)⁻¹) * ((a : ZMod p) * (t : ZMod p)⁻¹) := by ring
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp3

private theorem norm_t2_add_4 {q w M t : ℕ} (hw : 1 ≤ w) (ht : q = t^2 + 4)
    (heq : q * (4 * w - 1)^2 = 4 * M^2 + (q - 4)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ p % 4 = 3 := by
  have hY3 : (4 * w - 1) % 4 = 3 := by omega
  obtain ⟨p, hp, hpdvd, hp3⟩ := exists_prime_3mod4_dvd hY3
  have hsum : q * (4 * w - 1)^2 = (2 * M)^2 + t^2 := by
    have hq4 : q - 4 = t^2 := by omega
    rw [hq4] at heq
    linarith
  have hpdvd_sum : p ∣ (2 * M)^2 + t^2 := by
    rw [← hsum]
    exact dvd_mul_of_dvd_right (dvd_pow hpdvd (by decide)) q
  exact ⟨p, hp, prime_3mod4_dvd_of_dvd_sq_add_sq hp hp3 hpdvd_sum, hp3⟩

private theorem pell_q6_mod4 (Y : ℕ) :
    ∀ M : ℕ, 0 < Y → 3 * Y^2 = 2 * M^2 + 1 → Y % 4 = 1 := by
  induction Y using Nat.strong_induction_on with
  | h Y ih =>
    intro M hYpos heq
    by_cases hY1 : Y = 1
    · omega
    have hY2 : Y ≠ 2 := by
      intro h
      rw [h] at heq
      omega
    have hY3 : 3 ≤ Y := by omega
    have hYZ : (3 : ℤ) ≤ (Y : ℤ) := by exact_mod_cast hY3
    have heqZ : 3 * (Y : ℤ)^2 = 2 * (M : ℤ)^2 + 1 := by exact_mod_cast heq
    have hYM : (Y : ℤ) < (M : ℤ) := by nlinarith
    set y' : ℤ := 5 * (Y : ℤ) - 4 * (M : ℤ)
    set m' : ℤ := 5 * (M : ℤ) - 6 * (Y : ℤ)
    have hy'pos : 0 < y' := by
      have hsq : (4 * (M : ℤ))^2 < (5 * (Y : ℤ))^2 := by nlinarith
      nlinarith
    have hy'lt : y' < (Y : ℤ) := by nlinarith
    have hm'pos : 0 < m' := by
      have hsq : (6 * (Y : ℤ))^2 < (5 * (M : ℤ))^2 := by nlinarith
      nlinarith
    have heq'Z : 3 * y'^2 = 2 * m'^2 + 1 := by
      dsimp only [y', m']
      linear_combination heqZ
    have hyn : (y'.toNat : ℤ) = y' := Int.toNat_of_nonneg (by omega)
    have hmn : (m'.toNat : ℤ) = m' := Int.toNat_of_nonneg (by omega)
    have heq' : 3 * y'.toNat^2 = 2 * m'.toNat^2 + 1 := by
      have : 3 * (y'.toNat : ℤ)^2 = 2 * (m'.toNat : ℤ)^2 + 1 := by rw [hyn, hmn]; exact heq'Z
      exact_mod_cast this
    have hih := ih y'.toNat (by omega) m'.toNat (by omega) heq'
    omega

private theorem no_q6 {w M : ℕ} (hw : 1 ≤ w)
    (heq : 6 * (4 * w - 1)^2 = 4 * M^2 + 2) : False := by
  have h3 : 3 * (4 * w - 1)^2 = 2 * M^2 + 1 := by omega
  have hmod := pell_q6_mod4 (4 * w - 1) M (by omega) h3
  omega

private theorem mod_excl_j2 {q J : ℕ}
    (heq : (2 * (J : ℤ)^2 + 6 * J + 3)^2 =
      4 * (q : ℤ)^5 - 24 * q^4 + 50 * q^3 - 42 * q^2 + 12 * q + 1) :
    q % 4 ≠ 3 ∧ q % 5 ≠ 3 ∧ q % 7 ≠ 5 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h4
    have hq8 : (q : ℤ) % 8 = 3 ∨ (q : ℤ) % 8 = 7 := by omega
    have hJ : (J : ℤ) % 4 = 0 ∨ (J : ℤ) % 4 = 1 ∨ (J : ℤ) % 4 = 2 ∨ (J : ℤ) % 4 = 3 := by omega
    have hlhs : ((2 * (J : ℤ)^2 + 6 * J + 3)^2) % 8 = 1 := by
      rcases hJ with h | h | h | h <;>
        (obtain ⟨k, hk⟩ : ∃ k : ℤ, (J : ℤ) = 4 * k + (J : ℤ) % 4 := ⟨(J : ℤ) / 4, by omega⟩;
         rw [hk, h]; ring_nf; omega)
    rw [heq] at hlhs
    rcases hq8 with h | h <;>
      (obtain ⟨k, hk⟩ : ∃ k : ℤ, (q : ℤ) = 8 * k + (q : ℤ) % 8 := ⟨(q : ℤ) / 8, by omega⟩;
       rw [hk, h] at hlhs; ring_nf at hlhs; omega)
  · intro h5
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (q : ℤ) = 5 * k + 3 := ⟨(q : ℤ) / 5, by omega⟩
    have hrhs : ((2 * (J : ℤ)^2 + 6 * J + 3)^2) % 5 = 2 := by
      rw [heq, hk]; ring_nf; omega
    have hJ : (J : ℤ) % 5 = 0 ∨ (J : ℤ) % 5 = 1 ∨ (J : ℤ) % 5 = 2 ∨ (J : ℤ) % 5 = 3 ∨ (J : ℤ) % 5 = 4 := by omega
    rcases hJ with h | h | h | h | h <;>
      (obtain ⟨m, hm⟩ : ∃ m : ℤ, (J : ℤ) = 5 * m + (J : ℤ) % 5 := ⟨(J : ℤ) / 5, by omega⟩;
       rw [hm, h] at hrhs; ring_nf at hrhs; omega)
  · intro h7
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (q : ℤ) = 7 * k + 5 := ⟨(q : ℤ) / 7, by omega⟩
    have hrhs : ((2 * (J : ℤ)^2 + 6 * J + 3)^2) % 7 = 3 := by
      rw [heq, hk]; ring_nf; omega
    have hJ : (J : ℤ) % 7 = 0 ∨ (J : ℤ) % 7 = 1 ∨ (J : ℤ) % 7 = 2 ∨ (J : ℤ) % 7 = 3 ∨
        (J : ℤ) % 7 = 4 ∨ (J : ℤ) % 7 = 5 ∨ (J : ℤ) % 7 = 6 := by omega
    rcases hJ with h | h | h | h | h | h | h <;>
      (obtain ⟨m, hm⟩ : ∃ m : ℤ, (J : ℤ) = 7 * m + (J : ℤ) % 7 := ⟨(J : ℤ) / 7, by omega⟩;
       rw [hm, h] at hrhs; ring_nf at hrhs; omega)

private theorem mod_excl_j3 {q J : ℕ}
    (heq : (2 * (J : ℤ)^2 + 6 * J + 3)^2 =
      4 * (q : ℤ)^7 - 40 * q^6 + 156 * q^5 - 298 * q^4 + 286 * q^3 - 126 * q^2 + 20 * q + 1) :
    q % 5 ≠ 1 ∧ q % 5 ≠ 3 ∧ q % 7 ≠ 1 ∧ q % 7 ≠ 3 ∧ q % 7 ≠ 5 ∧ q % 9 ≠ 1 ∧ q % 9 ≠ 7 := by
  have hJ5 : ((2 * (J : ℤ)^2 + 6 * J + 3)^2) % 5 = 1 ∨
      ((2 * (J : ℤ)^2 + 6 * J + 3)^2) % 5 = 4 := by
    have hJ : (J : ℤ) % 5 = 0 ∨ (J : ℤ) % 5 = 1 ∨ (J : ℤ) % 5 = 2 ∨ (J : ℤ) % 5 = 3 ∨ (J : ℤ) % 5 = 4 := by omega
    rcases hJ with h | h | h | h | h <;>
      (have hJm : ∃ m : ℤ, (J : ℤ) = 5 * m + (J : ℤ) % 5 := ⟨(J : ℤ) / 5, by omega⟩;
       rcases hJm with ⟨m, hm⟩; rw [hm, h]; ring_nf; omega)
  have hJ7 : ((2 * (J : ℤ)^2 + 6 * J + 3)^2) % 7 = 1 ∨
      ((2 * (J : ℤ)^2 + 6 * J + 3)^2) % 7 = 2 ∨
      ((2 * (J : ℤ)^2 + 6 * J + 3)^2) % 7 = 4 := by
    have hJ : (J : ℤ) % 7 = 0 ∨ (J : ℤ) % 7 = 1 ∨ (J : ℤ) % 7 = 2 ∨ (J : ℤ) % 7 = 3 ∨
        (J : ℤ) % 7 = 4 ∨ (J : ℤ) % 7 = 5 ∨ (J : ℤ) % 7 = 6 := by omega
    rcases hJ with h | h | h | h | h | h | h <;>
      (have hJm : ∃ m : ℤ, (J : ℤ) = 7 * m + (J : ℤ) % 7 := ⟨(J : ℤ) / 7, by omega⟩;
       rcases hJm with ⟨m, hm⟩; rw [hm, h]; ring_nf; omega)
  have hJ9 : ((2 * (J : ℤ)^2 + 6 * J + 3)^2) % 9 = 0 ∨
      ((2 * (J : ℤ)^2 + 6 * J + 3)^2) % 9 = 1 ∨
      ((2 * (J : ℤ)^2 + 6 * J + 3)^2) % 9 = 4 ∨
      ((2 * (J : ℤ)^2 + 6 * J + 3)^2) % 9 = 7 := by
    have hJ : (J : ℤ) % 9 = 0 ∨ (J : ℤ) % 9 = 1 ∨ (J : ℤ) % 9 = 2 ∨ (J : ℤ) % 9 = 3 ∨
        (J : ℤ) % 9 = 4 ∨ (J : ℤ) % 9 = 5 ∨ (J : ℤ) % 9 = 6 ∨ (J : ℤ) % 9 = 7 ∨ (J : ℤ) % 9 = 8 := by omega
    rcases hJ with h | h | h | h | h | h | h | h | h <;>
      (have hJm : ∃ m : ℤ, (J : ℤ) = 9 * m + (J : ℤ) % 9 := ⟨(J : ℤ) / 9, by omega⟩;
       rcases hJm with ⟨m, hm⟩; rw [hm, h]; ring_nf; omega)
  rw [heq] at hJ5 hJ7 hJ9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rcases (⟨(q : ℤ) / 5, by omega⟩ : ∃ k : ℤ, (q : ℤ) = 5 * k + 1) with ⟨k, hk⟩
    rw [hk] at hJ5; ring_nf at hJ5; omega
  · intro h; rcases (⟨(q : ℤ) / 5, by omega⟩ : ∃ k : ℤ, (q : ℤ) = 5 * k + 3) with ⟨k, hk⟩
    rw [hk] at hJ5; ring_nf at hJ5; omega
  · intro h; rcases (⟨(q : ℤ) / 7, by omega⟩ : ∃ k : ℤ, (q : ℤ) = 7 * k + 1) with ⟨k, hk⟩
    rw [hk] at hJ7; ring_nf at hJ7; omega
  · intro h; rcases (⟨(q : ℤ) / 7, by omega⟩ : ∃ k : ℤ, (q : ℤ) = 7 * k + 3) with ⟨k, hk⟩
    rw [hk] at hJ7; ring_nf at hJ7; omega
  · intro h; rcases (⟨(q : ℤ) / 7, by omega⟩ : ∃ k : ℤ, (q : ℤ) = 7 * k + 5) with ⟨k, hk⟩
    rw [hk] at hJ7; ring_nf at hJ7; omega
  · intro h; rcases (⟨(q : ℤ) / 9, by omega⟩ : ∃ k : ℤ, (q : ℤ) = 9 * k + 1) with ⟨k, hk⟩
    rw [hk] at hJ9; ring_nf at hJ9; omega
  · intro h; rcases (⟨(q : ℤ) / 9, by omega⟩ : ∃ k : ℤ, (q : ℤ) = 9 * k + 7) with ⟨k, hk⟩
    rw [hk] at hJ9; ring_nf at hJ9; omega

private theorem bound_J_22360 {J : ℕ}
    (hbig : (10^18 : ℤ) < (2 * (J : ℤ)^2 + 6 * J + 3)^2 - 2) : 22360 ≤ J := by
  by_contra h
  have hJle : (J : ℤ) ≤ 22359 := by omega
  have hJsq : (J : ℤ)^2 ≤ 22359^2 := pow_le_pow_left₀ (by omega) hJle 2
  have hMle : 2 * (J : ℤ)^2 + 6 * J + 3 ≤ 2 * 22359^2 + 6 * 22359 + 3 := by linarith
  have hMpos : 0 ≤ 2 * (J : ℤ)^2 + 6 * J + 3 := by positivity
  have hMsq : (2 * (J : ℤ)^2 + 6 * J + 3)^2 ≤ (2 * 22359^2 + 6 * 22359 + 3)^2 :=
    pow_le_pow_left₀ hMpos hMle 2
  have hnum : ((2 * 22359^2 + 6 * 22359 + 3 : ℤ)^2 - 2) ≤ 10^18 := by norm_num
  linarith

private theorem w_eval_2 {q w : ℕ} (hq : 5 ≤ q)
    (hTw : ((q : ℤ) - 4) * (w : ℤ) =
      ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[2 + 1] (1, (q : ℤ) - 3)).1 - 1) :
    (w : ℤ) = ((q : ℤ) - 1) * ((q : ℤ) - 2) := by
  rw [show (2 + 1 : ℕ) = 3 from rfl, T_eval_3 q] at hTw
  dsimp only at hTw
  have hq4 : (q : ℤ) - 4 ≠ 0 := by omega
  apply mul_left_cancel₀ hq4
  rw [hTw]; ring

private theorem w_eval_3 {q w : ℕ} (hq : 5 ≤ q)
    (hTw : ((q : ℤ) - 4) * (w : ℤ) =
      ((fun z : ℤ × ℤ => (z.2, ((q : ℤ) - 2) * z.2 - z.1))^[3 + 1] (1, (q : ℤ) - 3)).1 - 1) :
    (w : ℤ) = ((q : ℤ) - 2) * ((q : ℤ)^2 - 3 * q + 1) := by
  rw [Function.iterate_succ_apply', T_eval_3 q] at hTw
  dsimp only at hTw
  have hq4 : (q : ℤ) - 4 ≠ 0 := by omega
  apply mul_left_cancel₀ hq4
  rw [hTw]; ring

private theorem main_j2 (h1 : H1) {q w J : ℕ} (hq : 5 ≤ q) (hw1 : 1 ≤ w) (hJbig : 22360 ≤ J)
    (hw2Z : (w : ℤ) = ((q : ℤ) - 1) * ((q : ℤ) - 2))
    (hsqZ : 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) + 1 = (2 * (J : ℤ)^2 + 6 * J + 3)^2)
    (hbigZ : (10^18 : ℤ) < 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) - 1)
    (hnosq : ∀ k : ℕ, q ≠ k^2)
    (hnorm : ∀ t : ℕ, q = t^2 + 4 → ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ p % 4 = 3) : False := by
  have hpoly : (2 * (J : ℤ)^2 + 6 * J + 3)^2 =
      4 * (q : ℤ)^5 - 24 * q^4 + 50 * q^3 - 42 * q^2 + 12 * q + 1 := by
    rw [← hsqZ, hw2Z]; ring
  obtain ⟨hm4, hm5, hm7⟩ := mod_excl_j2 hpoly
  have hq3019 : 3019 ≤ q := by
    by_contra h
    have hqle : (q : ℤ) ≤ 3018 := by omega
    have hwle : (w : ℤ) ≤ 3017 * 3016 := by
      rw [hw2Z]
      exact mul_le_mul (by omega) (by omega) (by omega) (by norm_num)
    have hqw : 2 * (q : ℤ) * (w : ℤ) ≤ 2 * 3018 * (3017 * 3016) :=
      mul_le_mul (by omega) hwle (by omega) (by norm_num)
    have hprod : 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) ≤
        2 * 3018 * (3017 * 3016) * (2 * (3017 * 3016) - 1) :=
      mul_le_mul hqw (by omega) (by omega) (by norm_num)
    have hnum : (2 * 3018 * (3017 * 3016) * (2 * (3017 * 3016) - 1) : ℤ) - 1 ≤ 10^18 := by
      norm_num
    linarith
  have hq3020 : 3020 ≤ q := by omega
  exact h1 q J hq3020 hJbig hm4 hm5 hm7 hnosq hnorm hpoly

private theorem main_j3 (h2 : H2) {q w J : ℕ} (hq : 5 ≤ q) (hw1 : 1 ≤ w) (hJbig : 22360 ≤ J)
    (hw3Z : (w : ℤ) = ((q : ℤ) - 2) * ((q : ℤ)^2 - 3 * q + 1))
    (h4dvd : 4 ∣ q * w)
    (hsqZ : 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) + 1 = (2 * (J : ℤ)^2 + 6 * J + 3)^2)
    (hbigZ : (10^18 : ℤ) < 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) - 1)
    (hnosq : ∀ k : ℕ, q ≠ k^2)
    (hnorm : ∀ t : ℕ, q = t^2 + 4 → ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ p % 4 = 3) : False := by
  have hpoly : (2 * (J : ℤ)^2 + 6 * J + 3)^2 =
      4 * (q : ℤ)^7 - 40 * q^6 + 156 * q^5 - 298 * q^4 + 286 * q^3 - 126 * q^2 + 20 * q + 1 := by
    rw [← hsqZ, hw3Z]; ring
  have hqeven : 2 ∣ q := by
    have h2dvd : (2 : ℤ) ∣ (q : ℤ) * (w : ℤ) :=
      dvd_trans (by decide : (2 : ℤ) ∣ 4) (by exact_mod_cast h4dvd)
    rw [hw3Z] at h2dvd
    rcases h2dvd with ⟨k, hk⟩
    by_contra hodd
    have hq1 : (q : ℤ) % 2 = 1 := by omega
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (q : ℤ) = 2 * m + 1 := ⟨(q : ℤ) / 2, by omega⟩
    have hodd_prod : (q : ℤ) * (((q : ℤ) - 2) * ((q : ℤ)^2 - 3 * q + 1)) =
        2 * (8 * m^4 - 4 * m^3 - 4 * m^2 + m) + 1 := by rw [hm]; ring
    omega
  have hq308 : 308 ≤ q := by
    by_contra h
    have hqle : (q : ℤ) ≤ 307 := by omega
    have hq2le : (q : ℤ)^2 - 3 * q + 1 ≤ 307^2 - 3 * 307 + 1 := by
      have hmul : ((q : ℤ) - 3) * (q : ℤ) ≤ (307 - 3) * 307 :=
        mul_le_mul (by omega) hqle (by omega) (by norm_num)
      have hexp : ((q : ℤ) - 3) * (q : ℤ) = (q : ℤ)^2 - 3 * q := by ring
      linarith
    have hq2pos : (0 : ℤ) ≤ (q : ℤ)^2 - 3 * q + 1 := by
      have hmul : 0 ≤ ((q : ℤ) - 3) * (q : ℤ) := mul_nonneg (by omega) (by omega)
      have hexp : ((q : ℤ) - 3) * (q : ℤ) = (q : ℤ)^2 - 3 * q := by ring
      linarith
    have hwle : (w : ℤ) ≤ 305 * (307^2 - 3 * 307 + 1) := by
      rw [hw3Z]
      exact mul_le_mul (by omega) hq2le hq2pos (by norm_num)
    have hqw : 2 * (q : ℤ) * (w : ℤ) ≤ 2 * 307 * (305 * (307^2 - 3 * 307 + 1)) :=
      mul_le_mul (by omega) hwle (by omega) (by norm_num)
    have hprod : 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) ≤
        2 * 307 * (305 * (307^2 - 3 * 307 + 1)) * (2 * (305 * (307^2 - 3 * 307 + 1)) - 1) :=
      mul_le_mul hqw (by omega) (by omega) (by norm_num)
    have hnum : (2 * 307 * (305 * (307^2 - 3 * 307 + 1)) *
        (2 * (305 * (307^2 - 3 * 307 + 1)) - 1) : ℤ) - 1 ≤ 10^18 := by norm_num
    linarith
  obtain ⟨m51, m53, m71, m73, m75, m91, m97⟩ := mod_excl_j3 hpoly
  obtain ⟨r, hr⟩ := hqeven
  have hpoly2 : (2 * (J : ℤ)^2 + 6 * J + 3)^2 =
      4 * (2 * (r : ℤ))^7 - 40 * (2 * r)^6 + 156 * (2 * r)^5 - 298 * (2 * r)^4 +
        286 * (2 * r)^3 - 126 * (2 * r)^2 + 20 * (2 * r) + 1 := by
    rw [hpoly, hr]; push_cast; ring
  subst hr
  exact h2 r J (by omega) hJbig m51 m53 m71 m73 m75 m91 m97 hnosq hnorm hpoly2

end

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1.H2 := by
  intro h1 h2 h3 q j J hq hj hjJ hbig heq
  obtain ⟨w, hw1, hTw, hvq⟩ := v_eq_w q j hq
  have hv4 := v4_eq J
  have heqZ : ((2 * (J : ℤ)^2 + 6 * J + 3)^2 - 2) = 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) - 1 := by
    have hnat : ((((fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)).1 *
        ((fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)).2 : ℕ) : ℤ) =
        ((((fun z : ℕ × ℕ => (z.2, (4 - 2) * z.2 + 4 - z.1))^[J] (1, 2 * 4 - 1)).1 *
        ((fun z : ℕ × ℕ => (z.2, (4 - 2) * z.2 + 4 - z.1))^[J] (1, 2 * 4 - 1)).2 : ℕ) : ℤ) := by
      exact_mod_cast heq
    dsimp only at hv4
    linarith
  have hsqZ : 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) + 1 = (2 * (J : ℤ)^2 + 6 * J + 3)^2 := by
    linarith
  have hbigZ : (10^18 : ℤ) < 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) - 1 := by
    have : (10^18 : ℤ) < ((((fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)).1 *
        ((fun z : ℕ × ℕ => (z.2, (q - 2) * z.2 + q - z.1))^[j] (1, 2 * q - 1)).2 : ℕ) : ℤ) := by
      exact_mod_cast hbig
    linarith
  have hJbig : 22360 ≤ J := bound_J_22360 (by linarith)
  have h4dvd : 4 ∣ q * w := four_dvd_qw hsqZ
  have hwge : (q - 1) * (q - 2) ≤ w := by
    have hTm := T_mono_ge2 q j hq hj
    dsimp only at hTm hTw
    have hq4pos : (0 : ℤ) < (q : ℤ) - 4 := by omega
    have hleZ : ((q : ℤ) - 1) * ((q : ℤ) - 2) ≤ (w : ℤ) := by nlinarith
    have h1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have h2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
    have : ((q - 1 : ℕ) : ℤ) * ((q - 2 : ℕ) : ℤ) ≤ (w : ℤ) := by rw [h1, h2]; exact hleZ
    exact_mod_cast this
  have hnosq : ∀ k : ℕ, q ≠ k^2 := fun k hk =>
    no_square_q (M := 2 * J^2 + 6 * J + 3) hq hk hwge (by push_cast; exact hsqZ)
  have hpellZ : (q : ℤ) * (4 * (w : ℤ) - 1)^2 = 4 * (2 * (J : ℤ)^2 + 6 * J + 3)^2 + ((q : ℤ) - 4) := by
    linear_combination 4 * hsqZ
  have hpell : q * (4 * w - 1)^2 = 4 * (2 * J^2 + 6 * J + 3)^2 + (q - 4) := by
    have hw4 : ((4 * w - 1 : ℕ) : ℤ) = 4 * (w : ℤ) - 1 := by omega
    have hq4 : ((q - 4 : ℕ) : ℤ) = (q : ℤ) - 4 := by omega
    have hcast : ((q * (4 * w - 1)^2 : ℕ) : ℤ) =
        ((4 * (2 * J^2 + 6 * J + 3)^2 + (q - 4) : ℕ) : ℤ) := by
      push_cast [hw4, hq4]
      exact hpellZ
    exact_mod_cast hcast
  have hnorm : ∀ t : ℕ, q = t^2 + 4 → ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ p % 4 = 3 :=
    fun t ht => norm_t2_add_4 hw1 ht hpell
  have hq5 : q ≠ 5 := by
    intro h
    obtain ⟨p, hp, hpdvd, _⟩ := hnorm 1 (by omega)
    have : p ≤ 1 := Nat.le_of_dvd (by decide) hpdvd
    have := hp.two_le
    omega
  have hq6 : q ≠ 6 := by
    intro h
    rw [h] at hpell
    exact no_q6 hw1 hpell
  have hq8 : q ≠ 8 := by
    intro h
    obtain ⟨p, hp, hpdvd, _⟩ := hnorm 2 (by omega)
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hpdvd
    have := hp.two_le
    omega
  by_cases hj2 : j = 2
  · subst hj2
    exact main_j2 h1 hq hw1 hJbig (w_eval_2 hq hTw) hsqZ hbigZ hnosq hnorm
  · by_cases hj3 : j = 3
    · subst hj3
      exact main_j3 h2 hq hw1 hJbig (w_eval_3 hq hTw) h4dvd hsqZ hbigZ hnosq hnorm
    · have hj4 : 4 ≤ j := by omega
      have hbigN : 10^18 < 2 * q * w * (2 * w - 1) - 1 := by
        have hw21 : ((2 * w - 1 : ℕ) : ℤ) = 2 * (w : ℤ) - 1 := by omega
        have hpos : 0 < 2 * q * w * (2 * w - 1) :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
        have hsub : ((2 * q * w * (2 * w - 1) - 1 : ℕ) : ℤ) =
            2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) - 1 := by
          have : ((2 * q * w * (2 * w - 1) : ℕ) : ℤ) = 2 * (q : ℤ) * (w : ℤ) * (2 * (w : ℤ) - 1) := by
            push_cast [hw21]; rfl
          omega
        have : ((10^18 : ℕ) : ℤ) < ((2 * q * w * (2 * w - 1) - 1 : ℕ) : ℤ) := by
          rw [hsub]; exact hbigZ
        exact_mod_cast this
      exact h3 q j J w (by omega) hq8 hj4 hjJ hJbig hw1 hnosq hnorm hTw h4dvd hbigN hpell

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1_H2_R1

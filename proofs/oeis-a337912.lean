import OMAStatements.S_oeis_a337912
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace OMA.P_oeis_a337912

open OMA.S_oeis_a337912 Nat Finset
open PowerSeries

private abbrev R := ZMod 16

private abbrev PS := PowerSeries R

private def u : PS :=
  mk fun m => if m = 2 ∨ (3 ≤ m ∧ m % 2 = 1) then 1 else 0

lemma coeff_u (m : ℕ) :
    coeff m u = if m = 2 ∨ (3 ≤ m ∧ m % 2 = 1) then 1 else 0 := by
  simp [u]

private noncomputable def A0 : PS :=
  1 + 2 * X + 8 * u

lemma A0_const : constantCoeff A0 = 1 := by
  have hu0 : constantCoeff u = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_u]; decide
  rw [A0, map_add, map_add, map_one, map_mul, constantCoeff_X, mul_zero, add_zero,
      map_mul, hu0, mul_zero, add_zero]

lemma zmod16_ps_16 : (16 : PS) = 0 := by
  have h : (16 : R) = 0 := by decide
  rw [← map_ofNat (C (R := R)), h, map_zero]

lemma one_add_2X_pow (m : ℕ) :
    ((1 : PS) + 2 * X) ^ m =
      1 + (2 * (m : PS)) * X +
      (4 * ((choose m 2 : ℕ) : PS)) * X ^ 2 +
      (8 * ((choose m 3 : ℕ) : PS)) * X ^ 3 := by
  have h16 := zmod16_ps_16
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    have hch2 : ((choose (m + 1) 2 : ℕ) : PS) =
        ((choose m 2 : ℕ) : PS) + (m : PS) := by
      have : choose (m + 1) 2 = choose m 2 + m := by
        rw [choose_succ_succ, choose_one_right, add_comm]
      rw [this, Nat.cast_add]
    have hch3 : ((choose (m + 1) 3 : ℕ) : PS) =
        ((choose m 3 : ℕ) : PS) + ((choose m 2 : ℕ) : PS) := by
      have : choose (m + 1) 3 = choose m 3 + choose m 2 := by
        rw [choose_succ_succ, add_comm]
      rw [this, Nat.cast_add]
    rw [hch2, hch3, Nat.cast_succ]
    calc ((1 : PS) + 2 * (m : PS) * X +
            4 * ((choose m 2 : ℕ) : PS) * X ^ 2 +
            8 * ((choose m 3 : ℕ) : PS) * X ^ 3) * (1 + 2 * X)
        = (1 + 2 * ((m : PS) + 1) * X +
            4 * (((choose m 2 : ℕ) : PS) + (m : PS)) * X ^ 2 +
            8 * (((choose m 3 : ℕ) : PS) + ((choose m 2 : ℕ) : PS)) * X ^ 3) +
            16 * (((choose m 3 : ℕ) : PS) * X ^ 4) := by ring
      _ = 1 + 2 * ((m : PS) + 1) * X +
            4 * (((choose m 2 : ℕ) : PS) + (m : PS)) * X ^ 2 +
            8 * (((choose m 3 : ℕ) : PS) + ((choose m 2 : ℕ) : PS)) * X ^ 3 := by
            rw [h16, zero_mul, add_zero]

lemma A0_pow (m : ℕ) :
    A0 ^ m = (1 + 2 * X) ^ m + 8 * (m : PS) * u := by
  have h16 := zmod16_ps_16
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, A0, Nat.cast_succ]
    have hX : (1 + 2 * X) ^ m * (8 * u) = 8 * u := by
      rw [one_add_2X_pow]
      calc (1 + 2 * ↑m * X + 4 * ↑(m.choose 2) * X ^ 2 +
              8 * ↑(m.choose 3) * X ^ 3) * (8 * u)
          = 8 * u + 16 * ((↑m * X + 2 * ↑(m.choose 2) * X ^ 2 +
              4 * ↑(m.choose 3) * X ^ 3) * u) := by ring
        _ = 8 * u := by rw [h16, zero_mul, add_zero]
    calc ((1 + 2 * X) ^ m + 8 * ↑m * u) * (1 + 2 * X + 8 * u)
        = (1 + 2 * X) ^ m * (1 + 2 * X) +
            (1 + 2 * X) ^ m * (8 * u) + 8 * ↑m * u +
            16 * (↑m * u * X + 4 * ↑m * u ^ 2) := by ring
      _ = (1 + 2 * X) ^ (m + 1) + 8 * u + 8 * ↑m * u + 0 := by
            rw [← pow_succ, hX, h16, zero_mul]
      _ = (1 + 2 * X) ^ (m + 1) + 8 * (↑m + 1) * u := by ring

lemma coeff_one_add_2X_pow (m d : ℕ) :
    coeff d (((1 : PS) + 2 * X) ^ m) =
      if d = 0 then 1
      else if d = 1 then 2 * (m : R)
      else if d = 2 then 4 * (choose m 2 : R)
      else if d = 3 then 8 * (choose m 3 : R)
      else 0 := by
  rw [one_add_2X_pow]
  have hC : ∀ (c : R) (p : ℕ),
      coeff d ((C c) * X ^ p) = if d = p then c else 0 := by
    intro c p
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp
  have h1 : (2 * (m : PS)) = C (2 * (m : R)) := by
    rw [map_mul, map_natCast, map_ofNat]
  have h2 : (4 * ((choose m 2 : ℕ) : PS)) =
      C (4 * (choose m 2 : R)) := by
    rw [map_mul, map_natCast, map_ofNat]
  have h3 : (8 * ((choose m 3 : ℕ) : PS)) =
      C (8 * (choose m 3 : R)) := by
    rw [map_mul, map_natCast, map_ofNat]
  rw [h1, h2, h3, map_add, map_add, map_add, coeff_one,
      coeff_C_mul, coeff_X, hC, hC]
  rcases d with _ | _ | _ | _ | d' <;> simp

lemma period (f : ℕ → ℕ) (p : ℕ) (hp : 0 < p) (e : ∀ n, f (n+p) = f n) (z : ℕ) :
    f z = f (z % p) := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases hz : z < p
    · rw [mod_eq_of_lt hz]
    · have h := e (z - p)
      rw [Nat.sub_add_cancel (by omega)] at h
      rw [h,ih (z-p) (by omega), ← Nat.add_mod_right (z-p) p,Nat.sub_add_cancel (by omega)]

lemma choose3_mod2_eq (z : ℕ) :
    choose z 3 % 2 = choose (z % 4) 3 % 2 := by
  apply period (fun n => choose n 3 % 2) 4 (by decide) _ z
  intro n
  change choose (n.succ.succ.succ.succ) 3 % 2 = _
  simp only [choose_succ_succ, choose_zero_right]
  norm_num only [succ_eq_add_one]
  omega

lemma choose2_mod4_eq (z : ℕ) :
    choose z 2 % 4 = choose (z % 8) 2 % 4 := by
  apply period (fun n => choose n 2 % 4) 8 (by decide) _ z
  intro n
  change choose (n.succ.succ.succ.succ.succ.succ.succ.succ) 2 % 4 = _
  simp only [choose_succ_succ, choose_zero_right]
  norm_num only [succ_eq_add_one]
  omega

lemma poly_sum_mod16 (k : ℕ) (hk : 1 ≤ k) :
    (∑ n ∈ range (k + 1),
      coeff k
        (X ^ n * (1 + 2 * X) ^ (n * (n - 1) / 2) +
          (-X) ^ n * (1 + 2 * X) ^ (n * (n + 1) / 2))) =
      if k < 3 ∨ k % 4 = 2 then (0 : R) else 8 := by
  have hterm : ∀ n ∈ range (k + 1),
      coeff k
        (X ^ n * (1 + 2 * X) ^ (n * (n - 1) / 2) +
          (-X) ^ n * (1 + 2 * X) ^ (n * (n + 1) / 2)) =
      coeff (k - n) ((1 + 2 * X) ^ (n * (n - 1) / 2)) +
      (-1 : R) ^ n * coeff (k - n) ((1 + 2 * X) ^ (n * (n + 1) / 2)) := by
    intro n hn
    rw [mem_range] at hn
    rw [map_add, coeff_X_pow_mul', if_pos (by omega)]
    have hneg : (-X : PS) ^ n =
        C ((-1 : R) ^ n) * X ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow, ← map_one C, ← map_neg, ← map_pow]
    rw [hneg, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]
  rw [sum_congr rfl hterm]
  have hzero : ∀ n ∈ range (k + 1), 4 ≤ k - n →
      coeff (k - n) ((1 + 2 * X) ^ (n * (n - 1) / 2)) +
      (-1 : R) ^ n * coeff (k - n) ((1 + 2 * X) ^ (n * (n + 1) / 2)) = 0 := by
    intro n _ h4
    rw [coeff_one_add_2X_pow, coeff_one_add_2X_pow]
    simp [show k - n ≠ 0 by omega, show k - n ≠ 1 by omega,
          show k - n ≠ 2 by omega, show k - n ≠ 3 by omega]
  rcases k with _ | _ | _ | k'
  · omega
  · simp [sum_range_succ, coeff_one_add_2X_pow]
  · simp [sum_range_succ, coeff_one_add_2X_pow]; decide
  · set K := k' + 3
    have hsub : (∑ n ∈ range (K + 1),
        (coeff (K - n) ((1 + 2 * X) ^ (n * (n - 1) / 2)) +
         (-1 : R) ^ n * coeff (K - n) ((1 + 2 * X) ^ (n * (n + 1) / 2)))) =
      ∑ d ∈ range 4,
        (coeff d ((1 + 2 * X) ^ ((K - d) * (K - d - 1) / 2)) +
         (-1 : R) ^ (K - d) * coeff d ((1 + 2 * X) ^ ((K - d) * (K - d + 1) / 2))) := by
      rw [show K + 1 = (K - 3) + 4 by omega, sum_range_add]
      have hpre : ∑ n ∈ range (K - 3),
          (coeff (K - n) ((1 + 2 * X) ^ (n * (n - 1) / 2)) +
           (-1 : R) ^ n * coeff (K - n) ((1 + 2 * X) ^ (n * (n + 1) / 2))) = 0 := by
        refine sum_eq_zero fun n hn => hzero n (Finset.mem_range.mpr (by rw [mem_range] at hn; omega))
          (by rw [mem_range] at hn; omega)
      rw [hpre, zero_add]
      refine sum_bij (fun i _ => 3 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_range] at hi ⊢; omega
      · intro i1 h1 i2 h2 heq; rw [mem_range] at h1 h2; omega
      · intro d hd; rw [mem_range] at hd; exact ⟨3 - d, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi; rw [mem_range] at hi
        rw [show K - (K - 3 + i) = 3 - i by omega, show K - (3 - i) = K - 3 + i by omega]
    rw [hsub, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [coeff_one_add_2X_pow, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega]
    -- Reduce every term via periodic mod-16 shift on K!
    have htri_shift : ∀ a : ℕ, ((a + 16) * (a + 16 - 1) / 2) % 8 = (a * (a - 1) / 2) % 8 := by
      intro a
      cases a with
      | zero => decide
      | succ a' =>
        have h1 : (a' + 1 + 16) * (a' + 1 + 16 - 1) = (a' + 1) * a' + 2 * (8 * (2 * a' + 17)) := by
          rw [show a' + 1 + 16 - 1 = a' + 16 by omega]; ring
        rw [show a' + 1 + 16 - 1 = a' + 16 by omega] at h1 ⊢
        rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.add_mul_mod_self_left]
    have hTri_shift : ∀ a : ℕ, ((a + 16) * (a + 16 + 1) / 2) % 8 = (a * (a + 1) / 2) % 8 := by
      intro a
      have h1 : (a + 16) * (a + 16 + 1) = a * (a + 1) + 2 * (8 * (2 * a + 17)) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.add_mul_mod_self_left]
    have scale (a b : ℕ) (h : (a : R) * b = 0) (m : ℕ) :
        (a : R) * m = a * ((m % b : ℕ) : R) := by
      have eq := congrArg (Nat.cast (R := R)) (div_add_mod m b).symm
      push_cast at eq
      rw [eq,mul_add,← mul_assoc,h,zero_mul,zero_add]
    have h2m : ∀ m : ℕ, (2 : R) * (m : R) = 2 * ((m % 8 : ℕ) : R) := by
      simpa using scale 2 8 (by decide)
    have h4m : ∀ m : ℕ, (4 : R) * (choose m 2 : R) =
        4 * ((choose (m % 8) 2 % 4 : ℕ) : R) := fun m => by
      simpa [← choose2_mod4_eq m] using scale 4 4 (by decide) (choose m 2)
    have h8m : ∀ m : ℕ, (8 : R) * (choose m 3 : R) =
        8 * ((choose (m % 4) 3 % 2 : ℕ) : R) := fun m => by
      simpa [← choose3_mod2_eq m] using scale 8 2 (by decide) (choose m 3)
    have hneg_pow : ∀ m : ℕ, (-1 : R) ^ m = if m % 2 = 0 then 1 else -1 := by
      intro m
      have hsq1 : (-1 : R) ^ 2 = 1 := by decide
      rcases even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [if_pos (by omega), show j + j = 2 * j by omega, pow_mul, hsq1, one_pow]
      · rw [if_neg (by omega), pow_succ, pow_mul, hsq1, one_pow, one_mul]
    have htri_mod := period (fun a => a * (a-1) / 2 % 8) 16 (by decide) htri_shift
    have hTri_mod := period (fun a => a * (a+1) / 2 % 8) 16 (by decide) hTri_shift
    have htri_mod4 : ∀ a : ℕ, (a * (a - 1) / 2) % 4 = ((a % 16) * ((a % 16) - 1) / 2) % 4 := by
      intro a; have := htri_mod a; omega
    have hTri_mod4 : ∀ a : ℕ, (a * (a + 1) / 2) % 4 = ((a % 16) * ((a % 16) + 1) / 2) % 4 := by
      intro a; have := hTri_mod a; omega
    rw [Nat.sub_zero, h2m ((K - 1) * (K - 1 - 1) / 2), h2m ((K - 1) * (K - 1 + 1) / 2),
        h4m ((K - 2) * (K - 2 - 1) / 2), h4m ((K - 2) * (K - 2 + 1) / 2),
        h8m ((K - 3) * (K - 3 - 1) / 2), h8m ((K - 3) * (K - 3 + 1) / 2),
        htri_mod (K - 1), hTri_mod (K - 1), htri_mod (K - 2), hTri_mod (K - 2),
        htri_mod4 (K - 3), hTri_mod4 (K - 3),
        hneg_pow K, hneg_pow (K - 1), hneg_pow (K - 2), hneg_pow (K - 3)]
    have hK3 : ¬ K < 3 := by omega
    simp only [hK3, false_or]
    rw [show (K - 1) % 16 = (K % 16 + 15) % 16 by omega,
        show (K - 2) % 16 = (K % 16 + 14) % 16 by omega,
        show (K - 3) % 16 = (K % 16 + 13) % 16 by omega,
        show (K - 1) % 2 = (K % 16 + 15) % 2 by omega,
        show (K - 2) % 2 = (K % 16 + 14) % 2 by omega,
        show (K - 3) % 2 = (K % 16 + 13) % 2 by omega,
        show K % 2 = (K % 16) % 2 by omega,show K % 4 = (K % 16) % 4 by omega]
    have hlt : K % 16 < 16 := mod_lt K (by decide)
    generalize K % 16 = r at hlt
    interval_cases r <;> decide

lemma u_sum_mod16 (k : ℕ) (hk : 1 ≤ k) :
    (∑ n ∈ range (k + 1),
      coeff k
        (X ^ n * (8 * ((n * (n - 1) / 2 : ℕ) : PS) * u) +
          (-X) ^ n * (8 * ((n * (n + 1) / 2 : ℕ) : PS) * u))) =
      if k < 3 ∨ k % 4 = 2 then (0 : R) else 8 := by
  have hterm : ∀ n ∈ range (k + 1),
      coeff k
        (X ^ n * (8 * ((n * (n - 1) / 2 : ℕ) : PS) * u) +
          (-X) ^ n * (8 * ((n * (n + 1) / 2 : ℕ) : PS) * u)) =
      if n % 2 = 1 then (8 : R) * coeff (k - n) u else 0 := by
    intro n hn
    rw [mem_range] at hn
    rw [map_add]
    have hC1 : (8 * ((n * (n - 1) / 2 : ℕ) : PS)) =
        C ((8 : R) * ((n * (n - 1) / 2 : ℕ) : R)) := by
      rw [map_mul, map_natCast, map_ofNat]
    have hC2 : (8 * ((n * (n + 1) / 2 : ℕ) : PS)) =
        C ((8 : R) * ((n * (n + 1) / 2 : ℕ) : R)) := by
      rw [map_mul, map_natCast, map_ofNat]
    have hneg : (-X : PS) ^ n =
        C ((-1 : R) ^ n) * X ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow, ← map_one C, ← map_neg, ← map_pow]
    rw [hC1, hC2, hneg, coeff_X_pow_mul', if_pos (by omega), coeff_C_mul,
        mul_assoc (C ((-1 : R) ^ n)), coeff_C_mul,
        coeff_X_pow_mul', if_pos (by omega), coeff_C_mul]
    have h8neg : ∀ x : R, (-1 : R) ^ n * (8 * x) = 8 * x := by
      intro x
      have hsq1 : (-1 : R) ^ 2 = 1 := by decide
      rcases even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have h1 : (-1 : R) ^ (j + j) = 1 := by
          rw [show j + j = 2 * j by omega, pow_mul, hsq1, one_pow]
        rw [h1, one_mul]
      · have h1 : (-1 : R) ^ (2 * j + 1) = -1 := by
          rw [pow_succ, pow_mul, hsq1, one_pow, one_mul]
        rw [h1]; revert x; decide
    rw [mul_assoc (8 : R), mul_assoc (8 : R), h8neg, ← mul_assoc, ← mul_assoc,
        ← add_mul, ← mul_add, ← Nat.cast_add]
    have hsum_tri : n * (n - 1) / 2 + n * (n + 1) / 2 = n * n := by
      cases n with
      | zero => simp
      | succ n' =>
        rw [show n' + 1 - 1 = n' by omega]
        have he1 : 2 ∣ (n' + 1) * n' := (even_mul_pred_self (n' + 1)).two_dvd
        have he2 : 2 ∣ (n' + 1) * (n' + 1 + 1) := by
          rcases even_or_odd n' with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact ⟨(j + j + 1) * (j + 1), by ring⟩
          · exact ⟨(j + 1) * (2 * j + 3), by ring⟩
        rcases he1 with ⟨a, ha⟩
        rcases he2 with ⟨b, hb⟩
        rw [ha, hb, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
        nlinarith
    rw [hsum_tri]
    have h8n : (8 : R) * ((n * n : ℕ) : R) = if n % 2 = 1 then 8 else 0 := by
      have hq : ((n * n : ℕ) : R) =
          2 * (((n * n) / 2 : ℕ) : R) + (((n * n) % 2 : ℕ) : R) := by
        have := congrArg (Nat.cast (R := R)) (div_add_mod (n * n) 2).symm
        simpa [Nat.cast_add, Nat.cast_mul] using this
      rw [hq, mul_add, ← mul_assoc]
      have h16z : (8 : R) * 2 = 0 := by decide
      rw [h16z, zero_mul, zero_add]
      by_cases hodd : n % 2 = 1
      · rw [if_pos hodd, show (n * n) % 2 = 1 by rw [mul_mod, hodd]]; simp
      · rw [if_neg hodd, show (n * n) % 2 = 0 by rw [mul_mod, show n % 2 = 0 by omega]]; simp
    rw [h8n]
    split_ifs <;> simp
  rw [sum_congr rfl hterm]
  rcases k with _ | _ | _ | k'
  · omega
  · simp [sum_range_succ, coeff_u]
  · simp [sum_range_succ, coeff_u]
  · set K := k' + 3
    have hK3 : ¬ K < 3 := by omega
    simp only [hK3, false_or]
    by_cases hKodd : K % 2 = 1
    · -- K is odd ≥ 3: only n = K - 2 (which is odd!) gives coeff 2 u = 1;
      -- for all other odd n, K - n is even ≠ 2 so coeff (K - n) u = 0!
      rw [if_neg (by omega : K % 4 ≠ 2)]
      rw [sum_eq_single (K - 2)]
      · rw [if_pos (by omega : (K - 2) % 2 = 1), show K - (K - 2) = 2 by omega,
            coeff_u, if_pos (Or.inl rfl), mul_one]
      · intro n hn hne
        rw [mem_range] at hn
        split_ifs with hno
        · rw [coeff_u, if_neg (by omega), mul_zero]
        · rfl
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · -- K is even ≥ 4: write K = 2 * r with r ≥ 2.
      -- For odd n ≤ K, K - n is odd; coeff (K - n) u = 1 iff K - n ≥ 3, i.e., n ≤ K - 3!
      -- The odd numbers in [0, K - 3] are 2*j + 1 for j ∈ range (K / 2 - 1), count = K / 2 - 1.
      have hKeven : K % 2 = 0 := by omega
      have hK4 : 4 ≤ K := by omega
      have hsum_cnt : (∑ n ∈ range (K + 1),
          if n % 2 = 1 then (8 : R) * coeff (K - n) u else 0) =
          ∑ _j ∈ range (K / 2 - 1), (8 : R) := by
        rw [show K + 1 = (K - 1) + 2 by omega, sum_range_succ, sum_range_succ]
        rw [if_neg (by omega : (K - 1 + 1) % 2 ≠ 1), add_zero,
            if_pos (by omega : (K - 1) % 2 = 1), show K - (K - 1) = 1 by omega,
            coeff_u, if_neg (by omega), mul_zero, add_zero]
        rw [← sum_filter]
        refine sum_bij (fun n _ => n / 2) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [mem_filter, mem_range] at hn ⊢
          omega
        · intro n1 h1 n2 h2 heq
          simp only [mem_filter, mem_range] at h1 h2
          omega
        · intro j hj
          rw [mem_range] at hj
          refine ⟨2 * j + 1, ?_, by omega⟩
          simp only [mem_filter, mem_range]
          omega
        · intro n hn
          simp only [mem_filter, mem_range] at hn
          rw [coeff_u, if_pos (Or.inr ⟨by omega, by omega⟩), mul_one]
      rw [hsum_cnt, sum_const, card_range, nsmul_eq_mul]
      have hq : ((K / 2 - 1 : ℕ) : R) =
          2 * (((K / 2 - 1) / 2 : ℕ) : R) + (((K / 2 - 1) % 2 : ℕ) : R) := by
        have := congrArg (Nat.cast (R := R)) (div_add_mod (K / 2 - 1) 2).symm
        simpa [Nat.cast_add, Nat.cast_mul] using this
      rw [hq, add_mul, mul_assoc, mul_comm _ (8 : R), ← mul_assoc]
      have h16z : (2 : R) * 8 = 0 := by decide
      rw [h16z, zero_mul, zero_add]
      by_cases hm4 : K % 4 = 2
      · rw [if_pos hm4, show (K / 2 - 1) % 2 = 0 by omega]; simp
      · rw [if_neg hm4, show (K / 2 - 1) % 2 = 1 by omega]; simp

lemma solution : type_of% @OMA.S_oeis_a337912.main := by
  intro A hA0 hEq
  let f : PowerSeries ℤ →+* PS := map (Int.castRingHom (R))
  let a16 : PS := f A
  have ha16_0 : constantCoeff a16 = 1 := by
    dsimp only [a16, f]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff, hA0, map_one]
  have ha16_eq : ∀ k : ℕ, 1 ≤ k →
      (∑ n ∈ range (k + 1),
        coeff k
          (X ^ n * a16 ^ (n * (n - 1) / 2) +
            (-X) ^ n * a16 ^ (n * (n + 1) / 2))) = 0 := by
    intro k hk
    have h := congrArg (Int.castRingHom (R)) (hEq k)
    rw [if_neg (by omega), map_zero, map_sum] at h
    rw [← h]
    refine sum_congr rfl fun n _ => ?_
    have hmap : f (X ^ n * A ^ (n * (n - 1) / 2) +
        (-X) ^ n * A ^ (n * (n + 1) / 2)) =
        X ^ n * a16 ^ (n * (n - 1) / 2) +
          (-X) ^ n * a16 ^ (n * (n + 1) / 2) := by
      dsimp only [a16, f]
      simp only [map_add, map_mul, map_pow, map_neg, map_X]
    rw [← hmap, coeff_map]
  have hA0_eq : ∀ k : ℕ, 1 ≤ k →
      (∑ n ∈ range (k + 1),
        coeff k
          (X ^ n * A0 ^ (n * (n - 1) / 2) +
            (-X) ^ n * A0 ^ (n * (n + 1) / 2))) = 0 := by
    intro k hk
    have hsplit : ∀ n ∈ range (k + 1),
        coeff k
          (X ^ n * A0 ^ (n * (n - 1) / 2) +
            (-X) ^ n * A0 ^ (n * (n + 1) / 2)) =
        coeff k
          (X ^ n * (1 + 2 * X) ^ (n * (n - 1) / 2) +
            (-X) ^ n * (1 + 2 * X) ^ (n * (n + 1) / 2)) +
        coeff k
          (X ^ n * (8 * ((n * (n - 1) / 2 : ℕ) : PS) * u) +
            (-X) ^ n * (8 * ((n * (n + 1) / 2 : ℕ) : PS) * u)) := by
      intro n _
      rw [A0_pow, A0_pow, ← map_add]
      congr 1; ring
    rw [sum_congr rfl hsplit, sum_add_distrib, poly_sum_mod16 k hk, u_sum_mod16 k hk]
    split_ifs <;> decide
  -- Strong induction: coeff m a16 = coeff m A0 for all m!
  have hpow_congr : ∀ {f g : PS} {M : ℕ},
      (∀ j ≤ M, coeff j f = coeff j g) →
      ∀ e j, j ≤ M → coeff j (f ^ e) = coeff j (g ^ e) := by
    intro f g M hfg e
    induction e with
    | zero => intro j _; simp
    | succ e ihe =>
      intro j hj
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_antidiagonal] at hp
      rw [ihe p.1 (by omega), hfg p.2 (by omega)]
  have ha16_eq_A0 : a16 = A0 := by
    ext m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero => rw [coeff_zero_eq_constantCoeff, ha16_0, A0_const]
      | succ m' =>
        set k := m' + 2
        have h1 := ha16_eq k (by omega)
        have h2 := hA0_eq k (by omega)
        rw [← h2] at h1
        -- Split n = 0, n = 1, and n ≥ 2 in range (k + 1)!
        rw [show k + 1 = (m' + 1) + 2 by omega] at h1
        conv_lhs at h1 => rw [sum_range_succ', sum_range_succ']
        conv_rhs at h1 => rw [sum_range_succ', sum_range_succ']
        have start (a : PS) : coeff k (X ^ 1 * a ^ (1 * (1 - 1) / 2) +
            (-X) ^ 1 * a ^ (1 * (1 + 1) / 2)) = -coeff (m' + 1) a := by
          norm_num [map_add, neg_mul, map_neg]
          simp only [coeff_X, show k ≠ 1 by omega, ↓reduceIte, zero_add]
          rw [← pow_one (X : PS), coeff_X_pow_mul', if_pos (by omega), show k - 1 = m' + 1 by omega]
        rw [start,start] at h1
        have initial (a : PS) : coeff k (X ^ 0 * a ^ (0 * (0 - 1) / 2) +
            (-X) ^ 0 * a ^ (0 * (0 + 1) / 2)) = 0 := by
          simp [coeff_one, show k ≠ 0 by omega]
        rw [initial, initial, add_zero, add_zero] at h1
        apply neg_inj.mp
        refine add_left_cancel (a := ∑ n ∈ range (m' + 1), coeff k
          (X ^ (n + 2) * a16 ^ ((n + 2) * (n + 2 - 1) / 2) +
           (-X) ^ (n + 2) * a16 ^ ((n + 2) * (n + 2 + 1) / 2))) ?_
        refine h1.trans (congrArg (· + _) ?_)
        symm
        refine sum_congr rfl fun n hn => ?_
        rw [mem_range] at hn
        have hneg : ∀ (f : PS),
            (-X : PS) ^ (n + 2) * f =
            C ((-1 : R) ^ (n + 2)) * (X ^ (n + 2) * f) := by
          intro f
          rw [neg_eq_neg_one_mul, mul_pow, ← map_one C, ← map_neg, ← map_pow, mul_assoc]
        rw [map_add, map_add, hneg, hneg, coeff_X_pow_mul', coeff_X_pow_mul',
            coeff_C_mul, coeff_C_mul,
            coeff_X_pow_mul', coeff_X_pow_mul',
            if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        have hagree : ∀ j ≤ m', coeff j a16 = coeff j A0 :=
          fun j hj => ih j (by omega)
        rw [hpow_congr hagree _ (k - (n + 2)) (by omega),
            hpow_congr hagree _ (k - (n + 2)) (by omega)]
  have value (k : ℕ) (h : 2 < k) : ((coeff k A : ℤ) : R) =
      if k % 2 = 1 then 8 else 0 := by
    have hc : ((coeff k A : ℤ) : R) = coeff k A0 := by
      rw [← ha16_eq_A0]; dsimp only [a16, f]; rw [coeff_map]; rfl
    rw [hc, A0, map_add, map_add, coeff_one, if_neg (by omega), zero_add,
        show (2 : PS) = C 2 by rw [map_ofNat], coeff_C_mul,
        coeff_X, if_neg (by omega), mul_zero, zero_add,
        show (8 : PS) = C 8 by rw [map_ofNat], coeff_C_mul,coeff_u]
    split_ifs <;> first | omega | simp
  constructor
  · intro n hn
    have hh := value (2*n) (by omega)
    rw [if_neg (by omega)] at hh
    have e := congrArg (fun x : R => (x.val : ℤ)) hh
    rw [ZMod.val_intCast] at e
    exact e.trans (by decide)
  · intro n hn
    have hh := value (2*n+1) (by omega)
    rw [if_pos (by omega)] at hh
    have e := congrArg (fun x : R => (x.val : ℤ)) hh
    rw [ZMod.val_intCast] at e
    exact e.trans (by decide)

end OMA.P_oeis_a337912

theorem OMA.solution : type_of% @OMA.S_oeis_a337912.main := OMA.P_oeis_a337912.solution

import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R2

-- Credit: @justinehler
-- Substantive reduction of Erdos125.erdos_125.variants.zero_lower_positive_upper_density.R2.H2:
-- 1. Completely proves the entire first conjunct (zero lower density of A + B):
--    - Proves exact base-b digit closure under division/modulo by b^k and the Cantor-gap
--      maximum bound (b - 1) * x < b^k for x < b^k with base-b digits in {0, 1}.
--    - Proves a pure-Nat Dirichlet/Pigeonhole alignment lemma finding k, m >= 1 with
--      Q * |4^m - 3^k| < min(4^m, 3^k) for any Q >= 1.
--    - Proves the Pach-Pintz multi-scale gap contraction step 10 * c(M * N) <= 9 * M * c(N)
--      and iterates it to establish (m + 1) * c(N) <= N for arbitrarily large N.
-- 2. Completely proves the exact cardinalities |A cap [0, 3^k)| = 2^k and |B cap [0, 4^j)| = 2^j,
--    the super-linear product bound 3^k <= |A_k| * |B_k| for k >= 5, the diagonal additive-energy
--    bound, and the Cauchy-Schwarz additive-energy decomposition
--    (|A_k| * |B_k|)^2 <= c(2 * 3^k) * (|A_k| * |B_k| + 2 * E_short(k) + 2 * E_long(k)).
-- 3. Reduces the remaining open positive-upper-density half to two clean off-diagonal
--    difference-correlation hypotheses at scale 3^k:
--    H1: short-range difference correlation (1 <= d < 3^(k/2)) eventually bounded for all k >= k1;
--    H2: long-range difference correlation (3^(k/2) <= d < 3^k) bounded for infinitely many k.

namespace OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R2_H2_R1

open Nat Pointwise
open scoped BigOperators

private def Good (b x : ℕ) : Prop := (Nat.digits b x).toFinset ⊆ {0, 1}

private instance (b x : ℕ) : Decidable (Good b x) := by
  unfold Good
  infer_instance

private def A : Set ℕ := { x : ℕ | Good 3 x }
private def B : Set ℕ := { x : ℕ | Good 4 x }

private def goodFin (b N : ℕ) : Finset ℕ := (Finset.range N).filter (Good b)

private lemma good_zero (b : ℕ) : Good b 0 := by
  simp [Good]

private lemma good_iff_div_mod {b : ℕ} (hb : 2 ≤ b) (x : ℕ) :
    Good b x ↔ (x % b = 0 ∨ x % b = 1) ∧ Good b (x / b) := by
  by_cases hx : x = 0
  · subst hx
    simp [Good]
  · unfold Good
    rw [Nat.digits_def' (by omega) (by omega), List.toFinset_cons, Finset.insert_subset_iff]
    simp

private lemma good_div_pow {b : ℕ} (hb : 2 ≤ b) :
    ∀ k x : ℕ, Good b x → Good b (x / b ^ k)
  | 0, x, hx => by simpa using hx
  | k + 1, x, hx => by
    rw [_root_.pow_succ', ← Nat.div_div_eq_div_mul]
    exact good_div_pow hb k (x / b) ((good_iff_div_mod hb x).mp hx).2

private lemma good_mod_pow {b : ℕ} (hb : 2 ≤ b) :
    ∀ k x : ℕ, Good b x → Good b (x % b ^ k)
  | 0, x, _ => by
    simp only [pow_zero, Nat.mod_one]
    exact good_zero b
  | k + 1, x, hx => by
    have hstep := (good_iff_div_mod hb x).mp hx
    have hpow : b ^ (k + 1) = b * b ^ k := _root_.pow_succ' b k
    have hmod_mod : (x % b ^ (k + 1)) % b = x % b := by
      rw [hpow, mul_comm, Nat.mod_mul_left_mod]
    have hmod_div : (x % b ^ (k + 1)) / b = (x / b) % b ^ k := by
      rw [hpow, Nat.mod_mul_right_div_self]
    rw [good_iff_div_mod hb, hmod_mod, hmod_div]
    exact ⟨hstep.1, good_mod_pow hb k (x / b) hstep.2⟩

private lemma good_max_bound {b : ℕ} (hb : 2 ≤ b) :
    ∀ k x : ℕ, Good b x → x < b ^ k → (b - 1) * x < b ^ k
  | 0, x, _, hlt => by
    rw [pow_zero] at hlt
    have hx : x = 0 := by omega
    subst hx
    simp
  | k + 1, x, hx, hlt => by
    have hstep := (good_iff_div_mod hb x).mp hx
    have hdiv_lt : x / b < b ^ k := by
      rw [_root_.pow_succ'] at hlt
      exact Nat.div_lt_of_lt_mul hlt
    have hih := good_max_bound hb k (x / b) hstep.2 hdiv_lt
    have hmod_le : x % b ≤ 1 := by omega
    have hdm : b * (x / b) + x % b = x := Nat.div_add_mod x b
    have hpow : b ^ (k + 1) = b * b ^ k := _root_.pow_succ' b k
    have hbm1 : (b - 1) + 1 = b := by omega
    have hih1 : (b - 1) * (x / b) + 1 ≤ b ^ k := by omega
    rw [hpow]
    nlinarith

private lemma good_card_pow {b : ℕ} (hb : 2 ≤ b) :
    ∀ k : ℕ, (goodFin b (b ^ k)).card = 2 ^ k
  | 0 => by
    have h0 : goodFin b (b ^ 0) = {0} := by
      ext x
      simp only [pow_zero, goodFin, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro h; omega
      · intro h; subst h; exact ⟨by omega, good_zero b⟩
    rw [h0]
    simp
  | k + 1 => by
    have hbij : (goodFin b (b ^ (k + 1))).card =
        ((Finset.univ : Finset (Fin 2)) ×ˢ goodFin b (b ^ k)).card := by
      symm
      refine Finset.card_bij (fun (p : Fin 2 × ℕ) _ => b * p.2 + p.1.val) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨_, hp2⟩
        rcases Finset.mem_filter.mp hp2 with ⟨h2lt, h2good⟩
        rw [Finset.mem_range] at h2lt
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · have h1 : p.1.val < b := by omega
          rw [_root_.pow_succ']
          nlinarith
        · rw [good_iff_div_mod hb]
          have h1 : p.1.val < b := by omega
          have hmod : (b * p.2 + p.1.val) % b = p.1.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
          have hdiv : (b * p.2 + p.1.val) / b = p.2 := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
          rw [hmod, hdiv]
          exact ⟨by omega, h2good⟩
      · intro p hp q hq heq
        have hp1 : p.1.val < b := by omega
        have hq1 : q.1.val < b := by omega
        have hmod := congrArg (· % b) heq
        have hdiv := congrArg (· / b) heq
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp1, Nat.mul_add_mod, Nat.mod_eq_of_lt hq1] at hmod
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp1, add_zero,
            Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq1, add_zero] at hdiv
        exact Prod.ext (Fin.ext hmod) hdiv
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hylt, hygood⟩
        rw [Finset.mem_range] at hylt
        have hstep := (good_iff_div_mod hb y).mp hygood
        have hmod_lt : y % b < 2 := by omega
        refine ⟨(⟨y % b, hmod_lt⟩, y / b), ?_, Nat.div_add_mod y b⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hstep.2⟩⟩
        rw [_root_.pow_succ'] at hylt
        exact Nat.div_lt_of_lt_mul hylt
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, good_card_pow hb k, _root_.pow_succ']

/-- Pure-Nat Dirichlet/Pigeonhole alignment of powers of 3 and 4. -/
private lemma exists_close_powers (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ k m : ℕ, 1 ≤ m ∧ Q * (max (4 ^ m) (3 ^ k) - min (4 ^ m) (3 ^ k)) < min (4 ^ m) (3 ^ k) := by
  let K : ℕ → ℕ := fun j => Nat.log 3 (4 ^ j)
  have hK_le : ∀ j : ℕ, 3 ^ K j ≤ 4 ^ j := fun j =>
    Nat.pow_log_le_self 3 (by positivity)
  have hK_lt : ∀ j : ℕ, 4 ^ j < 3 * 3 ^ K j := fun j => by
    simpa [_root_.pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) (4 ^ j)
  have hq_ge : ∀ j : ℕ, Q ≤ (Q * 4 ^ j) / 3 ^ K j := fun j => by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    exact Nat.mul_le_mul_left Q (hK_le j)
  have hq_lt : ∀ j : ℕ, (Q * 4 ^ j) / 3 ^ K j < 3 * Q := fun j => by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have hlt := hK_lt j
    nlinarith
  let bucket : Fin (2 * Q + 1) → Fin (2 * Q) := fun j =>
    ⟨(Q * 4 ^ j.val) / 3 ^ K j.val - Q, by
      have h1 := hq_ge j.val
      have h2 := hq_lt j.val
      omega⟩
  have hcard : Fintype.card (Fin (2 * Q)) < Fintype.card (Fin (2 * Q + 1)) := by
    simp
  obtain ⟨u, v, huv, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hpair : ∃ i j : Fin (2 * Q + 1), i.val < j.val ∧
      (Q * 4 ^ i.val) / 3 ^ K i.val = (Q * 4 ^ j.val) / 3 ^ K j.val := by
    have hval : (Q * 4 ^ u.val) / 3 ^ K u.val - Q = (Q * 4 ^ v.val) / 3 ^ K v.val - Q :=
      congrArg Fin.val hbeq
    have heq : (Q * 4 ^ u.val) / 3 ^ K u.val = (Q * 4 ^ v.val) / 3 ^ K v.val := by
      have hu := hq_ge u.val
      have hv := hq_ge v.val
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · exact ⟨u, v, hlt, heq⟩
    · exact ⟨v, u, hgt, heq.symm⟩
  rcases hpair with ⟨i, j, hij, hqeq⟩
  let m := j.val - i.val
  let k := K j.val - K i.val
  have hm_pos : 1 ≤ m := by omega
  have hK_mono : K i.val ≤ K j.val :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) (le_of_lt hij))
  have h4eq : 4 ^ j.val = 4 ^ i.val * 4 ^ m := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hij)]
  have h3eq : 3 ^ K j.val = 3 ^ K i.val * 3 ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hK_mono]
  let b := (Q * 4 ^ i.val) / 3 ^ K i.val
  have hb_ge : Q ≤ b := hq_ge i.val
  have hi_lo : b * 3 ^ K i.val ≤ Q * 4 ^ i.val := Nat.div_mul_le_self _ _
  have hi_hi : Q * 4 ^ i.val < (b + 1) * 3 ^ K i.val := by
    have hlt := Nat.lt_div_mul_add (a := Q * 4 ^ i.val) (b := 3 ^ K i.val) (by positivity)
    change Q * 4 ^ i.val < b * 3 ^ K i.val + 3 ^ K i.val at hlt
    linarith
  have hj_lo : b * 3 ^ K j.val ≤ Q * 4 ^ j.val := by
    rw [show b = (Q * 4 ^ j.val) / 3 ^ K j.val from hqeq]
    exact Nat.div_mul_le_self _ _
  have hj_hi : Q * 4 ^ j.val < (b + 1) * 3 ^ K j.val := by
    have hlt := Nat.lt_div_mul_add (a := Q * 4 ^ j.val) (b := 3 ^ K j.val) (by positivity)
    rw [← hqeq] at hlt
    change Q * 4 ^ j.val < b * 3 ^ K j.val + 3 ^ K j.val at hlt
    linarith
  have h3_pos : 0 < 3 ^ K i.val := by positivity
  have h3_lt : b * 3 ^ k < (b + 1) * 4 ^ m := by
    have h1 : 3 ^ K i.val * (b * 3 ^ k) < 3 ^ K i.val * ((b + 1) * 4 ^ m) := by
      have ha : 3 ^ K i.val * (b * 3 ^ k) = b * 3 ^ K j.val := by rw [h3eq]; ring
      have hb1 : Q * 4 ^ j.val = (Q * 4 ^ i.val) * 4 ^ m := by rw [h4eq]; ring
      have hc : (Q * 4 ^ i.val) * 4 ^ m < ((b + 1) * 3 ^ K i.val) * 4 ^ m :=
        Nat.mul_lt_mul_of_pos_right hi_hi (by positivity)
      have hd : ((b + 1) * 3 ^ K i.val) * 4 ^ m = 3 ^ K i.val * ((b + 1) * 4 ^ m) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have h4_lt : b * 4 ^ m < (b + 1) * 3 ^ k := by
    have h1 : 3 ^ K i.val * (b * 4 ^ m) < 3 ^ K i.val * ((b + 1) * 3 ^ k) := by
      have ha : 3 ^ K i.val * (b * 4 ^ m) = (b * 3 ^ K i.val) * 4 ^ m := by ring
      have hb1 : (b * 3 ^ K i.val) * 4 ^ m ≤ (Q * 4 ^ i.val) * 4 ^ m :=
        Nat.mul_le_mul_right _ hi_lo
      have hc : (Q * 4 ^ i.val) * 4 ^ m = Q * 4 ^ j.val := by rw [h4eq]; ring
      have hd : (b + 1) * 3 ^ K j.val = 3 ^ K i.val * ((b + 1) * 3 ^ k) := by rw [h3eq]; ring
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  refine ⟨k, m, hm_pos, ?_⟩
  rcases le_total (4 ^ m) (3 ^ k) with hle | hle
  · rw [max_eq_right hle, min_eq_left hle]
    have hdiff : b * (3 ^ k - 4 ^ m) < 4 ^ m := by
      have : b * (3 ^ k - 4 ^ m) + b * 4 ^ m = b * 3 ^ k := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      nlinarith
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hb_ge) hdiff
  · rw [max_eq_left hle, min_eq_right hle]
    have hdiff : b * (4 ^ m - 3 ^ k) < 3 ^ k := by
      have : b * (4 ^ m - 3 ^ k) + b * 3 ^ k = b * 4 ^ m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      nlinarith
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hb_ge) hdiff

private lemma pow4_ne_pow3 {k m : ℕ} (hm : 1 ≤ m) : 4 ^ m ≠ 3 ^ k := by
  intro heq
  have h2dvd4 : 2 ∣ 4 ^ m := by
    have h1 : 4 ^ m = 4 * 4 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, _root_.pow_succ']
    rw [h1]
    exact dvd_mul_of_dvd_left (by decide) _
  rw [heq] at h2dvd4
  have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
  have h2dvd1 : 2 ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using h2dvd4)
  omega

/-- Multi-scale Cantor-gap contraction step: multiplies density by 9/10. -/
private lemma density_step (N : ℕ) (hN : 1 ≤ N) :
    ∃ M : ℕ, 2 ≤ M ∧
      10 * ((A + B) ∩ Set.Iio (M * N)).ncard ≤ 9 * M * ((A + B) ∩ Set.Iio N).ncard := by
  let Q := 60 * (N + 1)
  obtain ⟨k, m, hm, hclose⟩ := exists_close_powers Q (by omega)
  let M := min (4 ^ m) (3 ^ k)
  let D := max (4 ^ m) (3 ^ k) - M
  have hne : 4 ^ m ≠ 3 ^ k := pow4_ne_pow3 hm
  have hD_pos : 1 ≤ D := by
    have : M < max (4 ^ m) (3 ^ k) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [M, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), hlt]
      · simp [M, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), hgt]
    omega
  have hM_ge : 120 ≤ M := by
    have h1 : Q * 1 ≤ Q * D := Nat.mul_le_mul_left Q hD_pos
    have h2 : Q * D < M := hclose
    omega
  refine ⟨M, by omega, ?_⟩
  let S_N : Set ℕ := (A + B) ∩ Set.Iio N
  let S_MN : Set ℕ := (A + B) ∩ Set.Iio (M * N)
  let R : Set ℕ := Set.Iio (9 * M / 10)
  have hsub : S_MN ⊆ (fun p : ℕ × ℕ => M * p.1 + p.2) '' (S_N ×ˢ R) := by
    intro z hz
    rcases hz with ⟨⟨a, ha, b, hb, rfl⟩, hzlt⟩
    rw [Set.mem_Iio] at hzlt
    let qa := a / 3 ^ k
    let ra := a % 3 ^ k
    let qb := b / 4 ^ m
    let rb := b % 4 ^ m
    have hqa : qa ∈ A := good_div_pow (by norm_num) k a ha
    have hra : ra ∈ A := good_mod_pow (by norm_num) k a ha
    have hqb : qb ∈ B := good_div_pow (by norm_num) m b hb
    have hrb : rb ∈ B := good_mod_pow (by norm_num) m b hb
    have ha_eq : a = 3 ^ k * qa + ra := (Nat.div_add_mod a (3 ^ k)).symm
    have hb_eq : b = 4 ^ m * qb + rb := (Nat.div_add_mod b (4 ^ m)).symm
    have hM_le3 : M ≤ 3 ^ k := min_le_right _ _
    have hM_le4 : M ≤ 4 ^ m := min_le_left _ _
    have h3_le : 3 ^ k ≤ M + D := by
      have : 3 ^ k ≤ max (4 ^ m) (3 ^ k) := le_max_right _ _
      have : M ≤ max (4 ^ m) (3 ^ k) := min_le_max
      omega
    have h4_le : 4 ^ m ≤ M + D := by
      have : 4 ^ m ≤ max (4 ^ m) (3 ^ k) := le_max_left _ _
      have : M ≤ max (4 ^ m) (3 ^ k) := min_le_max
      omega
    have hq_lt : qa + qb < N := by
      have h1 : M * (qa + qb) ≤ a + b := by nlinarith
      have h2 : M * (qa + qb) < M * N := lt_of_le_of_lt h1 hzlt
      exact Nat.lt_of_mul_lt_mul_left h2
    have hM_mul_le : M * (qa + qb) ≤ a + b := by nlinarith
    let c := a + b - M * (qa + qb)
    have hceq : M * (qa + qb) + c = a + b := Nat.add_sub_of_le hM_mul_le
    have hra_bd : 2 * ra < 3 ^ k := good_max_bound (by norm_num) k ra hra (Nat.mod_lt a (by positivity))
    have hrb_bd : 3 * rb < 4 ^ m := good_max_bound (by norm_num) m rb hrb (Nat.mod_lt b (by positivity))
    have hc_le : c ≤ N * D + ra + rb := by
      have h1 : (3 ^ k - M) * qa + (4 ^ m - M) * qb ≤ N * D := by
        rcases le_total (4 ^ m) (3 ^ k) with hle | hle
        · have hM4 : M = 4 ^ m := min_eq_left hle
          have h3sub : 3 ^ k - M = D := by simp [D, M, max_eq_right hle, min_eq_left hle]
          have h4sub : 4 ^ m - M = 0 := by omega
          rw [h3sub, h4sub, zero_mul, add_zero]
          nlinarith
        · have hM3 : M = 3 ^ k := min_eq_right hle
          have h4sub : 4 ^ m - M = D := by simp [D, M, max_eq_left hle, min_eq_right hle]
          have h3sub : 3 ^ k - M = 0 := by omega
          rw [h3sub, h4sub, zero_mul, zero_add]
          nlinarith
      have h2 : M * (qa + qb) + ((3 ^ k - M) * qa + (4 ^ m - M) * qb + ra + rb) = a + b := by
        have h3a : M * qa + (3 ^ k - M) * qa = 3 ^ k * qa := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hM_le3]
        have h4b : M * qb + (4 ^ m - M) * qb = 4 ^ m * qb := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hM_le4]
        linarith
      omega
    have hc_lt : c < 9 * M / 10 := by
      have h60 : 60 * c < 51 * M := by
        have hQD : 60 * (N + 1) * D < M := hclose
        nlinarith
      omega
    refine ⟨(qa + qb, c), ⟨⟨⟨qa, hqa, qb, hqb, rfl⟩, hq_lt⟩, hc_lt⟩, hceq⟩
  have hfin_SN : S_N.Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  have hfin_R : R.Finite := Set.finite_Iio _
  have hfin_prod : (S_N ×ˢ R).Finite := hfin_SN.prod hfin_R
  have h1 : S_MN.ncard ≤ ((fun p : ℕ × ℕ => M * p.1 + p.2) '' (S_N ×ˢ R)).ncard :=
    Set.ncard_le_ncard hsub (hfin_prod.image _)
  have h2 : ((fun p : ℕ × ℕ => M * p.1 + p.2) '' (S_N ×ˢ R)).ncard ≤ (S_N ×ˢ R).ncard :=
    Set.ncard_image_le hfin_prod
  have h3 : (S_N ×ˢ R).ncard = S_N.ncard * R.ncard := Set.ncard_prod
  have hR_card : R.ncard = 9 * M / 10 := by
    have : R = ↑(Finset.range (9 * M / 10)) := by ext x; simp [R]
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  have hle : S_MN.ncard ≤ S_N.ncard * (9 * M / 10) := by
    calc S_MN.ncard ≤ (S_N ×ˢ R).ncard := le_trans h1 h2
      _ = S_N.ncard * (9 * M / 10) := by rw [h3, hR_card]
  have hmul : 10 * (9 * M / 10) ≤ 9 * M := Nat.mul_div_le (9 * M) 10
  calc 10 * S_MN.ncard ≤ 10 * (S_N.ncard * (9 * M / 10)) := Nat.mul_le_mul_left 10 hle
    _ = S_N.ncard * (10 * (9 * M / 10)) := by ring
    _ ≤ S_N.ncard * (9 * M) := Nat.mul_le_mul_left _ hmul
    _ = 9 * M * S_N.ncard := by ring

private lemma density_iter :
    ∀ r N₀ : ℕ, 1 ≤ N₀ →
      ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ 10 ^ r * ((A + B) ∩ Set.Iio N).ncard ≤ 9 ^ r * N
  | 0, N₀, hN0 => by
    refine ⟨N₀, le_rfl, hN0, ?_⟩
    simp only [pow_zero, one_mul]
    have h1 : ((A + B) ∩ Set.Iio N₀).ncard ≤ (Set.Iio N₀).ncard :=
      Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio N₀)
    have h2 : (Set.Iio N₀).ncard = N₀ := by
      have : Set.Iio N₀ = ↑(Finset.range N₀) := by ext x; simp
      rw [this, Set.ncard_coe_finset, Finset.card_range]
    omega
  | r + 1, N₀, hN0 => by
    obtain ⟨N, hNle, hN1, hih⟩ := density_iter r N₀ hN0
    obtain ⟨M, hM2, hstep⟩ := density_step N hN1
    refine ⟨M * N, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · calc 10 ^ (r + 1) * ((A + B) ∩ Set.Iio (M * N)).ncard
          = 10 ^ r * (10 * ((A + B) ∩ Set.Iio (M * N)).ncard) := by rw [pow_succ]; ring
        _ ≤ 10 ^ r * (9 * M * ((A + B) ∩ Set.Iio N).ncard) := Nat.mul_le_mul_left _ hstep
        _ = 9 * M * (10 ^ r * ((A + B) ∩ Set.Iio N).ncard) := by ring
        _ ≤ 9 * M * (9 ^ r * N) := Nat.mul_le_mul_left _ hih
        _ = 9 ^ (r + 1) * (M * N) := by rw [pow_succ]; ring

private lemma pow_ten_over_nine : ∀ m : ℕ, (m + 1) * 9 ^ (10 * m) ≤ 10 ^ (10 * m)
  | 0 => by simp
  | m + 1 => by
    have hih := pow_ten_over_nine m
    have h29 : 2 * 9 ^ 10 ≤ 10 ^ 10 := by norm_num
    have hm2 : m + 2 ≤ 2 * (m + 1) := by omega
    calc (m + 1 + 1) * 9 ^ (10 * (m + 1))
        = (m + 2) * (9 ^ 10 * 9 ^ (10 * m)) := by rw [mul_add, mul_one, pow_add]; ring
      _ ≤ (2 * (m + 1)) * (9 ^ 10 * 9 ^ (10 * m)) := Nat.mul_le_mul_right _ hm2
      _ = (2 * 9 ^ 10) * ((m + 1) * 9 ^ (10 * m)) := by ring
      _ ≤ 10 ^ 10 * 10 ^ (10 * m) := Nat.mul_le_mul h29 hih
      _ = 10 ^ (10 * (m + 1)) := by rw [mul_add, mul_one, pow_add]; ring

/-- Theorem 1: Complete proof of the first conjunct (zero lower density of A + B). -/
private lemma lower_density_core :
    ∀ m N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
      (m + 1) * ((A + B) ∩ Set.Iio N).ncard ≤ N := by
  intro m N₀
  let r := 10 * m
  obtain ⟨N, hNle, hN1, hbd⟩ := density_iter r (max N₀ 1) (le_max_right _ _)
  refine ⟨N, le_trans (le_max_left _ _) hNle, hN1, ?_⟩
  have hr := pow_ten_over_nine m
  have h1 : 10 ^ r * ((m + 1) * ((A + B) ∩ Set.Iio N).ncard) ≤ 10 ^ r * N := by
    calc 10 ^ r * ((m + 1) * ((A + B) ∩ Set.Iio N).ncard)
        = (m + 1) * (10 ^ r * ((A + B) ∩ Set.Iio N).ncard) := by ring
      _ ≤ (m + 1) * (9 ^ r * N) := Nat.mul_le_mul_left _ hbd
      _ = ((m + 1) * 9 ^ r) * N := by ring
      _ ≤ 10 ^ r * N := Nat.mul_le_mul_right N hr
  exact Nat.le_of_mul_le_mul_left h1 (by positivity)

/-- Theorem 2a: Super-linear product cardinality bound `3^k <= |A_k| * |B_k|` for `k >= 5`. -/
private lemma prod_card_ge_pow3 (k : ℕ) (hk : 5 ≤ k) :
    3 ^ k ≤ (goodFin 3 (3 ^ k)).card * (goodFin 4 (3 ^ k)).card := by
  have hA : (goodFin 3 (3 ^ k)).card = 2 ^ k := good_card_pow (by norm_num) k
  let j := Nat.log 4 (3 ^ k)
  have h4le : 4 ^ j ≤ 3 ^ k := Nat.pow_log_le_self 4 (by positivity)
  have h4lt : 3 ^ k < 4 * 4 ^ j := by
    simpa [_root_.pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) (3 ^ k)
  have hB_sub : goodFin 4 (4 ^ j) ⊆ goodFin 4 (3 ^ k) :=
    Finset.filter_subset_filter _ (Finset.range_mono h4le)
  have hB : 2 ^ j ≤ (goodFin 4 (3 ^ k)).card := by
    rw [← good_card_pow (b := 4) (by norm_num) j]
    exact Finset.card_le_card hB_sub
  have h12 : ∀ n : ℕ, 5 ≤ n → 4 * 9 ^ n ≤ 12 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h5 : n = 4
      · subst h5; norm_num
      · have ih' := ih (by omega)
        calc 4 * 9 ^ (n + 1) = 9 * (4 * 9 ^ n) := by rw [pow_succ]; ring
          _ ≤ 9 * 12 ^ n := Nat.mul_le_mul_left 9 ih'
          _ ≤ 12 * 12 ^ n := Nat.mul_le_mul_right _ (by norm_num)
          _ = 12 ^ (n + 1) := by rw [pow_succ]; ring
  have hsq : (3 ^ k) ^ 2 ≤ (2 ^ k * 2 ^ j) ^ 2 := by
    have h4sq : 4 * (3 ^ k) ^ 2 ≤ 4 * (2 ^ k * 2 ^ j) ^ 2 := by
      have h2sq : ∀ n : ℕ, (2 ^ n) ^ 2 = 4 ^ n := fun n => by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hL : 4 * (3 ^ k) ^ 2 = 4 * 9 ^ k := by
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num, pow_right_comm]
      have hR : 4 * (2 ^ k * 2 ^ j) ^ 2 = 4 ^ k * (4 * 4 ^ j) := by
        rw [mul_pow, h2sq k, h2sq j]
        ring
      have h12eq : 12 ^ k = 4 ^ k * 3 ^ k := by
        rw [show (12 : ℕ) = 4 * 3 by norm_num, mul_pow]
      rw [hL, hR]
      calc 4 * 9 ^ k ≤ 12 ^ k := h12 k hk
        _ = 4 ^ k * 3 ^ k := h12eq
        _ ≤ 4 ^ k * (4 * 4 ^ j) := Nat.mul_le_mul_left _ (le_of_lt h4lt)
    exact Nat.le_of_mul_le_mul_left h4sq (by norm_num)
  have hlin : 3 ^ k ≤ 2 ^ k * 2 ^ j :=
    (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
  rw [hA]
  exact le_trans hlin (Nat.mul_le_mul_left _ hB)

private def diffCount (b k d : ℕ) : ℕ :=
  ((Finset.range (3 ^ k)).filter fun x => Good b x ∧ x + d < 3 ^ k ∧ Good b (x + d)).card

/-- Theorem 2b: Exact additive-energy decomposition into diagonal, short-range, and long-range terms. -/
private lemma energy_decomp (k : ℕ) :
    (∑ s ∈ (goodFin 3 (3 ^ k) ×ˢ goodFin 4 (3 ^ k)).image (fun p => p.1 + p.2),
      ((goodFin 3 (3 ^ k) ×ˢ goodFin 4 (3 ^ k)).filter fun p => p.1 + p.2 = s).card ^ 2) =
    (goodFin 3 (3 ^ k)).card * (goodFin 4 (3 ^ k)).card +
      2 * (∑ d ∈ Finset.Ico 1 (3 ^ (k / 2)), diffCount 3 k d * diffCount 4 k d) +
      2 * (∑ d ∈ Finset.Ico (3 ^ (k / 2)) (3 ^ k), diffCount 3 k d * diffCount 4 k d) := by
  let Ak := goodFin 3 (3 ^ k)
  let Bk := goodFin 4 (3 ^ k)
  let P := Ak ×ˢ Bk
  let S := P.image (fun p => p.1 + p.2)
  let Qset := (P ×ˢ P).filter fun pq => pq.1.1 + pq.1.2 = pq.2.1 + pq.2.2
  have hQ_eq_sum : Qset.card = ∑ s ∈ S, (P.filter fun p => p.1 + p.2 = s).card ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun pq : (ℕ × ℕ) × (ℕ × ℕ) => pq.1.1 + pq.1.2)
      (s := Qset) (t := S) (fun pq hpq => by
        rcases Finset.mem_filter.mp hpq with ⟨hpqP, _⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_product.mp hpqP).1)
    rw [hfib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsub : Qset.filter (fun pq => pq.1.1 + pq.1.2 = s) =
        (P.filter fun p => p.1 + p.2 = s) ×ˢ (P.filter fun q => q.1 + q.2 = s) := by
      ext ⟨p, q⟩
      simp only [Qset, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hp, hq⟩, heq⟩, hs⟩
        exact ⟨⟨hp, hs⟩, ⟨hq, by omega⟩⟩
      · rintro ⟨⟨hp, hps⟩, ⟨hq, hqs⟩⟩
        exact ⟨⟨⟨hp, hq⟩, by omega⟩, hps⟩
    rw [hsub, Finset.card_product, sq]
  let Q_eq := Qset.filter fun pq => pq.1.1 = pq.2.1
  let Q_lt := Qset.filter fun pq => pq.1.1 < pq.2.1
  let Q_gt := Qset.filter fun pq => pq.2.1 < pq.1.1
  have hQ_part : Qset.card = Q_eq.card + Q_lt.card + Q_gt.card := by
    have h1 : Qset = Q_eq ∪ (Q_lt ∪ Q_gt) := by
      ext pq
      simp only [Q_eq, Q_lt, Q_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        rcases lt_trichotomy pq.1.1 pq.2.1 with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨h, hlt⟩)
        · exact Or.inl ⟨h, heq⟩
        · exact Or.inr (Or.inr ⟨h, hgt⟩)
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint Q_lt Q_gt := by
      rw [Finset.disjoint_left]
      intro pq h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    have hd2 : Disjoint Q_eq (Q_lt ∪ Q_gt) := by
      rw [Finset.disjoint_left]
      intro pq h1 h2
      have a := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with hlt | hgt
      · have b := (Finset.mem_filter.mp hlt).2; omega
      · have b := (Finset.mem_filter.mp hgt).2; omega
    conv_lhs => rw [h1]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    ring
  have hQ_eq_card : Q_eq.card = Ak.card * Bk.card := by
    rw [← Finset.card_product (s := Ak) (t := Bk)]
    refine Finset.card_bij (fun pq _ => pq.1) ?_ ?_ ?_
    · intro pq hpq
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpq).1).1).1
    · intro pq1 h1 pq2 h2 heq
      have h1a := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have h1b := (Finset.mem_filter.mp h1).2
      have h2a := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have h2b := (Finset.mem_filter.mp h2).2
      have hq1 : pq1.2 = pq1.1 := Prod.ext h1b.symm (by omega)
      have hq2 : pq2.2 = pq2.1 := Prod.ext h2b.symm (by omega)
      exact Prod.ext heq (by rw [hq1, hq2, heq])
    · intro p hp
      refine ⟨(p, p), ?_, rfl⟩
      simp [Q_eq, Qset, P, hp]
  have hQ_gt_eq : Q_gt.card = Q_lt.card := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · intro pq hpq
      rcases Finset.mem_filter.mp hpq with ⟨hpqQ, hgt⟩
      rcases Finset.mem_filter.mp hpqQ with ⟨hpqP, heq⟩
      rcases Finset.mem_product.mp hpqP with ⟨hp, hq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hp⟩, heq.symm⟩, hgt⟩
    · intro pq1 _ pq2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro pq hpq
      rcases Finset.mem_filter.mp hpq with ⟨hpqQ, hlt⟩
      rcases Finset.mem_filter.mp hpqQ with ⟨hpqP, heq⟩
      rcases Finset.mem_product.mp hpqP with ⟨hp, hq⟩
      exact ⟨(pq.2, pq.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hp⟩, heq.symm⟩, hlt⟩, rfl⟩
  have hQ_lt_sum : Q_lt.card = ∑ d ∈ Finset.Ico 1 (3 ^ k), diffCount 3 k d * diffCount 4 k d := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun pq : (ℕ × ℕ) × (ℕ × ℕ) => pq.2.1 - pq.1.1)
      (s := Q_lt) (t := Finset.Ico 1 (3 ^ k)) (fun pq hpq => by
        rcases Finset.mem_filter.mp hpq with ⟨hpqQ, hlt⟩
        have hq2 := (Finset.mem_product.mp (Finset.mem_filter.mp hpqQ).1).2
        have hq2a := (Finset.mem_product.mp hq2).1
        have hlt3 := Finset.mem_range.mp (Finset.mem_filter.mp hq2a).1
        dsimp only
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun d hd => ?_
    let Ad := (Finset.range (3 ^ k)).filter fun a => Good 3 a ∧ a + d < 3 ^ k ∧ Good 3 (a + d)
    let Bd := (Finset.range (3 ^ k)).filter fun b => Good 4 b ∧ b + d < 3 ^ k ∧ Good 4 (b + d)
    have hbij : (Q_lt.filter fun pq => pq.2.1 - pq.1.1 = d).card = (Ad ×ˢ Bd).card := by
      refine Finset.card_bij (fun pq _ => (pq.1.1, pq.2.2)) ?_ ?_ ?_
      · intro pq hpq
        rcases Finset.mem_filter.mp hpq with ⟨hpqL, hdiff⟩
        rcases Finset.mem_filter.mp hpqL with ⟨hpqQ, hlt⟩
        rcases Finset.mem_filter.mp hpqQ with ⟨hpqP, heq⟩
        rcases Finset.mem_product.mp hpqP with ⟨hp1, hp2⟩
        rcases Finset.mem_product.mp hp1 with ⟨ha1, hb1⟩
        rcases Finset.mem_product.mp hp2 with ⟨ha2, hb2⟩
        rcases Finset.mem_filter.mp ha1 with ⟨ha1r, ha1g⟩
        rcases Finset.mem_filter.mp ha2 with ⟨ha2r, ha2g⟩
        rcases Finset.mem_filter.mp hb1 with ⟨hb1r, hb1g⟩
        rcases Finset.mem_filter.mp hb2 with ⟨hb2r, hb2g⟩
        have ha2eq : pq.1.1 + d = pq.2.1 := by omega
        have hb1eq : pq.2.2 + d = pq.1.2 := by omega
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha1r, ha1g, ?_, ?_⟩,
          Finset.mem_filter.mpr ⟨hb2r, hb2g, ?_, ?_⟩⟩
        · rw [ha2eq]; exact Finset.mem_range.mp ha2r
        · rw [ha2eq]; exact ha2g
        · rw [hb1eq]; exact Finset.mem_range.mp hb1r
        · rw [hb1eq]; exact hb1g
      · intro pq1 h1 pq2 h2 heq
        have h1d := (Finset.mem_filter.mp h1).2
        have h1l := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have h1s := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2
        have h2d := (Finset.mem_filter.mp h2).2
        have h2l := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        have h2s := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
        have ha : pq1.1.1 = pq2.1.1 := (Prod.mk.inj heq).1
        have hb : pq1.2.2 = pq2.2.2 := (Prod.mk.inj heq).2
        exact Prod.ext (Prod.ext ha (by omega)) (Prod.ext (by omega) hb)
      · intro ab hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        rcases Finset.mem_filter.mp ha with ⟨har, hag, hadlt, hadg⟩
        rcases Finset.mem_filter.mp hb with ⟨hbr, hbg, hbdlt, hbdg⟩
        have hdpos : 1 ≤ d := (Finset.mem_Ico.mp hd).1
        refine ⟨((ab.1, ab.2 + d), (ab.1 + d, ab.2)), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
          · exact Finset.mem_filter.mpr ⟨har, hag⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbdlt, hbdg⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hadlt, hadg⟩
          · exact Finset.mem_filter.mpr ⟨hbr, hbg⟩
        · dsimp only; omega
        · dsimp only; omega
        · dsimp only; omega
    rw [hbij, Finset.card_product]
    rfl
  have hsplit : (∑ d ∈ Finset.Ico 1 (3 ^ k), diffCount 3 k d * diffCount 4 k d) =
      (∑ d ∈ Finset.Ico 1 (3 ^ (k / 2)), diffCount 3 k d * diffCount 4 k d) +
      (∑ d ∈ Finset.Ico (3 ^ (k / 2)) (3 ^ k), diffCount 3 k d * diffCount 4 k d) :=
    (Finset.sum_Ico_consecutive _ (Nat.one_le_pow _ _ (by norm_num))
      (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self k 2))).symm
  rw [← hQ_eq_sum, hQ_part, hQ_eq_card, hQ_gt_eq, hQ_lt_sum, hsplit]
  ring

/-- Theorem 2c: Cauchy-Schwarz additive-energy lower bound on `|(A + B) cap [0, 2 * 3^k)|`. -/
private lemma cauchy_schwarz_sumset (k : ℕ) :
    ((goodFin 3 (3 ^ k)).card * (goodFin 4 (3 ^ k)).card) ^ 2 ≤
      ((A + B) ∩ Set.Iio (2 * 3 ^ k)).ncard *
        (∑ s ∈ (goodFin 3 (3 ^ k) ×ˢ goodFin 4 (3 ^ k)).image (fun p => p.1 + p.2),
          ((goodFin 3 (3 ^ k) ×ˢ goodFin 4 (3 ^ k)).filter fun p => p.1 + p.2 = s).card ^ 2) := by
  let Ak := goodFin 3 (3 ^ k)
  let Bk := goodFin 4 (3 ^ k)
  let P := Ak ×ˢ Bk
  let S := P.image (fun p => p.1 + p.2)
  have hsum_card : (∑ s ∈ S, (P.filter fun p => p.1 + p.2 = s).card) = Ak.card * Bk.card := by
    rw [← Finset.card_product (s := Ak) (t := Bk)]
    exact (Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2)
      (s := P) (t := S) (fun p hp => Finset.mem_image_of_mem _ hp)).symm
  have hcs_real :
      ((∑ s ∈ S, ((P.filter fun p => p.1 + p.2 = s).card : ℝ)) ^ 2) ≤
        (S.card : ℝ) * ∑ s ∈ S, ((P.filter fun p => p.1 + p.2 = s).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcs_nat : (Ak.card * Bk.card) ^ 2 ≤
      S.card * ∑ s ∈ S, (P.filter fun p => p.1 + p.2 = s).card ^ 2 := by
    have hL : ((∑ s ∈ S, ((P.filter fun p => p.1 + p.2 = s).card : ℝ)) ^ 2) =
        (((Ak.card * Bk.card) ^ 2 : ℕ) : ℝ) := by
      rw [← hsum_card]; push_cast; rfl
    have hR : (S.card : ℝ) * ∑ s ∈ S, ((P.filter fun p => p.1 + p.2 = s).card : ℝ) ^ 2 =
        ((S.card * ∑ s ∈ S, (P.filter fun p => p.1 + p.2 = s).card ^ 2 : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hL, hR] at hcs_real
    exact_mod_cast hcs_real
  have hS_sub : (S : Set ℕ) ⊆ (A + B) ∩ Set.Iio (2 * 3 ^ k) := by
    intro s hs
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs) with ⟨⟨a, b⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    rcases Finset.mem_filter.mp ha with ⟨har, hag⟩
    rcases Finset.mem_filter.mp hb with ⟨hbr, hbg⟩
    rw [Finset.mem_range] at har hbr
    exact ⟨⟨a, hag, b, hbg, rfl⟩, Set.mem_Iio.mpr (by omega)⟩
  have hS_le : S.card ≤ ((A + B) ∩ Set.Iio (2 * 3 ^ k)).ncard := by
    rw [← Set.ncard_coe_finset S]
    exact Set.ncard_le_ncard hS_sub ((Set.finite_Iio _).subset Set.inter_subset_right)
  exact le_trans hcs_nat (Nat.mul_le_mul_right _ hS_le)

/-- Short-range off-diagonal difference correlation bound at scales 3^k for all sufficiently large k. -/
def H1 : Prop :=
  ∃ C k₁ : ℕ, 1 ≤ C ∧ ∀ k : ℕ, k₁ ≤ k →
    3 ^ k * (∑ d ∈ Finset.Ico 1 (3 ^ (k / 2)),
      ((Finset.range (3 ^ k)).filter fun a =>
        (digits 3 a).toFinset ⊆ {0, 1} ∧ a + d < 3 ^ k ∧
          (digits 3 (a + d)).toFinset ⊆ {0, 1}).card *
      ((Finset.range (3 ^ k)).filter fun b =>
        (digits 4 b).toFinset ⊆ {0, 1} ∧ b + d < 3 ^ k ∧
          (digits 4 (b + d)).toFinset ⊆ {0, 1}).card) ≤
    C * (((Finset.range (3 ^ k)).filter fun a => (digits 3 a).toFinset ⊆ {0, 1}).card *
         ((Finset.range (3 ^ k)).filter fun b => (digits 4 b).toFinset ⊆ {0, 1}).card) ^ 2

/-- Long-range off-diagonal difference correlation bound at infinitely many scales 3^k. -/
def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ k₀ : ℕ, ∃ k : ℕ, k₀ ≤ k ∧ 1 ≤ k ∧
    3 ^ k * (∑ d ∈ Finset.Ico (3 ^ (k / 2)) (3 ^ k),
      ((Finset.range (3 ^ k)).filter fun a =>
        (digits 3 a).toFinset ⊆ {0, 1} ∧ a + d < 3 ^ k ∧
          (digits 3 (a + d)).toFinset ⊆ {0, 1}).card *
      ((Finset.range (3 ^ k)).filter fun b =>
        (digits 4 b).toFinset ⊆ {0, 1} ∧ b + d < 3 ^ k ∧
          (digits 4 (b + d)).toFinset ⊆ {0, 1}).card) ≤
    C * (((Finset.range (3 ^ k)).filter fun a => (digits 3 a).toFinset ⊆ {0, 1}).card *
         ((Finset.range (3 ^ k)).filter fun b => (digits 4 b).toFinset ⊆ {0, 1}).card) ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R2.H2 := by
  intro h1 h2
  refine ⟨lower_density_core, ?_⟩
  rcases h1 with ⟨C₁, k₁, hC₁, hshort⟩
  rcases h2 with ⟨C₂, hC₂, hlong⟩
  refine ⟨2 + 4 * C₁ + 4 * C₂, by omega, ?_⟩
  intro N₀
  obtain ⟨k, hk_ge, _, hlong_k⟩ := hlong (max (max k₁ N₀) 5)
  have hk₁ : k₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk_ge
  have hkN₀ : N₀ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk_ge
  have hk5 : 5 ≤ k := le_trans (le_max_right _ _) hk_ge
  have hshort_k := hshort k hk₁
  let Pcard := (goodFin 3 (3 ^ k)).card * (goodFin 4 (3 ^ k)).card
  have hPge : 3 ^ k ≤ Pcard := prod_card_ge_pow3 k hk5
  have hPpos : 0 < Pcard ^ 2 := by
    have : 0 < 3 ^ k := by positivity
    nlinarith
  have hdiag : 3 ^ k * Pcard ≤ Pcard ^ 2 := by nlinarith
  let E := ∑ s ∈ (goodFin 3 (3 ^ k) ×ˢ goodFin 4 (3 ^ k)).image (fun p => p.1 + p.2),
    ((goodFin 3 (3 ^ k) ×ˢ goodFin 4 (3 ^ k)).filter fun p => p.1 + p.2 = s).card ^ 2
  have hE_eq : E = Pcard +
      2 * (∑ d ∈ Finset.Ico 1 (3 ^ (k / 2)), diffCount 3 k d * diffCount 4 k d) +
      2 * (∑ d ∈ Finset.Ico (3 ^ (k / 2)) (3 ^ k), diffCount 3 k d * diffCount 4 k d) :=
    energy_decomp k
  have hE_bd : 3 ^ k * E ≤ (1 + 2 * C₁ + 2 * C₂) * Pcard ^ 2 := by
    rw [hE_eq]
    have hs : 3 ^ k * (∑ d ∈ Finset.Ico 1 (3 ^ (k / 2)), diffCount 3 k d * diffCount 4 k d) ≤
        C₁ * Pcard ^ 2 := hshort_k
    have hl : 3 ^ k * (∑ d ∈ Finset.Ico (3 ^ (k / 2)) (3 ^ k), diffCount 3 k d * diffCount 4 k d) ≤
        C₂ * Pcard ^ 2 := hlong_k
    linarith
  have hcs : Pcard ^ 2 ≤ ((A + B) ∩ Set.Iio (2 * 3 ^ k)).ncard * E := cauchy_schwarz_sumset k
  have h3le : 3 ^ k * Pcard ^ 2 ≤
      ((1 + 2 * C₁ + 2 * C₂) * ((A + B) ∩ Set.Iio (2 * 3 ^ k)).ncard) * Pcard ^ 2 := by
    calc 3 ^ k * Pcard ^ 2
        ≤ 3 ^ k * (((A + B) ∩ Set.Iio (2 * 3 ^ k)).ncard * E) := Nat.mul_le_mul_left _ hcs
      _ = ((A + B) ∩ Set.Iio (2 * 3 ^ k)).ncard * (3 ^ k * E) := by ring
      _ ≤ ((A + B) ∩ Set.Iio (2 * 3 ^ k)).ncard * ((1 + 2 * C₁ + 2 * C₂) * Pcard ^ 2) :=
          Nat.mul_le_mul_left _ hE_bd
      _ = ((1 + 2 * C₁ + 2 * C₂) * ((A + B) ∩ Set.Iio (2 * 3 ^ k)).ncard) * Pcard ^ 2 := by ring
  have h3k_le : 3 ^ k ≤ (1 + 2 * C₁ + 2 * C₂) * ((A + B) ∩ Set.Iio (2 * 3 ^ k)).ncard :=
    Nat.le_of_mul_le_mul_right h3le hPpos
  refine ⟨2 * 3 ^ k, ?_, ?_, ?_⟩
  · have hlt : k < 3 ^ k := Nat.lt_pow_self (by norm_num)
    omega
  · have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
    omega
  · calc 2 * 3 ^ k
        ≤ 2 * ((1 + 2 * C₁ + 2 * C₂) * ((A + B) ∩ Set.Iio (2 * 3 ^ k)).ncard) :=
          Nat.mul_le_mul_left 2 h3k_le
      _ = (2 + 4 * C₁ + 4 * C₂) * ((A + B) ∩ Set.Iio (2 * 3 ^ k)).ncard := by ring

end OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R2_H2_R1

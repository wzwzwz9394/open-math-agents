import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Unconstrained half-vector anti-palindromic splitting reduction for MathOverflow 503713.

This reduction collapses the palindromic Cayley-Alexander splitting problem
OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3
from a degree-2n palindromic integer polynomial B with B(0) != 0 and product (X - 1) * B
down to a single unconstrained (n + 1)-tuple of integers c : Fin (n + 1) -> Z with positive
initial entry c 0 > 0 such that the anti-palindromic shift polynomial
  X^(n + 1) + sum_{k = 0}^n c_k * (X^k - X^(2*n + 1 - k))
splits completely over Q.

Algebraically, the palindromic block sums E_k(X) = sum_{j = k}^{2*n - k} X^j form a Z-basis
for palindromic integer polynomials of degree at most 2*n and telescope under multiplication
by (X - 1) to X^(2*n + 1 - k) - X^k. Conversely, the reciprocal involution B -> -(B + X^n)
reverses W = X^(n + 1) + (X - 1) * B, preserves palindromicity and rational splitting, and
flips the sign of B(0), so one may normalize c_0 = -B(0) > 0 without loss of generality.

This reduction splits the target into two hypotheses:
  H1: Palindromic block-sum lifting from any half-vector c : Fin (n + 1) -> Z to a degree-2n
      palindromic integer polynomial B with B(0) = -c 0 and exact anti-palindromic shift.
  H2: Positive-leading unconstrained half-vector anti-palindromic splitting for every n > 2.

The companion theorem necessary proves that any solution to the palindromic Cayley-Alexander
target yields a positive-leading half-vector c satisfying H2, certifying losslessness.
-/

namespace OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
open Polynomial Finset

private noncomputable def uRevP {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff (d - k)) * X ^ k

private theorem coeff_uRevP {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) (k : ℕ) :
    (uRevP d p).coeff k = if k ≤ d then p.coeff (d - k) else 0 := by
  dsimp [uRevP]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hle
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]

private theorem uRevP_add {R : Type*} [CommRing R] (d : ℕ) (p q : Polynomial R) :
    uRevP d (p + q) = uRevP d p + uRevP d q := by
  ext k
  simp only [coeff_uRevP, Polynomial.coeff_add]
  split_ifs <;> ring

private theorem uRevP_C_mul {R : Type*} [CommRing R] (d : ℕ) (a : R) (p : Polynomial R) :
    uRevP d (C a * p) = C a * uRevP d p := by
  ext k
  simp only [coeff_uRevP, Polynomial.coeff_C_mul]
  split_ifs <;> ring

private theorem uRevP_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (d : ℕ)
    (f : ι → Polynomial R) :
    uRevP d (∑ i ∈ s, f i) = ∑ i ∈ s, uRevP d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext k
    simp [coeff_uRevP]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, uRevP_add, ih]

private theorem uRevP_X_pow_le {R : Type*} [CommRing R] (d k : ℕ) (hk : k ≤ d) :
    uRevP d (X ^ k : Polynomial R) = X ^ (d - k) := by
  ext j
  rw [coeff_uRevP, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  split_ifs <;> first | rfl | omega

private theorem uRevP_mul {R : Type*} [CommRing R] (d₁ d₂ : ℕ) (p q : Polynomial R)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    uRevP (d₁ + d₂) (p * q) = uRevP d₁ p * uRevP d₂ q := by
  have hp' : p = ∑ i ∈ Finset.range (d₁ + 1), C (p.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  have hq' : q = ∑ j ∈ Finset.range (d₂ + 1), C (q.coeff j) * X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq)
  conv_lhs => rw [hp', hq', Finset.sum_mul_sum]
  rw [uRevP_sum]
  have hterm : ∀ i ∈ Finset.range (d₁ + 1),
      uRevP (d₁ + d₂)
          (∑ j ∈ Finset.range (d₂ + 1), (C (p.coeff i) * X ^ i) * (C (q.coeff j) * X ^ j)) =
      ∑ j ∈ Finset.range (d₂ + 1),
        (C (p.coeff i) * X ^ (d₁ - i)) * (C (q.coeff j) * X ^ (d₂ - j)) := by
    intro i hi
    have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [uRevP_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : (C (p.coeff i) * X ^ i) * (C (q.coeff j) * X ^ j) =
        C (p.coeff i * q.coeff j) * X ^ (i + j) := by
      rw [map_mul, pow_add]; ring
    rw [hmul, uRevP_C_mul, uRevP_X_pow_le (d₁ + d₂) (i + j) (by omega)]
    rw [map_mul, show d₁ + d₂ - (i + j) = (d₁ - i) + (d₂ - j) by omega, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul_sum]
  congr 1
  · conv_rhs => rw [hp']
    rw [uRevP_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [uRevP_C_mul, uRevP_X_pow_le d₁ i hi']
  · conv_rhs => rw [hq']
    rw [uRevP_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [uRevP_C_mul, uRevP_X_pow_le d₂ j hj']

private theorem uRevP_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (p : Polynomial R) :
    (uRevP d p).map f = uRevP d (p.map f) := by
  ext k
  simp only [Polynomial.coeff_map, coeff_uRevP]
  split_ifs <;> simp

private theorem uRevP_splits_Q_of_eval_zero_ne (m : ℕ) (g : Polynomial ℤ)
    (hg_deg : g.natDegree ≤ m) (hg_ev0 : g.eval 0 ≠ 0) (hg_top : g.coeff m ≠ 0)
    (hg_split : (g.map (Int.castRingHom ℚ)).Splits) :
    ((uRevP m g).map (Int.castRingHom ℚ)).Splits := by
  let gQ : Polynomial ℚ := g.map (Int.castRingHom ℚ)
  have hgQ_deg : gQ.natDegree = m := by
    dsimp [gQ]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    exact le_antisymm hg_deg (Polynomial.le_natDegree_of_ne_zero hg_top)
  have hgQ_ne : gQ ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff m) h0
    simp only [gQ, Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom] at hc
    exact hg_top (by simpa using hc)
  have hgQ_ev0 : gQ.eval 0 ≠ 0 := by
    dsimp [gQ]
    rw [show (0 : ℚ) = ((0 : ℤ) : ℚ) by norm_num, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    simpa using hg_ev0
  have hcard : gQ.roots.card = m := by
    rw [← hg_split.natDegree_eq_card_roots, hgQ_deg]
  have hprod : gQ = C gQ.leadingCoeff * (gQ.roots.map fun r => X - C r).prod :=
    hg_split.eq_prod_roots
  have hms_deg : ∀ t : Multiset ℚ, (t.map fun r => X - C r).prod.natDegree ≤ t.card := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons b u ihu =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      exact Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_X_sub_C]; omega)
  have hrev_ms : ∀ s : Multiset ℚ,
      uRevP s.card (s.map fun r => X - C r).prod = (s.map fun r => 1 - C r * X).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      ext k
      cases k <;> simp [coeff_uRevP, Polynomial.coeff_one]
    | cons a s ih =>
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.map_cons,
        Multiset.prod_cons, Multiset.prod_cons, add_comm,
        uRevP_mul 1 s.card (X - C a) (s.map fun r => X - C r).prod
          (by rw [Polynomial.natDegree_X_sub_C]) (hms_deg s), ih]
      congr 1
      ext k
      rw [coeff_uRevP]
      rcases k with _ | _ | k <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
  rw [uRevP_map]
  change (uRevP m gQ).Splits
  have hrev_eq : uRevP m gQ = C gQ.leadingCoeff * (gQ.roots.map fun r => 1 - C r * X).prod := by
    calc
      uRevP m gQ = uRevP gQ.roots.card gQ := by rw [hcard]
      _ = uRevP gQ.roots.card (C gQ.leadingCoeff * (gQ.roots.map fun r => X - C r).prod) :=
            congrArg (uRevP gQ.roots.card) hprod
      _ = C gQ.leadingCoeff * uRevP gQ.roots.card (gQ.roots.map fun r => X - C r).prod :=
            uRevP_C_mul _ _ _
      _ = C gQ.leadingCoeff * (gQ.roots.map fun r => 1 - C r * X).prod := by rw [hrev_ms]
  rw [hrev_eq]
  refine (Polynomial.Splits.C _).mul (Polynomial.Splits.multisetProd fun p hp => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
  have hr0 : r ≠ 0 := by
    intro h0
    have hrt : gQ.IsRoot r := (Polynomial.mem_roots hgQ_ne).mp hr
    rw [h0] at hrt
    exact hgQ_ev0 hrt
  have hlin : (1 - C r * X : Polynomial ℚ) = C (-r) * (X - C r⁻¹) := by
    rw [mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ hr0]
    simp only [map_neg, map_one]
    ring
  rw [hlin]
  exact (Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)

/-- Palindromic block-sum lifting: any integer half-vector c : Fin (n + 1) -> Z lifts to a
palindromic integer polynomial B of degree at most 2*n with B(0) = -c 0 such that
(X - 1) * B equals the anti-palindromic shift sum sum_k c_k * (X^k - X^(2*n + 1 - k)). -/
def H1 : Prop :=
  ∀ (n : ℕ) (c : Fin (n + 1) → ℤ),
    ∃ B : Polynomial ℤ,
      B.natDegree ≤ 2 * n ∧
      B.eval 0 = -c ⟨0, Nat.zero_lt_succ n⟩ ∧
      (∀ m : ℕ, m ≤ 2 * n → B.coeff (2 * n - m) = B.coeff m) ∧
      X ^ (n + 1) + (X - 1) * B =
        X ^ (n + 1) +
          ∑ k : Fin (n + 1), C (c k) * (X ^ k.1 - X ^ (2 * n + 1 - k.1))

/-- Positive-leading unconstrained half-vector anti-palindromic splitting: for every n > 2
there exists an unconstrained (n + 1)-tuple of integers c with c 0 > 0 such that
X^(n + 1) + sum_{k = 0}^n c_k * (X^k - X^(2*n + 1 - k)) splits completely over Q. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ c : Fin (n + 1) → ℤ,
      0 < c ⟨0, Nat.zero_lt_succ n⟩ ∧
      ((X ^ (n + 1) +
        ∑ k : Fin (n + 1), C (c k) * (X ^ k.1 - X ^ (2 * n + 1 - k.1))).map
          (Int.castRingHom ℚ)).Splits

theorem main :
    H1 → H2 →
      OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 n hn
  obtain ⟨c, hc0, hsplit⟩ := h2 n hn
  obtain ⟨B, hBdeg, hB0, hBpal, hBeq⟩ := h1 n c
  refine ⟨B, hBdeg, ?_, hBpal, ?_⟩
  · omega
  · rw [hBeq]
    exact hsplit

theorem necessary :
    OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 → H2 := by
  intro htarget n hn
  obtain ⟨B, hBdeg, hB0, hBpal, hWsplit⟩ := htarget n hn
  have hnorm : ∃ B' : Polynomial ℤ,
      B'.natDegree ≤ 2 * n ∧
      B'.eval 0 < 0 ∧
      (∀ m : ℕ, m ≤ 2 * n → B'.coeff (2 * n - m) = B'.coeff m) ∧
      ((X ^ (n + 1) + (X - 1) * B').map (Int.castRingHom ℚ)).Splits := by
    rcases lt_or_gt_of_ne hB0 with hlt | hgt
    · exact ⟨B, hBdeg, hlt, hBpal, hWsplit⟩
    · let B' : Polynomial ℤ := -(B + X ^ n)
      have hB'deg : B'.natDegree ≤ 2 * n := by
        dsimp [B']
        rw [Polynomial.natDegree_neg]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le hBdeg ?_)
        simp
        omega
      have hB'0 : B'.eval 0 < 0 := by
        dsimp [B']
        simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow (by omega : n ≠ 0), add_zero]
        omega
      have hB'pal : ∀ m : ℕ, m ≤ 2 * n → B'.coeff (2 * n - m) = B'.coeff m := by
        intro m hm
        dsimp [B']
        simp only [Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_X_pow]
        rw [hBpal m hm]
        have hiff : 2 * n - m = n ↔ m = n := by omega
        by_cases heq : m = n
        · rw [if_pos (hiff.mpr heq), if_pos heq]
        · rw [if_neg (fun h => heq (hiff.mp h)), if_neg heq]
      let W : Polynomial ℤ := X ^ (n + 1) + (X - 1) * B
      have hXm1_deg : (X - 1 : Polynomial ℤ).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have hWdeg : W.natDegree ≤ 2 * n + 1 := by
        dsimp [W]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp; omega) ?_)
        exact Polynomial.natDegree_mul_le.trans (by omega)
      have hW0 : W.eval 0 ≠ 0 := by
        dsimp [W]
        simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
          zero_pow (by omega : n + 1 ≠ 0), zero_add, zero_sub, neg_one_mul, neg_ne_zero]
        exact hB0
      have hWtop : W.coeff (2 * n + 1) ≠ 0 := by
        dsimp [W]
        have hmul_sub : (X - 1 : Polynomial ℤ) * B = X * B - B := by ring
        rw [hmul_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
          Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < 2 * n + 1), sub_zero,
          show 2 * n = 2 * n - 0 by omega, hBpal 0 (Nat.zero_le _),
          Polynomial.coeff_zero_eq_eval_zero]
        exact hB0
      have hBrev : uRevP (2 * n) B = B := by
        ext k
        rw [coeff_uRevP]
        split_ifs with hle
        · exact hBpal k hle
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      have hW'eq : X ^ (n + 1) + (X - 1) * B' = uRevP (2 * n + 1) W := by
        dsimp [W, B']
        rw [uRevP_add]
        have h1' : uRevP (2 * n + 1) (X ^ (n + 1) : Polynomial ℤ) = X ^ n := by
          rw [uRevP_X_pow_le (2 * n + 1) (n + 1) (by omega), show 2 * n + 1 - (n + 1) = n by omega]
        have hXm1_rev : uRevP 1 (X - 1 : Polynomial ℤ) = 1 - X := by
          ext k
          rw [coeff_uRevP]
          rcases k with _ | _ | k <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]
        have h2' : uRevP (2 * n + 1) ((X - 1) * B) = (1 - X) * B := by
          rw [show 2 * n + 1 = 1 + 2 * n by omega,
            uRevP_mul 1 (2 * n) (X - 1) B hXm1_deg hBdeg, hXm1_rev, hBrev]
        rw [h1', h2']
        ring
      have hW'split : ((X ^ (n + 1) + (X - 1) * B').map (Int.castRingHom ℚ)).Splits := by
        rw [hW'eq]
        exact uRevP_splits_Q_of_eval_zero_ne (2 * n + 1) W hWdeg hW0 hWtop hWsplit
      exact ⟨B', hB'deg, hB'0, hB'pal, hW'split⟩
  obtain ⟨B', hB'deg, hB'0, hB'pal, hW'split⟩ := hnorm
  let c : Fin (n + 1) → ℤ := fun k =>
    if k.1 = 0 then -B'.coeff 0 else B'.coeff (k.1 - 1) - B'.coeff k.1
  have hc0 : 0 < c ⟨0, Nat.zero_lt_succ n⟩ := by
    dsimp [c]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    omega
  have hsum_eq : (X - 1 : Polynomial ℤ) * B' =
      ∑ k : Fin (n + 1), C (c k) * (X ^ k.1 - X ^ (2 * n + 1 - k.1)) := by
    have hmul_sub : (X - 1 : Polynomial ℤ) * B' = X * B' - B' := by ring
    rw [hmul_sub]
    ext m
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ k : Fin (n + 1),
        (C (c k) * (X ^ k.1 - X ^ (2 * n + 1 - k.1))).coeff m =
          c k * ((if m = k.1 then 1 else 0) - (if m = 2 * n + 1 - k.1 then 1 else 0)) := by
      intro k
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_X_pow]
    simp_rw [hterm]
    by_cases hm1 : m ≤ n
    · let km : Fin (n + 1) := ⟨m, by omega⟩
      rw [Finset.sum_eq_single km]
      · simp only [km, ↓reduceIte, show m ≠ 2 * n + 1 - m by omega, sub_zero, mul_one]
        cases m with
        | zero =>
          simp only [c, ↓reduceIte, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub]
        | succ j =>
          simp only [c, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_sub,
            Polynomial.coeff_X_mul]
      · intro k _ hkne
        have hkv : k.1 ≠ m := fun h => hkne (Fin.ext h)
        rw [if_neg hkv.symm, if_neg (by omega), sub_self, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ km) hmem
    · by_cases hm2 : m ≤ 2 * n + 1
      · let km : Fin (n + 1) := ⟨2 * n + 1 - m, by omega⟩
        rw [Finset.sum_eq_single km]
        · have hne1 : m ≠ km.1 := by dsimp [km]; omega
          have heq2 : m = 2 * n + 1 - km.1 := by dsimp [km]; omega
          rw [if_neg hne1, if_pos heq2, zero_sub, mul_neg_one]
          by_cases hmtop : m = 2 * n + 1
          · subst hmtop
            simp only [km, Nat.sub_self, c, ↓reduceIte, neg_neg, Polynomial.coeff_sub,
              Polynomial.coeff_X_mul,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B'.natDegree < 2 * n + 1),
              sub_zero]
            have hpal0 := hB'pal 0 (Nat.zero_le _)
            simpa using hpal0
          · have hkm_pos : km.1 ≠ 0 := by dsimp [km]; omega
            have hm_pos : 1 ≤ m := by omega
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            simp only [c, hkm_pos, ↓reduceIte, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
            have h1' : B'.coeff (km.1 - 1) = B'.coeff (j + 1) := by
              have hle : j + 1 ≤ 2 * n := by omega
              have hsub : 2 * n - (j + 1) = km.1 - 1 := by dsimp [km]; omega
              rw [← hsub]
              exact hB'pal (j + 1) hle
            have h2' : B'.coeff km.1 = B'.coeff j := by
              have hle : j ≤ 2 * n := by omega
              have hsub : 2 * n - j = km.1 := by dsimp [km]; omega
              rw [← hsub]
              exact hB'pal j hle
            rw [h1', h2']
            ring
        · intro k _ hkne
          have hkv : k.1 ≠ 2 * n + 1 - m := fun h => hkne (Fin.ext h)
          rw [if_neg (by omega), if_neg (by omega), sub_self, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ km) hmem
      · rw [Finset.sum_eq_zero]
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B'.natDegree < j),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B'.natDegree < j + 1), sub_self]
        · intro k _
          rw [if_neg (by omega), if_neg (by omega), sub_self, mul_zero]
  refine ⟨c, hc0, ?_⟩
  rw [← hsum_eq]
  exact hW'split

end OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

import OMAReductions.R_wp_agrawal_s_conjecture_R2_H1_R1_H1_R1
import Mathlib

/-! Proof of `wp-agrawal-s-conjecture.R2.H1.R1.H1.R1.H1` via harmonic residue sums modulo `p`. -/

/-!
# Proof of `AgrawalConjecture.agrawal_conjecture.R2.H2.R2.H1.R1.H1`

For primes `p ≤ 300`, odd primes `q`, and `k > 0` with `p.Coprime q` and
`q ^ (p - 1) ≡ 1 [MOD p ^ 2]`, the congruence `(X - 1) ^ p ≡ X ^ p - 1 (mod X ^ (q ^ k) - 1, p ^ 2)`
forces `q ^ k < p` and vanishing of the harmonic sums `∑_{1 ≤ j < p, j % (q ^ k) = t} j⁻¹` mod `p`
for all `t < q ^ k`. A certified kernel check over all Wieferich pairs `(p, q)` with `3 ≤ q < p ≤ 300`
eliminates every case except `q = 3 ∧ k = 1`.
-/

namespace OMA.Proof_Agrawal_R2_H1_R1_H1

open Polynomial

private theorem coeff_sub_one_pow {R : Type*} [CommRing R] (n j : ℕ) :
    ((X - 1 : R[X]) ^ n).coeff j =
      if j ≤ n then (-1 : R) ^ (n - j) * (n.choose j : R) else 0 := by
  rw [sub_eq_add_neg, add_pow]
  simp only [finsetSum_coeff]
  have hterm : ∀ m : ℕ, ((X : R[X]) ^ m * (-1 : R[X]) ^ (n - m) * (n.choose m : R[X])).coeff j =
      if m = j then (-1 : R) ^ (n - m) * (n.choose m : R) else 0 := by
    intro m
    have h1 : (-1 : R[X]) ^ (n - m) = C ((-1 : R) ^ (n - m)) := by simp
    have h2 : (n.choose m : R[X]) = C (n.choose m : R) := by simp
    rw [h1, h2, mul_assoc, ← C_mul, mul_comm (X ^ m), coeff_C_mul_X_pow]
    by_cases hmj : j = m
    · subst hmj; simp
    · have hne : m ≠ j := fun h => hmj h.symm
      simp [hmj, hne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

private theorem modCoeffSum_mul_X_pow_sub_one {R : Type*} [CommRing R]
    (Q : R[X]) (r t M : ℕ) (_hr : 0 < r) (ht : t < r) (hM : Q.natDegree < M * r + t) :
    ∑ i ∈ Finset.range (M + 1), (((X : R[X]) ^ r - 1) * Q).coeff (i * r + t) = 0 := by
  have hsplit : ∀ i : ℕ, (((X : R[X]) ^ r - 1) * Q).coeff (i * r + t) =
      ((X : R[X]) ^ r * Q).coeff (i * r + t) - Q.coeff (i * r + t) := by
    intro i
    rw [sub_mul, one_mul, coeff_sub]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hshift : ∑ i ∈ Finset.range (M + 1), ((X : R[X]) ^ r * Q).coeff (i * r + t) =
      ∑ i ∈ Finset.range M, Q.coeff (i * r + t) := by
    rw [Finset.sum_range_succ']
    have h0 : ((X : R[X]) ^ r * Q).coeff (0 * r + t) = 0 := by
      simp only [zero_mul, zero_add, coeff_X_pow_mul']
      simp [Nat.not_le.mpr ht]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hge : r ≤ (i + 1) * r + t := by nlinarith
    have hsub : (i + 1) * r + t - r = i * r + t := by
      have : (i + 1) * r + t = i * r + t + r := by ring
      omega
    rw [coeff_X_pow_mul', if_pos hge, hsub]
  rw [hshift, Finset.sum_range_succ]
  have hlast : Q.coeff (M * r + t) = 0 := coeff_eq_zero_of_natDegree_lt hM
  rw [hlast, add_zero, sub_self]

private theorem coeff_P_eq {p j : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    (((X - 1 : (ZMod (p ^ 2))[X]) ^ p - (X ^ p - 1)).coeff j) =
      if 1 ≤ j ∧ j < p then (-1 : ZMod (p ^ 2)) ^ (p - j) * (p.choose j : ZMod (p ^ 2)) else 0 := by
  rw [coeff_sub, coeff_sub_one_pow, coeff_sub, coeff_X_pow, coeff_one]
  have hp2 : 2 ≤ p := hp.two_le
  have hp_odd : Odd p := hp.odd_of_ne_two hodd
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos (Nat.zero_le p), if_neg (by omega : ¬ (0 = p)), if_pos rfl,
      if_neg (by omega : ¬ (1 ≤ 0 ∧ 0 < p))]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, hp_odd.neg_one_pow]
    ring
  · by_cases hjp : j = p
    · subst hjp
      simp [hj0]
    · by_cases hlt : j < p
      · have hle : j ≤ p := le_of_lt hlt
        have h1 : 1 ≤ j := by omega
        simp [hle, h1, hlt, hj0, hjp]
      · have hnle : ¬ j ≤ p := by omega
        simp [hnle, hlt, hj0, hjp]

private theorem choose_pred_mod_prime {p : ℕ} (hp : p.Prime) :
    ∀ j, j < p → (((p - 1).choose j : ℕ) : ZMod p) = (-1 : ZMod p) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hlt
    have hp1 : 1 ≤ p := by have := hp.two_le; omega
    have hpas : (p - 1).choose j + (p - 1).choose (j + 1) = p.choose (j + 1) := by
      have h := Nat.choose_succ_succ (p - 1) j
      simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hp1] at h
      exact h.symm
    have hdvd : p ∣ p.choose (j + 1) := hp.dvd_choose_self (by omega) hlt
    have hzero : ((p.choose (j + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hcast : (((p - 1).choose j : ℕ) : ZMod p) + (((p - 1).choose (j + 1) : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, hpas, hzero]
    rw [ih (by omega)] at hcast
    rw [pow_succ']
    linear_combination hcast

private theorem mul_p_eq_of_zmod_eq {p : ℕ} {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) :
    (p : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (b : ZMod (p ^ 2)) := by
  have hdvd : (p : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
  rcases hdvd with ⟨c, hc⟩
  have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) * (a - b) := by
    refine ⟨c, ?_⟩
    rw [hc]
    push_cast
    ring
  have hz : (((p : ℤ) * (a - b) : ℤ) : ZMod (p ^ 2)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2
  push_cast at hz
  linear_combination hz

private theorem mul_choose_succ : ∀ n j : ℕ,
    (j + 1) * (n + 1).choose (j + 1) = (n + 1) * n.choose j := by
  intro n
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => simp
    | succ j => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    intro j
    cases j with
    | zero => simp
    | succ j =>
      have hpas1 : (n + 1 + 1).choose (j + 1 + 1) = (n + 1).choose (j + 1) + (n + 1).choose (j + 1 + 1) :=
        Nat.choose_succ_succ (n + 1) (j + 1)
      have hpas2 : (n + 1).choose (j + 1) = n.choose j + n.choose (j + 1) :=
        Nat.choose_succ_succ n j
      have h1 := ih j
      have h2 := ih (j + 1)
      nlinarith

private theorem term_congr_zmod_sq {p j u : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hj1 : 1 ≤ j) (hjp : j < p) (hu : (j * u) % p = 1) :
    (-1 : ZMod (p ^ 2)) ^ (p - j) * (p.choose j : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * (u : ZMod (p ^ 2)) := by
  have hpdvd : p ∣ p.choose j := hp.dvd_choose_self (by omega) hjp
  rcases hpdvd with ⟨c, hc⟩
  have hju_zmod : (((j * u : ℕ) : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by
    have : ((j * u : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', hu, Nat.mod_eq_of_lt hp.one_lt]
    simpa using this
  have hmul_id : (p : ZMod (p ^ 2)) * ((j * u : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
    have h := mul_p_eq_of_zmod_eq hju_zmod
    simpa using h
  have hstep1 : (-1 : ZMod (p ^ 2)) ^ (p - j) * (p.choose j : ZMod (p ^ 2)) =
      (u : ZMod (p ^ 2)) * ((j : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ (p - j) * (p.choose j : ZMod (p ^ 2)))) := by
    have hpc : (p.choose j : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) := by
      rw [hc, Nat.cast_mul]
    rw [hpc]
    have h1 : (p : ZMod (p ^ 2)) * (j : ZMod (p ^ 2)) * (u : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
      simpa [mul_assoc, Nat.cast_mul] using hmul_id
    linear_combination -(c : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ (p - j) * h1
  have hchoose_id : j * p.choose j = p * (p - 1).choose (j - 1) := by
    have h := mul_choose_succ (p - 1) (j - 1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
    exact h
  have hpred : ((((p - 1).choose (j - 1) : ℕ) : ℤ) : ZMod p) = ((((-1 : ℤ) ^ (j - 1) : ℤ)) : ZMod p) := by
    rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
    simpa using choose_pred_mod_prime hp (j - 1) (by omega)
  have hlift := mul_p_eq_of_zmod_eq hpred
  have hlift' : (p : ZMod (p ^ 2)) * (((p - 1).choose (j - 1) : ℕ) : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ (j - 1) := by
    simpa using hlift
  have hodd_p : Odd p := hp.odd_of_ne_two hodd
  have hsign : (-1 : ZMod (p ^ 2)) ^ (p - j) * (-1 : ZMod (p ^ 2)) ^ (j - 1) = 1 := by
    rw [← pow_add]
    have hexp : p - j + (j - 1) = p - 1 := by omega
    rw [hexp]
    rcases hodd_p with ⟨k, rfl⟩
    have : 2 * k + 1 - 1 = 2 * k := by omega
    rw [this, pow_mul]
    norm_num
  have hinner : (j : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ (p - j) * (p.choose j : ZMod (p ^ 2))) =
      (p : ZMod (p ^ 2)) := by
    have hcast : (j : ZMod (p ^ 2)) * (p.choose j : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * ((p - 1).choose (j - 1) : ZMod (p ^ 2)) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hchoose_id
    calc
      (j : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ (p - j) * (p.choose j : ZMod (p ^ 2)))
          = (-1 : ZMod (p ^ 2)) ^ (p - j) * ((j : ZMod (p ^ 2)) * (p.choose j : ZMod (p ^ 2))) := by ring
      _ = (-1 : ZMod (p ^ 2)) ^ (p - j) * ((p : ZMod (p ^ 2)) * ((p - 1).choose (j - 1) : ZMod (p ^ 2))) := by rw [hcast]
      _ = (-1 : ZMod (p ^ 2)) ^ (p - j) * ((p : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ (j - 1)) := by rw [hlift']
      _ = (p : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ (p - j) * (-1 : ZMod (p ^ 2)) ^ (j - 1)) := by ring
      _ = (p : ZMod (p ^ 2)) := by rw [hsign, mul_one]
  rw [hstep1, hinner, mul_comm]

private def powMod (a e m : ℕ) : ℕ :=
  match e with
  | 0 => 1 % m
  | e + 1 => (a * powMod a e m) % m

private theorem powMod_eq (a e m : ℕ) : powMod a e m = (a ^ e) % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    simp only [powMod, ih, Nat.mul_mod_mod, pow_succ']

private theorem mul_powMod_mod_eq_one {p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hjp : j < p) :
    (j * powMod j (p - 2) p) % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [powMod_eq, Nat.mul_mod_mod]
  have h1 : j * j ^ (p - 2) = j ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    have := hp.two_le
    omega
  rw [h1]
  have hne : (j : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hflt : ((j ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast
    exact ZMod.pow_card_sub_one_eq_one hne
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hflt
  rwa [Nat.mod_eq_of_lt hp.one_lt] at hmod

private def sumInvAux (p r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, j =>
    (if j < p then powMod j (p - 2) p else 0) + sumInvAux p r fuel (j + r)

private def sumInvMod (p r t : ℕ) : ℕ :=
  (sumInvAux p r p (if t = 0 then r else t)) % p

private theorem sumInvAux_eq (p r : ℕ) :
    ∀ fuel j,
      sumInvAux p r fuel j =
        ∑ i ∈ Finset.range fuel, if j + i * r < p then powMod (j + i * r) (p - 2) p else 0 := by
  intro fuel
  induction fuel with
  | zero => intro j; simp [sumInvAux]
  | succ fuel ih =>
    intro j
    rw [sumInvAux, Finset.sum_range_succ', ih (j + r)]
    simp only [zero_mul, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : j + r + i * r = j + (i + 1) * r := by ring
    rw [h]

private theorem sumInvMod_eq_zero_of_dvd {p r t : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hr : 0 < r) (ht : t < r)
    (Q : (ZMod (p ^ 2))[X])
    (hQ : (X - 1 : (ZMod (p ^ 2))[X]) ^ p - (X ^ p - 1) = (X ^ r - 1) * Q) :
    sumInvMod p r t = 0 := by
  let M := max p (Q.natDegree + 1)
  have hMdeg : Q.natDegree < M * r + t := by
    have h1 : Q.natDegree + 1 ≤ M := le_max_right _ _
    have h2 : M ≤ M * r := Nat.le_mul_of_pos_right M hr
    omega
  have hsum0 := modCoeffSum_mul_X_pow_sub_one Q r t M hr ht hMdeg
  rw [← hQ] at hsum0
  simp_rw [coeff_P_eq hp hodd] at hsum0
  have hMp : p ≤ M := le_max_left _ _
  have htrunc :
      ∑ i ∈ Finset.range (M + 1),
        (if 1 ≤ i * r + t ∧ i * r + t < p then
          (-1 : ZMod (p ^ 2)) ^ (p - (i * r + t)) * (p.choose (i * r + t) : ZMod (p ^ 2))
        else 0) =
      (p : ZMod (p ^ 2)) * ((sumInvAux p r p (if t = 0 then r else t) : ℕ) : ZMod (p ^ 2)) := by
    rw [sumInvAux_eq, Nat.cast_sum, Finset.mul_sum]
    by_cases ht0 : t = 0
    · subst ht0
      rw [if_pos rfl, Finset.sum_range_succ']
      have h0 : ¬ (1 ≤ 0 * r + 0 ∧ 0 * r + 0 < p) := by omega
      rw [if_neg h0, add_zero]
      have hsplit : ∑ i ∈ Finset.range M,
          (if 1 ≤ (i + 1) * r + 0 ∧ (i + 1) * r + 0 < p then
            (-1 : ZMod (p ^ 2)) ^ (p - ((i + 1) * r + 0)) * (p.choose ((i + 1) * r + 0) : ZMod (p ^ 2))
          else 0) =
        ∑ i ∈ Finset.range p,
          (if 1 ≤ (i + 1) * r + 0 ∧ (i + 1) * r + 0 < p then
            (-1 : ZMod (p ^ 2)) ^ (p - ((i + 1) * r + 0)) * (p.choose ((i + 1) * r + 0) : ZMod (p ^ 2))
          else 0) := by
        refine (Finset.sum_subset (Finset.range_mono hMp) ?_).symm
        intro i _ hi
        simp only [Finset.mem_range, not_lt] at hi
        have hge : p ≤ (i + 1) * r + 0 := by nlinarith
        rw [if_neg (by omega)]
      rw [hsplit]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : (i + 1) * r + 0 = r + i * r := by ring
      rw [heq]
      by_cases hlt : r + i * r < p
      · have h1 : 1 ≤ r + i * r := by omega
        rw [if_pos ⟨h1, hlt⟩, if_pos hlt]
        exact term_congr_zmod_sq hp hodd h1 hlt (mul_powMod_mod_eq_one hp h1 hlt)
      · rw [if_neg (by omega), if_neg hlt, Nat.cast_zero, mul_zero]
    · rw [if_neg ht0]
      have hsplit : ∑ i ∈ Finset.range (M + 1),
          (if 1 ≤ i * r + t ∧ i * r + t < p then
            (-1 : ZMod (p ^ 2)) ^ (p - (i * r + t)) * (p.choose (i * r + t) : ZMod (p ^ 2))
          else 0) =
        ∑ i ∈ Finset.range p,
          (if 1 ≤ i * r + t ∧ i * r + t < p then
            (-1 : ZMod (p ^ 2)) ^ (p - (i * r + t)) * (p.choose (i * r + t) : ZMod (p ^ 2))
          else 0) := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
        intro i _ hi
        simp only [Finset.mem_range, not_lt] at hi
        have hge : p ≤ i * r + t := by nlinarith
        rw [if_neg (by omega)]
      rw [hsplit]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : i * r + t = t + i * r := by ring
      rw [heq]
      by_cases hlt : t + i * r < p
      · have h1 : 1 ≤ t + i * r := by omega
        rw [if_pos ⟨h1, hlt⟩, if_pos hlt]
        exact term_congr_zmod_sq hp hodd h1 hlt (mul_powMod_mod_eq_one hp h1 hlt)
      · rw [if_neg (by omega), if_neg hlt, Nat.cast_zero, mul_zero]
  rw [htrunc] at hsum0
  have hdvd : p ^ 2 ∣ p * sumInvAux p r p (if t = 0 then r else t) := by
    have : ((p * sumInvAux p r p (if t = 0 then r else t) : ℕ) : ZMod (p ^ 2)) = 0 := by
      simpa [Nat.cast_mul] using hsum0
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  have hdvd' : p ∣ sumInvAux p r p (if t = 0 then r else t) := by
    rw [pow_two] at hdvd
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
  exact Nat.mod_eq_zero_of_dvd hdvd'

private theorem r_lt_p_of_dvd {p r : ℕ} (hp : p.Prime) (hr2 : 2 ≤ r)
    (Q : (ZMod (p ^ 2))[X])
    (hQ : (X - 1 : (ZMod (p ^ 2))[X]) ^ p - (X ^ p - 1) = (X ^ r - 1) * Q) :
    r < p := by
  by_contra hge
  have hrp : p ≤ r := by omega
  let M := Q.natDegree + 1
  have hMdeg : Q.natDegree < M * r + 1 := by
    have : M ≤ M * r := Nat.le_mul_of_pos_right M (by omega)
    omega
  have hsum0 := modCoeffSum_mul_X_pow_sub_one Q r 1 M (by omega) (by omega) hMdeg
  rw [← hQ, Finset.sum_range_succ'] at hsum0
  have hrest : ∑ i ∈ Finset.range M,
      (((X - 1 : (ZMod (p ^ 2))[X]) ^ p - (X ^ p - 1)).coeff ((i + 1) * r + 1)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hgt : p < (i + 1) * r + 1 := by nlinarith
    rw [coeff_sub, coeff_sub_one_pow, coeff_sub, coeff_X_pow, coeff_one]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  rw [hrest, zero_add, zero_mul, zero_add] at hsum0
  rw [coeff_sub, coeff_sub_one_pow, coeff_sub, coeff_X_pow, coeff_one] at hsum0
  have hp2 : 2 ≤ p := hp.two_le
  rw [if_pos (by omega : 1 ≤ p), if_neg (by omega : ¬ (1 = p)), if_neg (by omega : ¬ (1 = 0))] at hsum0
  simp only [Nat.choose_one_right, sub_self, sub_zero] at hsum0
  have hpm : (p : ZMod (p ^ 2)) = 0 := by
    have hsq : (-1 : ZMod (p ^ 2)) ^ (p - 1) * (-1 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (p : ZMod (p ^ 2)) = (-1 : ZMod (p ^ 2)) ^ (p - 1) * ((-1 : ZMod (p ^ 2)) ^ (p - 1) * (p : ZMod (p ^ 2))) := by
        linear_combination (p : ZMod (p ^ 2)) * hsq.symm
      _ = 0 := by rw [hsum0, mul_zero]
  have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hpm
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
  nlinarith

private def noDiv (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | k + 2 => (n % (k + 2) != 0) && noDiv n (k + 1)

private theorem noDiv_of_prime {p m : ℕ} (hp : p.Prime) (hm : m < p) : noDiv p m = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      simp only [noDiv, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, ih (by omega)⟩
      intro hmod
      rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private def isPrime300 (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDiv n (min (n - 1) 17)

private theorem isPrime300_of_prime {p : ℕ} (hp : p.Prime) : isPrime300 p = true := by
  simp only [isPrime300, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDiv_of_prime hp (by have := hp.two_le; omega)⟩

private def badR (p r : ℕ) : Bool :=
  (r == 2) || (r == 3) || (r == 4) || (r == 8) ||
    (sumInvMod p r 0 != 0) ||
    (sumInvMod p r 1 != 0) ||
    (decide (2 < r) && (sumInvMod p r 2 != 0)) ||
    (decide (3 < r) && (sumInvMod p r 3 != 0))

private def checkK (p q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, r =>
    if r < p then badR p r && checkK p q fuel (r * q) else true

private theorem checkK_sound (p q : ℕ) (hq : 2 ≤ q) :
    ∀ fuel r, checkK p q fuel r = true →
      ∀ j, j < fuel → r * q ^ j < p → badR p (r * q ^ j) = true := by
  intro fuel
  induction fuel with
  | zero => intro r _ j hj; omega
  | succ fuel ih =>
    intro r h j hj hlt
    unfold checkK at h
    have hrlt : r < p := by
      have : 1 ≤ q ^ j := Nat.one_le_pow j q (by omega)
      nlinarith
    simp only [hrlt, ↓reduceIte, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have hmul : r * q ^ (j + 1) = (r * q) * q ^ j := by ring
      rw [hmul] at hlt ⊢
      exact ih (r * q) h.2 j (by omega) hlt

private def checkQ (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, q =>
    (!isPrime300 q || checkK p q 9 q) && checkQ p fuel (q + 1)

private theorem checkQ_sound (p : ℕ) :
    ∀ fuel lo, checkQ p fuel lo = true →
      ∀ q, lo ≤ q → q < lo + fuel → q.Prime → checkK p q 9 q = true := by
  intro fuel
  induction fuel with
  | zero => intro lo _ q h1 h2; omega
  | succ fuel ih =>
    intro lo h q h1 h2 hq
    unfold checkQ at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · rcases h.1 with hnp | hok
      · rw [isPrime300_of_prime hq] at hnp; cases hnp
      · exact hok
    · exact ih (lo + 1) h.2 q (by omega) (by omega) hq

private def checkP : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, p =>
    (!isPrime300 p || checkQ p p 2) && checkP fuel (p + 1)

private theorem checkP_sound :
    ∀ fuel lo, checkP fuel lo = true →
      ∀ p, lo ≤ p → p < lo + fuel → p.Prime → checkQ p p 2 = true := by
  intro fuel
  induction fuel with
  | zero => intro lo _ p h1 h2; omega
  | succ fuel ih =>
    intro lo h p h1 h2 hp
    unfold checkP at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · rcases h.1 with hnp | hok
      · rw [isPrime300_of_prime hp] at hnp; cases hnp
      · exact hok
    · exact ih (lo + 1) h.2 p (by omega) (by omega) hp

private theorem ok_1 : checkP 50 3 = true := by decide +kernel
private theorem ok_2 : checkP 50 53 = true := by decide +kernel
private theorem ok_3 : checkP 50 103 = true := by decide +kernel
private theorem ok_4 : checkP 50 153 = true := by decide +kernel
private theorem ok_5 : checkP 50 203 = true := by decide +kernel
private theorem ok_6 : checkP 50 253 = true := by decide +kernel

private theorem all_badR {p q k : ℕ} (hp : p.Prime) (hp300 : p ≤ 300) (hodd : p ≠ 2)
    (hq : q.Prime) (hk : 0 < k) (hlt : q ^ k < p) :
    badR p (q ^ k) = true := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hcp : checkQ p p 2 = true := by
    by_cases c1 : p < 53
    · exact checkP_sound 50 3 ok_1 p hp3 c1 hp
    · by_cases c2 : p < 103
      · exact checkP_sound 50 53 ok_2 p (by omega) c2 hp
      · by_cases c3 : p < 153
        · exact checkP_sound 50 103 ok_3 p (by omega) c3 hp
        · by_cases c4 : p < 203
          · exact checkP_sound 50 153 ok_4 p (by omega) c4 hp
          · by_cases c5 : p < 253
            · exact checkP_sound 50 203 ok_5 p (by omega) c5 hp
            · exact checkP_sound 50 253 ok_6 p (by omega) (by omega) hp
  have hq2 : 2 ≤ q := hq.two_le
  have hqlt : q < p := by
    have : q ≤ q ^ k := Nat.le_self_pow (by omega) q
    omega
  have hck := checkQ_sound p p 2 hcp q hq2 (by omega) hq
  have hk9 : k - 1 < 9 := by
    by_contra hge
    have h29 : 2 ^ 9 ≤ q ^ k := by
      calc 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ q ^ k := Nat.pow_le_pow_left hq2 k
    omega
  have hpow : q * q ^ (k - 1) = q ^ k := by
    rw [← pow_succ']
    congr 1
    omega
  have hres := checkK_sound p q hq2 9 q hck (k - 1) hk9 (by rw [hpow]; exact hlt)
  rwa [hpow] at hres

private theorem core (p q k : ℕ) (hp300 : p ≤ 300) (hp : p.Prime) (hq : q.Prime) (hk : 0 < k)
    (heq : Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _))
        (Polynomial.X ^ p - 1)) :
    (q = 2 ∧ k ≤ 3) ∨ (q = 3 ∧ k = 1) := by
  have hsub : ((Polynomial.X - 1 : Polynomial (ZMod (p ^ 2))) ^ p - (Polynomial.X ^ p - 1)) ∈
      Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (q ^ k) - 1} : Set _) :=
    Ideal.Quotient.eq.mp heq
  rcases Ideal.mem_span_singleton.mp hsub with ⟨Q, hQ⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hr2 : 2 ≤ q ^ k := by
    have : q ≤ q ^ k := Nat.le_self_pow (by omega) q
    omega
  have hrlt : q ^ k < p := r_lt_p_of_dvd hp hr2 Q hQ
  have hodd : p ≠ 2 := by omega
  have hbad := all_badR hp hp300 hodd hq hk hrlt
  unfold badR at hbad
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hbad
  have hsmall : q ^ k = 2 ∨ q ^ k = 3 ∨ q ^ k = 4 ∨ q ^ k = 8 := by
    rcases hbad with ((((((h2 | h3) | h4) | h8) | h0) | h1) | ⟨h2lt, hs2⟩) | ⟨h3lt, hs3⟩
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h4))
    · exact Or.inr (Or.inr (Or.inr h8))
    · exact False.elim (h0 (sumInvMod_eq_zero_of_dvd hp hodd (by omega) (by omega) Q hQ))
    · exact False.elim (h1 (sumInvMod_eq_zero_of_dvd hp hodd (by omega) (by omega) Q hQ))
    · exact False.elim (hs2 (sumInvMod_eq_zero_of_dvd hp hodd (by omega) h2lt Q hQ))
    · exact False.elim (hs3 (sumInvMod_eq_zero_of_dvd hp hodd (by omega) h3lt Q hQ))
  rcases hsmall with h2 | h3 | h4 | h8
  · have hq_eq : q = 2 := by
      have : q ∣ 2 := by rw [← h2]; exact dvd_pow_self q (by omega)
      rcases (Nat.prime_two.eq_one_or_self_of_dvd q this) with h1 | h2' <;> omega
    subst hq_eq
    refine Or.inl ⟨rfl, ?_⟩
    by_contra hgt
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hq_eq : q = 3 := by
      have : q ∣ 3 := by rw [← h3]; exact dvd_pow_self q (by omega)
      rcases (Nat.prime_three.eq_one_or_self_of_dvd q this) with h1 | h3' <;> omega
    subst hq_eq
    refine Or.inr ⟨rfl, ?_⟩
    by_contra hne
    have : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hq_eq : q = 2 := by
      have : q ∣ 2 ^ 2 := by rw [show 2 ^ 2 = 4 by norm_num, ← h4]; exact dvd_pow_self q (by omega)
      have := hq.dvd_of_dvd_pow this
      rcases (Nat.prime_two.eq_one_or_self_of_dvd q this) with h1 | h2' <;> omega
    subst hq_eq
    refine Or.inl ⟨rfl, ?_⟩
    by_contra hgt
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hq_eq : q = 2 := by
      have : q ∣ 2 ^ 3 := by rw [show 2 ^ 3 = 8 by norm_num, ← h8]; exact dvd_pow_self q (by omega)
      have := hq.dvd_of_dvd_pow this
      rcases (Nat.prime_two.eq_one_or_self_of_dvd q this) with h1 | h2' <;> omega
    subst hq_eq
    refine Or.inl ⟨rfl, ?_⟩
    by_contra hgt
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega

end OMA.Proof_Agrawal_R2_H1_R1_H1

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R2_H1_R1_H1_R1.H1 := by
  intro p q k hp300 hp hq hk _ hq5 heq
  rcases OMA.Proof_Agrawal_R2_H1_R1_H1.core p q k hp300 hp hq hk heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

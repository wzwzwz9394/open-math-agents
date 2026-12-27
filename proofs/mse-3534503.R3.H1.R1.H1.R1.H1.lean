import OMAReductions.R_mse_3534503_R3_H1_R1_H1_R1

/-!
# Proof of mse-3534503.R3.H1.R1.H1.R1.H1

If `∑ i ∈ range r, p ^ i = q ^ a` with `2 < r < a`, then `q ^ 3 ∣ q ^ a`, so
`q ^ 3 ∣ (p - 1) * ∑ i ∈ range r, p ^ i = p ^ r - 1`, giving `p ^ r % q ^ 3 = 1`
(and hence also `p ^ r % q = 1` and `p ^ r % q ^ 2 = 1`).
Checking all odd primes `2 < r < q < p ≤ 300` with `r ∣ q - 1` and `¬ r ∣ p - 1`
via binary modular exponentiation rules out every triple.
-/

namespace OMA.P_mse_3534503_R3_H1_R1_H1_R1_H1

open Finset

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m, acc => acc % m
  | fuel + 1, b, e, m, acc =>
    match e with
    | 0 => acc % m
    | _ =>
      let acc' := match e % 2 with
        | 1 => (acc * b) % m
        | _ => acc
      powModAux fuel ((b * b) % m) (e / 2) m acc'

private lemma powModAux_eq (fuel b e m acc : ℕ) (he : e < 2 ^ fuel) :
    powModAux fuel b e m acc = (acc * b ^ e) % m := by
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powModAux]
  | succ fuel ih =>
    cases e with
    | zero => simp [powModAux]
    | succ e' =>
      have hhalf : (e' + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he; omega
      simp only [powModAux]
      cases hmod : (e' + 1) % 2 with
      | zero =>
        rw [ih _ _ _ hhalf]
        have he_eq : e' + 1 = 2 * ((e' + 1) / 2) := by omega
        conv_rhs => rw [he_eq, pow_mul]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        congr 1; rw [← sq]; rfl
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0
        change powModAux fuel (b * b % m) ((e' + 1) / 2) m (acc * b % m) = _
        rw [ih _ _ _ hhalf]
        have he_eq : e' + 1 = 2 * ((e' + 1) / 2) + 1 := by omega
        conv_rhs => rw [he_eq, pow_add, pow_one, pow_mul]
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        congr 1; rw [← sq]; ring

private def powMod (b e m : ℕ) : ℕ := powModAux 9 b e m 1

private lemma powMod_eq (b e m : ℕ) (he : e < 512) : powMod b e m = b ^ e % m := by
  unfold powMod
  rw [powModAux_eq 9 b e m 1 (by simpa using he), one_mul]

private lemma geom_sum_mul_sub (p r : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ i ∈ range r, p ^ i) = p ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
    have h2 : p ^ r ≤ p * p ^ r := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : (p - 1) * p ^ r + p ^ r = p * p ^ r := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel h2]
    rw [pow_succ']
    omega

private def oddPrimes300 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
   241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide

private lemma mem_oddPrimes300_aux :
    (List.range 16).all (fun a =>
      (List.range 20).all (fun b =>
        let n := 20 * a + b
        Nat.ble n 2 || Nat.blt 300 n || oddPrimes300.contains n ||
          smallDivs.any (fun d => Nat.blt d n && (n % d == 0)))) = true := by
  decide

private lemma mem_oddPrimes300 {n : ℕ} (hn3 : 2 < n) (hn300 : n ≤ 300) (hp : n.Prime) :
    n ∈ oddPrimes300 := by
  have ha : n / 20 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have hb : n % 20 ∈ List.range 20 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp mem_oddPrimes300_aux (n / 20) ha
  have h := List.all_eq_true.mp h1 (n % 20) hb
  have hdiv : 20 * (n / 20) + n % 20 = n := by omega
  dsimp only at h
  rw [hdiv] at h
  simp only [Bool.or_eq_true, Nat.ble_eq, List.contains_eq_mem, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  rcases h with ((hle | hgt) | hin) | ⟨d, hd_mem, hd_lt, hd_mod⟩
  · omega
  · omega
  · exact hin
  · have hd2 : 2 ≤ d := smallDivs_ge2 d hd_mem
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hd_mod
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private def tripleOk (p q r : ℕ) : Bool :=
  !(Nat.blt q p && ((p - 1) % r != 0)) ||
    (powMod p r q != 1) || (powMod p r (q * q) != 1) || (powMod p r (q * q * q) != 1)

private lemma check_all_triples :
    oddPrimes300.all (fun q =>
      oddPrimes300.all (fun r =>
        !(Nat.blt r q && ((q - 1) % r == 0)) ||
          oddPrimes300.all (fun p => tripleOk p q r))) = true := by
  decide

private theorem main_proof : OMA.R_mse_3534503_R3_H1_R1_H1_R1.H1 := by
  intro p q r a hp300 hp hq hr hr2 hrq hqp hrq1 hrp1 hra _hgcd heq
  have hp_mem : p ∈ oddPrimes300 := mem_oddPrimes300 (by omega) hp300 hp
  have hq_mem : q ∈ oddPrimes300 := mem_oddPrimes300 (by omega) (by omega) hq
  have hr_mem : r ∈ oddPrimes300 := mem_oddPrimes300 hr2 (by omega) hr
  have hq1m : (q - 1) % r = 0 := Nat.mod_eq_zero_of_dvd hrq1
  have hp1m : (p - 1) % r ≠ 0 := fun h => hrp1 (Nat.dvd_of_mod_eq_zero h)
  have h1 := List.all_eq_true.mp check_all_triples q hq_mem
  have h2 := List.all_eq_true.mp h1 r hr_mem
  have hqr_b : (Nat.blt r q && ((q - 1) % r == 0)) = true := by
    simp [Nat.blt_eq, hrq, hq1m]
  rw [hqr_b] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 p hp_mem
  unfold tripleOk at h3
  have hqp_b : (Nat.blt q p && ((p - 1) % r != 0)) = true := by
    simp [Nat.blt_eq, hqp, hp1m]
  rw [hqp_b] at h3
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, bne_iff_ne, ne_eq] at h3
  have ha3 : 3 ≤ a := by omega
  have hq3_dvd_pr : q ^ 3 ∣ p ^ r - 1 := by
    have hq3_dvd_sum : q ^ 3 ∣ ∑ i ∈ range r, p ^ i := by
      rw [heq]; exact pow_dvd_pow q ha3
    rw [← geom_sum_mul_sub p r (by omega)]
    exact dvd_mul_of_dvd_right hq3_dvd_sum (p - 1)
  have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  have hmod_one : ∀ m : ℕ, 1 < m → m ∣ p ^ r - 1 → p ^ r % m = 1 := by
    intro m hm hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hpr_eq : p ^ r = m * k + 1 := by omega
    rw [hpr_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hq2 : 2 ≤ q := hq.two_le
  have hm1 : p ^ r % q = 1 :=
    hmod_one q (by omega) (dvd_trans ⟨q ^ 2, by ring⟩ hq3_dvd_pr)
  have hm2 : p ^ r % (q * q) = 1 :=
    hmod_one (q * q) (by nlinarith) (dvd_trans ⟨q, by ring⟩ hq3_dvd_pr)
  have hm3 : p ^ r % (q * q * q) = 1 :=
    hmod_one (q * q * q) (by nlinarith) (by convert hq3_dvd_pr using 1; ring)
  rw [powMod_eq p r q (by omega), powMod_eq p r (q * q) (by omega),
      powMod_eq p r (q * q * q) (by omega)] at h3
  rcases h3 with (h | h) | h
  · exact h hm1
  · exact h hm2
  · exact h hm3

end OMA.P_mse_3534503_R3_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mse_3534503_R3_H1_R1_H1_R1.H1 :=
  OMA.P_mse_3534503_R3_H1_R1_H1_R1_H1.main_proof

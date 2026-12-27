import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p * p ^ k := by
  rw [mul_comm, mul_sub_one_sigma_prime_pow p k hp, pow_succ']
  exact Nat.sub_le _ _

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha : (p - 1) * sigma 1 (p ^ a) = p ^ (a + 1) - 1 := mul_sub_one_sigma_prime_pow p a hp
  have hb : (p - 1) * sigma 1 (p ^ b) = p ^ (b + 1) - 1 := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma quad_ratio_mono {a b : ℕ} (hab : a ≤ b) :
    (b ^ 2 + b + 1) * a ^ 2 ≤ b ^ 2 * (a ^ 2 + a + 1) := by
  have a1 : b * a ^ 2 ≤ b ^ 2 * a := by
    calc b * a ^ 2 = (b * a) * a := by ring
      _ ≤ (b * b) * a := Nat.mul_le_mul_right a (Nat.mul_le_mul_left b hab)
      _ = b ^ 2 * a := by ring
  have a2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  linarith only [a1, a2]

private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.add (Nat.mul (geomSum p k) p) 1

private lemma geomSum_mul_sub_one (p : ℕ) (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * geomSum p k = p ^ (k + 1) - 1 := by
  intro k
  induction k with
  | zero => simp [geomSum]
  | succ k ih =>
    change (p - 1) * (geomSum p k * p + 1) = p ^ (k + 1 + 1) - 1
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
    have h1 : (p - 1) * (geomSum p k * p + 1) = ((p - 1) * geomSum p k) * p + (p - 1) := by ring
    rw [h1, ih]
    zify [hp, hpk, hpk2]
    ring

private lemma sigma_prime_pow_eq_geomSum (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) = geomSum p k :=
  sigma_prime_pow_val p k (geomSum p k) hp (geomSum_mul_sub_one p hp.one_le k)

private lemma ub_gen_factor (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (2 * e)) * (p - 1) ≤ p * p ^ (2 * e) :=
  sigma_prime_pow_mul_sub_le p (2 * e) hp

private lemma ub_q_factor {q eq Q : ℕ} (hq : q.Prime) (hQ1 : 1 < Q) (hQq : Q ≤ q) :
    sigma 1 (q ^ (2 * eq)) * (Q - 1) ≤ Q * q ^ (2 * eq) := by
  have hsub : (Q - 1) * q ≤ Q * (q - 1) := by
    zify [le_of_lt hQ1, le_of_lt (lt_of_lt_of_le hQ1 hQq)]; linarith
  have hsig := sigma_prime_pow_mul_sub_le q (2 * eq) hq
  have hqpos : 0 < q - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hQ1 hQq)
  have hmul : sigma 1 (q ^ (2 * eq)) * (Q - 1) * (q - 1) ≤ Q * q ^ (2 * eq) * (q - 1) := by
    calc sigma 1 (q ^ (2 * eq)) * (Q - 1) * (q - 1)
        = (sigma 1 (q ^ (2 * eq)) * (q - 1)) * (Q - 1) := by ring
      _ ≤ (q * q ^ (2 * eq)) * (Q - 1) := Nat.mul_le_mul_right _ hsig
      _ = ((Q - 1) * q) * q ^ (2 * eq) := by ring
      _ ≤ (Q * (q - 1)) * q ^ (2 * eq) := Nat.mul_le_mul_right _ hsub
      _ = Q * q ^ (2 * eq) * (q - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hqpos

private lemma ub_eq_factor {p e k : ℕ} (hp : p.Prime) (hek : e = k) :
    sigma 1 (p ^ (2 * e)) * p ^ (2 * k) ≤ geomSum p (2 * k) * p ^ (2 * e) := by
  rw [hek, sigma_prime_pow_eq_geomSum p (2 * k) hp]

private lemma lb_ge_factor {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
    geomSum p (2 * k) * p ^ (2 * e) ≤ p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * k) (2 * e) hp (by omega)
  rw [sigma_prime_pow_eq_geomSum p (2 * k) hp] at h
  simpa [mul_comm] using h

private lemma geomSum_two (p : ℕ) : geomSum p 2 = p ^ 2 + p + 1 := by
  change ((1 * p + 1) * p + 1) = p ^ 2 + p + 1
  ring

private lemma geomSum_four (p : ℕ) : geomSum p 4 = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  change ((((1 * p + 1) * p + 1) * p + 1) * p + 1) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1
  ring

private lemma lb_q_factor {q eq Q : ℕ} (hq : q.Prime) (he1 : 1 ≤ eq) (hqQ : q ≤ Q) :
    (Q ^ 2 + Q + 1) * q ^ (2 * eq) ≤ Q ^ 2 * sigma 1 (q ^ (2 * eq)) := by
  have h1 := lb_ge_factor hq he1
  rw [show 2 * 1 = 2 by rfl, geomSum_two] at h1
  have hineq := quad_ratio_mono hqQ
  have hmul : (Q ^ 2 + Q + 1) * q ^ (2 * eq) * q ^ 2 ≤ Q ^ 2 * sigma 1 (q ^ (2 * eq)) * q ^ 2 := by
    calc (Q ^ 2 + Q + 1) * q ^ (2 * eq) * q ^ 2
        = ((Q ^ 2 + Q + 1) * q ^ 2) * q ^ (2 * eq) := by ring
      _ ≤ (Q ^ 2 * (q ^ 2 + q + 1)) * q ^ (2 * eq) := Nat.mul_le_mul_right _ hineq
      _ = Q ^ 2 * ((q ^ 2 + q + 1) * q ^ (2 * eq)) := by ring
      _ ≤ Q ^ 2 * (q ^ 2 * sigma 1 (q ^ (2 * eq))) := Nat.mul_le_mul_left _ h1
      _ = Q ^ 2 * sigma 1 (q ^ (2 * eq)) * q ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hq.pos 2)

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma up_step {U0 M0 B0 S0 num den B1 S1 : ℕ}
    (h0 : S0 * M0 ≤ U0 * B0) (h1 : S1 * den ≤ num * B1) :
    (S0 * S1) * (M0 * den) ≤ (U0 * num) * (B0 * B1) := by
  calc (S0 * S1) * (M0 * den) = (S0 * M0) * (S1 * den) := by ring
    _ ≤ (U0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (U0 * num) * (B0 * B1) := by ring

private lemma lb_step_trunc {D N B S B1 S1 n1 d1 : ℕ} (hd1 : 0 < d1)
    (h0 : N * B ≤ D * S) (h1 : n1 * B1 ≤ d1 * S1) :
    ((N * n1) / d1) * (B * B1) ≤ D * (S * S1) := by
  have hdiv : ((N * n1) / d1) * d1 ≤ N * n1 := Nat.div_mul_le_self (N * n1) d1
  have hmul : ((N * n1) / d1) * (B * B1) * d1 ≤ D * (S * S1) * d1 := by
    calc ((N * n1) / d1) * (B * B1) * d1
        = (((N * n1) / d1) * d1) * (B * B1) := by ring
      _ ≤ (N * n1) * (B * B1) := Nat.mul_le_mul_right _ hdiv
      _ = (N * B) * (n1 * B1) := by ring
      _ ≤ (D * S) * (d1 * S1) := Nat.mul_le_mul h0 h1
      _ = D * (S * S1) * d1 := by ring
  exact Nat.le_of_mul_le_mul_right hmul hd1

private lemma ub_step_trunc {D U B S B1 S1 n1 d1 : ℕ} (hd1 : 0 < d1)
    (h0 : S * D ≤ U * B) (h1 : S1 * d1 ≤ n1 * B1) :
    (S * S1) * D ≤ ((U * n1 + d1 - 1) / d1) * (B * B1) := by
  have hceil : U * n1 ≤ ((U * n1 + d1 - 1) / d1) * d1 := by
    have hdm := Nat.div_add_mod (U * n1 + d1 - 1) d1
    have hlt := Nat.mod_lt (U * n1 + d1 - 1) hd1
    have hmul_comm : d1 * ((U * n1 + d1 - 1) / d1) = ((U * n1 + d1 - 1) / d1) * d1 := Nat.mul_comm _ _
    omega
  have hmul : (S * S1) * D * d1 ≤ ((U * n1 + d1 - 1) / d1) * (B * B1) * d1 := by
    calc (S * S1) * D * d1 = (S * D) * (S1 * d1) := by ring
      _ ≤ (U * B) * (n1 * B1) := Nat.mul_le_mul h0 h1
      _ = (U * n1) * (B * B1) := by ring
      _ ≤ (((U * n1 + d1 - 1) / d1) * d1) * (B * B1) := Nat.mul_le_mul_right _ hceil
      _ = ((U * n1 + d1 - 1) / d1) * (B * B1) * d1 := by ring
  exact Nat.le_of_mul_le_mul_right hmul hd1

private lemma elim_lower27 {m N D : ℕ} (hD : 0 < D)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by
    zify [h27m] at h27 ⊢; linarith only [h27]
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_upper27 {m N D : ℕ}
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hDm : D < m ^ 2)
    (hU : sigma 1 (m ^ 2) * D ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [h27]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma omega7_decompose {m : ℕ} (hcard : m.primeFactors.card = 7) :
    ∃ p1 p2 p3 p4 p5 p6 p7 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧ p6 < p7 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧ p7.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧ p7 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6, p7} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 7 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, t⟩⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have h67 : p6 < p7 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).2).1 p7 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6, p7} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6, p7] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6, p7} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6, p7} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  have h7 := hpr p7 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, p7, h12, h23, h34, h45, h56, h67,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, hpf_eq⟩

private lemma factor_m7 {m p1 p2 p3 p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6, p7}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) *
      p7 ^ (2 * m.factorization p7) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) * sigma 1 (p7 ^ (2 * m.factorization p7)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 *
      p5 ^ m.factorization p5 * p6 ^ m.factorization p6 * p7 ^ m.factorization p7 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5, p6, p7} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5, p6, p7} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5, p6, p7} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5, p6, p7} : Finset ℕ) := by simp; omega
    have hn5 : p5 ∉ ({p6, p7} : Finset ℕ) := by simp; omega
    have hn6 : p6 ∉ ({p7} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_insert hn6,
      Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) *
      p7 ^ (2 * m.factorization p7) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45
  have h16 := h15.trans h56; have h17 := h16.trans h67
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h26 := h25.trans h56; have h27 := h26.trans h67
  have h35 := h34.trans h45; have h36 := h35.trans h56; have h37 := h36.trans h67
  have h46 := h45.trans h56; have h47 := h46.trans h67
  have h57 := h56.trans h67
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _))
      (hcop hp1 hp6 h16 _ _)) (hcop hp1 hp7 h17 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _))
      (hcop hp2 hp6 h26 _ _)) (hcop hp2 hp7 h27 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
       p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)) (hcop hp3 hp6 h36 _ _)) (hcop hp3 hp7 h37 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4))
      (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 h46 _ _)) (hcop hp4 hp7 h47 _ _)
  have c5 : Nat.Coprime (p5 ^ (2 * m.factorization p5))
      (p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7)) :=
    Nat.Coprime.mul_right (hcop hp5 hp6 h56 _ _) (hcop hp5 hp7 h57 _ _)
  have c6 : Nat.Coprime (p6 ^ (2 * m.factorization p6)) (p7 ^ (2 * m.factorization p7)) :=
    hcop hp6 hp7 h67 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c5),
    isMultiplicative_sigma.map_mul_of_coprime c6]

private lemma lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private abbrev D1 : ℕ := 1000000000000
private abbrev T1 : ℕ := 27000000000000
private abbrev D2 : ℕ := 10000000000000000000000
private abbrev T2 : ℕ := 270000000000000000000000

private def hasSmallDiv47 (n : ℕ) : Bool :=
  (3 < n && Nat.beq (Nat.mod n 3) 0) || (5 < n && Nat.beq (Nat.mod n 5) 0) ||
  (7 < n && Nat.beq (Nat.mod n 7) 0) || (11 < n && Nat.beq (Nat.mod n 11) 0) ||
  (13 < n && Nat.beq (Nat.mod n 13) 0) || (17 < n && Nat.beq (Nat.mod n 17) 0) ||
  (19 < n && Nat.beq (Nat.mod n 19) 0) || (23 < n && Nat.beq (Nat.mod n 23) 0) ||
  (29 < n && Nat.beq (Nat.mod n 29) 0) || (31 < n && Nat.beq (Nat.mod n 31) 0) ||
  (37 < n && Nat.beq (Nat.mod n 37) 0) || (41 < n && Nat.beq (Nat.mod n 41) 0) ||
  (43 < n && Nat.beq (Nat.mod n 43) 0) || (47 < n && Nat.beq (Nat.mod n 47) 0)

private def hasSmallDiv43 (n : ℕ) : Bool :=
  (3 < n && Nat.beq (Nat.mod n 3) 0) || (5 < n && Nat.beq (Nat.mod n 5) 0) ||
  (7 < n && Nat.beq (Nat.mod n 7) 0) || (11 < n && Nat.beq (Nat.mod n 11) 0) ||
  (13 < n && Nat.beq (Nat.mod n 13) 0) || (17 < n && Nat.beq (Nat.mod n 17) 0) ||
  (19 < n && Nat.beq (Nat.mod n 19) 0) || (23 < n && Nat.beq (Nat.mod n 23) 0) ||
  (29 < n && Nat.beq (Nat.mod n 29) 0) || (31 < n && Nat.beq (Nat.mod n 31) 0) ||
  (37 < n && Nat.beq (Nat.mod n 37) 0) || (41 < n && Nat.beq (Nat.mod n 41) 0) ||
  (43 < n && Nat.beq (Nat.mod n 43) 0)

private lemma not_prime_of_dvd_check {n d : ℕ} (hd : 2 ≤ d)
    (h : (decide (d < n) && Nat.beq (Nat.mod n d) 0) = true) : ¬ n.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hmod : n % d = 0 := Nat.eq_of_beq_eq_true h.2
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hs <;> omega

private lemma not_prime_of_hasSmallDiv47 {n : ℕ} (h : hasSmallDiv47 n = true) : ¬ n.Prime := by
  unfold hasSmallDiv47 at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    exact not_prime_of_dvd_check (by norm_num) h

private lemma not_prime_of_hasSmallDiv43 {n : ℕ} (h : hasSmallDiv43 n = true) : ¬ n.Prime := by
  unfold hasSmallDiv43 at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    exact not_prime_of_dvd_check (by norm_num) h

private def checkGap (p : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.ble p x
  | fuel + 1, x =>
    if Nat.ble p x then true
    else hasSmallDiv47 x && checkGap p fuel (x + 2)

private lemma of_checkGap {p q : ℕ} (hq : q.Prime) :
    ∀ fuel x : ℕ, checkGap p fuel x = true → 3 ≤ x → x % 2 = 1 → x ≤ q → p ≤ q := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h _ _ hxq
    have hpx : p ≤ x := Nat.le_of_ble_eq_true h
    omega
  | succ fuel ih =>
    intro x h hx3 hxo hxq
    unfold checkGap at h
    by_cases hpx : Nat.ble p x = true
    · have : p ≤ x := Nat.le_of_ble_eq_true hpx; omega
    · have hpx' : Nat.ble p x = false := Bool.eq_false_iff.mpr hpx
      rw [hpx'] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      have hne : q ≠ x := fun heq => not_prime_of_hasSmallDiv47 h.1 (heq ▸ hq)
      have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
      exact ih (x + 2) h.2 (by omega) (by omega) (by omega)

private def EmValid (p em : ℕ) : Prop :=
  em = 1 ∨ (em = 2 ∧ (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4))

private def emCheck (p em : ℕ) : Bool :=
  Nat.beq em 1 || (Nat.beq em 2 && (Nat.beq (Nat.mod p 3) 1 || Nat.beq (Nat.mod p 7) 2 || Nat.beq (Nat.mod p 7) 4))

private lemma emValid_of_emCheck {p em : ℕ} (h : emCheck p em = true) : EmValid p em := by
  unfold emCheck at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h1 | ⟨h2, (h3 | h72) | h74⟩
  · exact Or.inl (Nat.eq_of_beq_eq_true h1)
  · exact Or.inr ⟨Nat.eq_of_beq_eq_true h2, Or.inl (Nat.eq_of_beq_eq_true h3)⟩
  · exact Or.inr ⟨Nat.eq_of_beq_eq_true h2, Or.inr (Or.inl (Nat.eq_of_beq_eq_true h72))⟩
  · exact Or.inr ⟨Nat.eq_of_beq_eq_true h2, Or.inr (Or.inr (Nat.eq_of_beq_eq_true h74))⟩

private def PrimeSuffix (x : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (p, em) :: ps =>
    (∀ q, q.Prime → x ≤ q → p ≤ q) ∧ 3 ≤ p ∧ p % 2 = 1 ∧ EmValid p em ∧ PrimeSuffix (p + 1) ps

private def checkOneEntry (x p em : ℕ) : Bool :=
  Nat.ble 3 p && Nat.beq (Nat.mod p 2) 1 && Nat.ble x p && emCheck p em && checkGap p 30 x

private def checkPrimesList (x : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p1, e1) :: (p2, e2) :: (p3, e3) :: (p4, e4) :: (p5, e5) :: (p6, e6) :: (p7, e7) :: (p8, e8) :: ps =>
    checkOneEntry x p1 e1 &&
    checkOneEntry (p1 + 2) p2 e2 &&
    checkOneEntry (p2 + 2) p3 e3 &&
    checkOneEntry (p3 + 2) p4 e4 &&
    checkOneEntry (p4 + 2) p5 e5 &&
    checkOneEntry (p5 + 2) p6 e6 &&
    checkOneEntry (p6 + 2) p7 e7 &&
    checkOneEntry (p7 + 2) p8 e8 &&
    checkPrimesList (p8 + 2) ps
  | (p, e) :: ps =>
    checkOneEntry x p e && checkPrimesList (p + 2) ps

private lemma primeSuffix_mono {x y : ℕ} {ps : List (ℕ × ℕ)} (hxy : x ≤ y)
    (h : PrimeSuffix x ps) : PrimeSuffix y ps := by
  cases ps with
  | nil => trivial
  | cons hd tl =>
    rcases hd with ⟨p, em⟩
    exact ⟨fun q hq hyq => h.1 q hq (le_trans hxy hyq), h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma primeSuffix_step {x p em : ℕ} {ps : List (ℕ × ℕ)}
    (hx3 : 3 ≤ x) (hxo : x % 2 = 1)
    (h1 : checkOneEntry x p em = true)
    (h2 : PrimeSuffix (p + 2) ps) :
    PrimeSuffix x ((p, em) :: ps) := by
  unfold checkOneEntry at h1
  simp only [Bool.and_eq_true] at h1
  rcases h1 with ⟨⟨⟨⟨hp3b, hpob⟩, _⟩, hem⟩, hgap⟩
  have hp3 : 3 ≤ p := Nat.le_of_ble_eq_true hp3b
  have hpo : p % 2 = 1 := Nat.eq_of_beq_eq_true hpob
  have hle : ∀ q, q.Prime → x ≤ q → p ≤ q := fun q hq hxq => of_checkGap hq 30 x hgap hx3 hxo hxq
  have hsuf : PrimeSuffix (p + 1) ps := by
    cases ps with
    | nil => trivial
    | cons hd tl =>
      rcases hd with ⟨p', em'⟩
      refine ⟨fun q hq hp1q => h2.1 q hq ?_, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩
      have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
      omega
  exact ⟨hle, hp3, hpo, emValid_of_emCheck hem, hsuf⟩

private lemma getP_of_checkOneEntry {a p e : ℕ} (hc : checkOneEntry a p e = true) :
    3 ≤ p ∧ p % 2 = 1 := by
  unfold checkOneEntry at hc
  simp only [Bool.and_eq_true] at hc
  exact ⟨Nat.le_of_ble_eq_true hc.1.1.1.1, Nat.eq_of_beq_eq_true hc.1.1.1.2⟩

private lemma primeSuffix_of_checkPrimesList :
    ∀ (x : ℕ) (ps : List (ℕ × ℕ)), 3 ≤ x → x % 2 = 1 →
      checkPrimesList x ps = true → PrimeSuffix x ps := by
  intro x ps
  induction x, ps using checkPrimesList.induct with
  | case1 x => intro _ _ _; trivial
  | case2 x p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 p6 e6 p7 e7 p8 e8 ps ih =>
    intro hx3 hxo h
    unfold checkPrimesList at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, hrest⟩
    have gp1 := getP_of_checkOneEntry h1; have gp2 := getP_of_checkOneEntry h2
    have gp3 := getP_of_checkOneEntry h3; have gp4 := getP_of_checkOneEntry h4
    have gp5 := getP_of_checkOneEntry h5; have gp6 := getP_of_checkOneEntry h6
    have gp7 := getP_of_checkOneEntry h7; have gp8 := getP_of_checkOneEntry h8
    have s8 := ih (by omega) (by omega) hrest
    have s7 := primeSuffix_step (by omega) (by omega) h8 s8
    have s6 := primeSuffix_step (by omega) (by omega) h7 (primeSuffix_mono (by omega) s7)
    have s5 := primeSuffix_step (by omega) (by omega) h6 (primeSuffix_mono (by omega) s6)
    have s4 := primeSuffix_step (by omega) (by omega) h5 (primeSuffix_mono (by omega) s5)
    have s3 := primeSuffix_step (by omega) (by omega) h4 (primeSuffix_mono (by omega) s4)
    have s2 := primeSuffix_step (by omega) (by omega) h3 (primeSuffix_mono (by omega) s3)
    have s1 := primeSuffix_step (by omega) (by omega) h2 (primeSuffix_mono (by omega) s2)
    exact primeSuffix_step hx3 hxo h1 (primeSuffix_mono (by omega) s1)
  | case3 x p e ps hnot ih =>
    intro hx3 hxo h
    have hsplit : checkOneEntry x p e = true ∧ checkPrimesList (p + 2) ps = true := by
      unfold checkPrimesList at h
      split at h
      · contradiction
      · rename_i heq
        injection heq with _ htl
        exact False.elim (hnot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ htl)
      · rename_i heq
        injection heq with h1 htl
        injection h1 with hp he
        subst hp; subst he; subst htl
        simp only [Bool.and_eq_true] at h
        exact h
    have gp := getP_of_checkOneEntry hsplit.1
    exact primeSuffix_step hx3 hxo hsplit.1 (ih (by omega) (by omega) hsplit.2)

private def primesList : List (ℕ × ℕ) :=
  [(127, 2), (131, 1), (137, 2), (139, 2), (149, 2), (151, 2), (157, 2), (163, 2), (167, 1), (173, 1), (179, 2), (181, 2), (191, 2), (193, 2), (197, 1), (199, 2), (211, 2), (223, 2), (227, 1), (229, 2), (233, 2), (239, 1), (241, 2), (251, 1), (257, 1), (263, 2), (269, 1), (271, 2), (277, 2), (281, 1), (283, 2), (293, 1), (307, 2), (311, 1), (313, 2), (317, 2), (331, 2), (337, 2), (347, 2), (349, 2), (353, 1), (359, 2), (367, 2), (373, 2), (379, 2), (383, 1), (389, 2), (397, 2), (401, 2), (409, 2), (419, 1), (421, 2), (431, 2), (433, 2), (439, 2), (443, 2), (449, 1), (457, 2), (461, 1), (463, 2), (467, 1), (479, 1), (487, 2), (491, 1), (499, 2), (503, 1), (509, 1), (521, 1), (523, 2), (541, 2), (547, 2), (557, 2), (563, 1), (569, 2), (571, 2), (577, 2), (587, 1), (593, 1), (599, 2), (601, 2), (607, 2), (613, 2), (617, 1), (619, 2), (631, 2), (641, 2), (643, 2), (647, 1), (653, 2), (659, 1), (661, 2), (673, 2), (677, 1), (683, 2), (691, 2), (701, 1), (709, 2), (719, 1), (727, 2), (733, 2), (739, 2), (743, 1), (751, 2), (757, 2), (761, 1), (769, 2), (773, 1), (787, 2), (797, 1), (809, 2), (811, 2), (821, 2), (823, 2), (827, 1), (829, 2), (839, 1), (853, 2), (857, 1), (859, 2), (863, 2), (877, 2), (881, 1), (883, 2), (887, 1), (907, 2), (911, 1), (919, 2), (929, 1), (937, 2), (941, 1), (947, 2), (953, 1), (967, 2), (971, 1), (977, 2), (983, 1), (991, 2), (997, 2), (1009, 2), (1013, 1), (1019, 2), (1021, 2), (1031, 2), (1033, 2), (1039, 2), (1049, 1), (1051, 2), (1061, 2), (1063, 2), (1069, 2), (1087, 2), (1091, 1), (1093, 2), (1097, 1), (1103, 2), (1109, 1), (1117, 2), (1123, 2), (1129, 2), (1151, 1), (1153, 2), (1163, 1), (1171, 2), (1181, 1), (1187, 2), (1193, 1), (1201, 2), (1213, 2), (1217, 1), (1223, 1), (1229, 2), (1231, 2), (1237, 2), (1249, 2), (1259, 1), (1277, 1), (1279, 2), (1283, 2), (1289, 1), (1291, 2), (1297, 2), (1301, 1), (1303, 2), (1307, 1), (1319, 1), (1321, 2), (1327, 2), (1361, 1), (1367, 2), (1373, 1), (1381, 2), (1399, 2), (1409, 2), (1423, 2), (1427, 1), (1429, 2), (1433, 1), (1439, 2), (1447, 2), (1451, 2), (1453, 2), (1459, 2), (1471, 2), (1481, 2), (1483, 2), (1487, 1), (1489, 2), (1493, 2), (1499, 1), (1511, 1), (1523, 2), (1531, 2), (1543, 2), (1549, 2), (1553, 1), (1559, 1), (1567, 2), (1571, 1), (1579, 2), (1583, 1), (1597, 2), (1601, 1), (1607, 2), (1609, 2), (1613, 1), (1619, 2), (1621, 2), (1627, 2), (1637, 1), (1657, 2), (1663, 2), (1667, 1), (1669, 2), (1693, 2), (1697, 1), (1699, 2), (1709, 1), (1721, 1), (1723, 2), (1733, 2), (1741, 2), (1747, 2), (1753, 2), (1759, 2), (1777, 2), (1783, 2), (1787, 2), (1789, 2), (1801, 2), (1811, 1), (1823, 1), (1831, 2), (1847, 1), (1861, 2), (1867, 2), (1871, 2), (1873, 2), (1877, 1), (1879, 2), (1889, 1), (1901, 2), (1907, 1), (1913, 2), (1931, 1), (1933, 2), (1949, 1), (1951, 2), (1973, 1), (1979, 1), (1987, 2), (1993, 2), (1997, 2), (1999, 2), (2003, 1), (2011, 2), (2017, 2), (2027, 2), (2029, 2), (2039, 2), (2053, 2), (2063, 1), (2069, 2), (2081, 2), (2083, 2), (2087, 1), (2089, 2), (2099, 1), (2111, 2), (2113, 2), (2129, 1), (2131, 2), (2137, 2), (2141, 1), (2143, 2), (2153, 2), (2161, 2), (2179, 2), (2203, 2), (2207, 2), (2213, 1), (2221, 2), (2237, 2), (2239, 2), (2243, 1), (2251, 2), (2267, 1), (2269, 2), (2273, 1), (2281, 2), (2287, 2), (2293, 2), (2297, 1), (2309, 1), (2311, 2)]

private lemma primesList_valid : checkPrimesList 127 primesList = true := by decide

private lemma primesList_suffix : PrimeSuffix 127 primesList :=
  primeSuffix_of_checkPrimesList 127 primesList (by norm_num) (by decide) primesList_valid

private def ubStepInf (U p : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul U p) (Nat.sub p 2)) (Nat.sub p 1)

private def ubStep1 (U p : ℕ) : ℕ :=
  let p2 := Nat.mul p p
  Nat.div (Nat.sub (Nat.add (Nat.mul U (Nat.add (Nat.add p2 p) 1)) p2) 1) p2

private def lbStep1 (N p : ℕ) : ℕ :=
  let p2 := Nat.mul p p
  Nat.div (Nat.mul N (Nat.add (Nat.add p2 p) 1)) p2

private def lbStep2 (N p : ℕ) : ℕ :=
  let p2 := Nat.mul p p
  let p4 := Nat.mul p2 p2
  Nat.div (Nat.mul N (Nat.add (Nat.add (Nat.add (Nat.add p4 (Nat.mul p2 p)) p2) p) 1)) p4

private def lbStepFast (N p em : ℕ) : ℕ :=
  if Nat.beq em 1 then lbStep1 N p else lbStep2 N p

private def ubStepE (U p e : ℕ) : ℕ :=
  let den := Nat.pow p (Nat.mul 2 e)
  Nat.div (Nat.sub (Nat.add (Nat.mul U (geomSum p (Nat.mul 2 e))) den) 1) den

private def lbStepE (N p e : ℕ) : ℕ :=
  Nat.div (Nat.mul N (geomSum p (Nat.mul 2 e))) (Nat.pow p (Nat.mul 2 e))

private lemma ubStepInf_sound {D U B S q eq Q : ℕ}
    (hq : q.Prime) (hQ1 : 1 < Q) (hQq : Q ≤ q)
    (h0 : S * D ≤ U * B) :
    (S * sigma 1 (q ^ (2 * eq))) * D ≤ ubStepInf U Q * (B * q ^ (2 * eq)) := by
  have hd : 0 < Q - 1 := by omega
  have h1 := ub_q_factor (eq := eq) hq hQ1 hQq
  have ht := ub_step_trunc hd h0 h1
  have heq : ubStepInf U Q = (U * Q + (Q - 1) - 1) / (Q - 1) := by
    change (U * Q + (Q - 2)) / (Q - 1) = (U * Q + (Q - 1) - 1) / (Q - 1)
    congr 1; omega
  rw [heq]; exact ht

private lemma ubStep1_sound {D U B S p e : ℕ}
    (hp : p.Prime) (he1 : e = 1) (h0 : S * D ≤ U * B) :
    (S * sigma 1 (p ^ (2 * e))) * D ≤ ubStep1 U p * (B * p ^ (2 * e)) := by
  have h1 := ub_eq_factor hp he1
  rw [show 2 * 1 = 2 by rfl, geomSum_two] at h1
  have ht := ub_step_trunc (pow_pos hp.pos 2) h0 h1
  have heq : ubStep1 U p = (U * (p ^ 2 + p + 1) + p ^ 2 - 1) / p ^ 2 := by
    change (U * (p * p + p + 1) + p * p - 1) / (p * p) = (U * (p ^ 2 + p + 1) + p ^ 2 - 1) / p ^ 2
    rw [sq]
  rw [heq]; exact ht

private lemma lbStep1_sound {D N B S p e : ℕ}
    (hp : p.Prime) (he1 : 1 ≤ e) (h0 : N * B ≤ D * S) :
    lbStep1 N p * (B * p ^ (2 * e)) ≤ D * (S * sigma 1 (p ^ (2 * e))) := by
  have h1 := lb_ge_factor hp he1
  rw [show 2 * 1 = 2 by rfl, geomSum_two] at h1
  have ht := lb_step_trunc (pow_pos hp.pos 2) h0 h1
  have heq : lbStep1 N p = (N * (p ^ 2 + p + 1)) / p ^ 2 := by
    change (N * (p * p + p + 1)) / (p * p) = (N * (p ^ 2 + p + 1)) / p ^ 2
    rw [sq]
  rw [heq]; exact ht

private lemma lbStep2_sound {D N B S p e : ℕ}
    (hp : p.Prime) (he2 : 2 ≤ e) (h0 : N * B ≤ D * S) :
    lbStep2 N p * (B * p ^ (2 * e)) ≤ D * (S * sigma 1 (p ^ (2 * e))) := by
  have h1 := lb_ge_factor hp he2
  rw [show 2 * 2 = 4 by rfl, geomSum_four] at h1
  have ht := lb_step_trunc (pow_pos hp.pos 4) h0 h1
  have heq : lbStep2 N p = (N * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1)) / p ^ 4 := by
    change (N * (p * p * (p * p) + p * p * p + p * p + p + 1)) / (p * p * (p * p)) =
      (N * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1)) / p ^ 4
    have h4 : p * p * (p * p) = p ^ 4 := by ring
    have h3 : p * p * p = p ^ 3 := by ring
    have h2 : p * p = p ^ 2 := by ring
    rw [h4, h3, h2]
  rw [heq]; exact ht

private lemma em_le_fact {m p em : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m)
    (hp : p.Prime) (hd : p ∣ m) (hem : EmValid p em) :
    em ≤ m.factorization p := by
  rcases hem with rfl | ⟨rfl, h3 | h72 | h74⟩
  · exact (hp.dvd_iff_one_le_factorization hm0).mp hd
  · exact (hp.pow_dvd_iff_le_factorization hm0).mp (hm3 p hp hd h3)
  · exact (hp.pow_dvd_iff_le_factorization hm0).mp (hm7 p hp hd (Or.inl h72))
  · exact (hp.pow_dvd_iff_le_factorization hm0).mp (hm7 p hp hd (Or.inr h74))

private lemma lbStepFast_sound {m D N B S p em : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m)
    (hp : p.Prime) (hd : p ∣ m) (hem : EmValid p em) (h0 : N * B ≤ D * S) :
    lbStepFast N p em * (B * p ^ (2 * m.factorization p)) ≤
      D * (S * sigma 1 (p ^ (2 * m.factorization p))) := by
  have hge := em_le_fact hm0 hm3 hm7 hp hd hem
  unfold lbStepFast
  rcases hem with rfl | ⟨rfl, _⟩
  · change lbStep1 N p * (B * p ^ (2 * m.factorization p)) ≤ D * (S * sigma 1 (p ^ (2 * m.factorization p)))
    exact lbStep1_sound hp hge h0
  · change lbStep2 N p * (B * p ^ (2 * m.factorization p)) ≤ D * (S * sigma 1 (p ^ (2 * m.factorization p)))
    exact lbStep2_sound hp hge h0

private lemma ubStepE_sound {D U B S p e k : ℕ}
    (hp : p.Prime) (hek : e = k) (h0 : S * D ≤ U * B) :
    (S * sigma 1 (p ^ (2 * e))) * D ≤ ubStepE U p k * (B * p ^ (2 * e)) :=
  ub_step_trunc (pow_pos hp.pos (2 * k)) h0 (ub_eq_factor hp hek)

private lemma lbStepE_sound {D N B S p e k : ℕ}
    (hp : p.Prime) (hek : k ≤ e) (h0 : N * B ≤ D * S) :
    lbStepE N p k * (B * p ^ (2 * e)) ≤ D * (S * sigma 1 (p ^ (2 * e))) :=
  lb_step_trunc (pow_pos hp.pos (2 * k)) h0 (lb_ge_factor hp hek)

private def evalU (U : ℕ) : List (ℕ × Bool × ℕ) → ℕ
  | [] => U
  | (p, true, e) :: xs => evalU (ubStepE U p e) xs
  | (p, false, _) :: xs => evalU (ubStepInf U p) xs

private def evalN (N : ℕ) : List (ℕ × Bool × ℕ) → ℕ
  | [] => N
  | (p, _, e) :: xs => evalN (lbStepE N p e) xs

private def prodB (m : ℕ) : List (ℕ × Bool × ℕ) → ℕ
  | [] => 1
  | (p, _, _) :: xs => p ^ (2 * m.factorization p) * prodB m xs

private def prodS (m : ℕ) : List (ℕ × Bool × ℕ) → ℕ
  | [] => 1
  | (p, _, _) :: xs => sigma 1 (p ^ (2 * m.factorization p)) * prodS m xs

private def FactorSpec (m : ℕ) : ℕ × Bool × ℕ → Prop
  | (p, true, e) => p.Prime ∧ m.factorization p = e
  | (p, false, e) => p.Prime ∧ e ≤ m.factorization p

private lemma evalU_sound {m D : ℕ} :
    ∀ (xs : List (ℕ × Bool × ℕ)) (U B S : ℕ),
      (∀ x ∈ xs, FactorSpec m x) → S * D ≤ U * B →
      (S * prodS m xs) * D ≤ evalU U xs * (B * prodB m xs) := by
  intro xs
  induction xs with
  | nil => intro U B S _ h0; simpa [evalU, prodB, prodS] using h0
  | cons x xs ih =>
    intro U B S hspec h0
    rcases x with ⟨p, b, e⟩
    have hx : FactorSpec m (p, b, e) := hspec _ (by simp)
    have hxs : ∀ y ∈ xs, FactorSpec m y := fun y hy => hspec y (by simp [hy])
    cases b with
    | true =>
      have h1 := ubStepE_sound hx.1 hx.2 h0
      have h2 := ih (ubStepE U p e) (B * p ^ (2 * m.factorization p))
        (S * sigma 1 (p ^ (2 * m.factorization p))) hxs h1
      simpa [evalU, prodB, prodS, mul_assoc] using h2
    | false =>
      have h1 := ubStepInf_sound (eq := m.factorization p) hx.1 hx.1.one_lt le_rfl h0
      have h2 := ih (ubStepInf U p) (B * p ^ (2 * m.factorization p))
        (S * sigma 1 (p ^ (2 * m.factorization p))) hxs h1
      simpa [evalU, prodB, prodS, mul_assoc] using h2

private lemma evalN_sound {m D : ℕ} :
    ∀ (xs : List (ℕ × Bool × ℕ)) (N B S : ℕ),
      (∀ x ∈ xs, FactorSpec m x) → N * B ≤ D * S →
      evalN N xs * (B * prodB m xs) ≤ D * (S * prodS m xs) := by
  intro xs
  induction xs with
  | nil => intro N B S _ h0; simpa [evalN, prodB, prodS] using h0
  | cons x xs ih =>
    intro N B S hspec h0
    rcases x with ⟨p, b, e⟩
    have hx : FactorSpec m (p, b, e) := hspec _ (by simp)
    have hxs : ∀ y ∈ xs, FactorSpec m y := fun y hy => hspec y (by simp [hy])
    have hp : p.Prime := by cases b <;> exact hx.1
    have hge : e ≤ m.factorization p := by cases b; exact hx.2; exact le_of_eq hx.2.symm
    have h1 := lbStepE_sound hp hge h0
    have h2 := ih (lbStepE N p e) (B * p ^ (2 * m.factorization p))
      (S * sigma 1 (p ^ (2 * m.factorization p))) hxs h1
    simpa [evalN, prodB, prodS, mul_assoc] using h2

private lemma prodB_append (m : ℕ) (xs ys : List (ℕ × Bool × ℕ)) :
    prodB m (xs ++ ys) = prodB m xs * prodB m ys := by
  induction xs with
  | nil => simp [prodB]
  | cons x xs ih => rcases x with ⟨p, b, e⟩; simp [prodB, ih, mul_assoc]

private lemma prodS_append (m : ℕ) (xs ys : List (ℕ × Bool × ℕ)) :
    prodS m (xs ++ ys) = prodS m xs * prodS m ys := by
  induction xs with
  | nil => simp [prodS]
  | cons x xs ih => rcases x with ⟨p, b, e⟩; simp [prodS, ih, mul_assoc]

private def pickSplitAux (idx : ℕ) (bestI : Option ℕ) (bestV : ℕ) :
    List (ℕ × Bool × ℕ) → Option ℕ
  | [] => bestI
  | (_, true, _) :: xs => pickSplitAux (Nat.add idx 1) bestI bestV xs
  | (p, false, e) :: xs =>
    let v := Nat.mul (Nat.pow p (Nat.mul 2 e)) (Nat.sub p 1)
    match bestI with
    | none => pickSplitAux (Nat.add idx 1) (some idx) v xs
    | some _ =>
      if Nat.blt v bestV then pickSplitAux (Nat.add idx 1) (some idx) v xs
      else pickSplitAux (Nat.add idx 1) bestI bestV xs

private def replaceAt : ℕ → (ℕ × Bool × ℕ) → List (ℕ × Bool × ℕ) → List (ℕ × Bool × ℕ)
  | _, _, [] => []
  | 0, v, _ :: xs => v :: xs
  | i + 1, v, x :: xs => x :: replaceAt i v xs

private def getAt? : ℕ → List (ℕ × Bool × ℕ) → Option (ℕ × Bool × ℕ)
  | _, [] => none
  | 0, x :: _ => some x
  | i + 1, _ :: xs => getAt? i xs

private lemma replaceAt_prodB {m : ℕ} :
    ∀ (i : ℕ) (xs : List (ℕ × Bool × ℕ)) (p b1 b2 e1 e2),
      getAt? i xs = some (p, b1, e1) →
      prodB m (replaceAt i (p, b2, e2) xs) = prodB m xs := by
  intro i
  induction i with
  | zero =>
    intro xs p b1 b2 e1 e2 h
    cases xs with
    | nil => simp [getAt?] at h
    | cons x xs =>
      simp only [getAt?, Option.some.injEq] at h
      subst h
      rfl
  | succ i ih =>
    intro xs p b1 b2 e1 e2 h
    cases xs with
    | nil => simp [getAt?] at h
    | cons x xs =>
      rcases x with ⟨q, bq, eq⟩
      simp only [getAt?] at h
      simp only [replaceAt, prodB, ih xs p b1 b2 e1 e2 h]

private lemma replaceAt_prodS {m : ℕ} :
    ∀ (i : ℕ) (xs : List (ℕ × Bool × ℕ)) (p b1 b2 e1 e2),
      getAt? i xs = some (p, b1, e1) →
      prodS m (replaceAt i (p, b2, e2) xs) = prodS m xs := by
  intro i
  induction i with
  | zero =>
    intro xs p b1 b2 e1 e2 h
    cases xs with
    | nil => simp [getAt?] at h
    | cons x xs =>
      simp only [getAt?, Option.some.injEq] at h
      subst h
      rfl
  | succ i ih =>
    intro xs p b1 b2 e1 e2 h
    cases xs with
    | nil => simp [getAt?] at h
    | cons x xs =>
      rcases x with ⟨q, bq, eq⟩
      simp only [getAt?] at h
      simp only [replaceAt, prodS, ih xs p b1 b2 e1 e2 h]

private lemma mem_of_getAt? :
    ∀ (i : ℕ) (xs : List (ℕ × Bool × ℕ)) (x : ℕ × Bool × ℕ),
      getAt? i xs = some x → x ∈ xs := by
  intro i
  induction i with
  | zero =>
    intro xs x h
    cases xs with
    | nil => simp [getAt?] at h
    | cons y ys => simp only [getAt?, Option.some.injEq] at h; subst h; simp
  | succ i ih =>
    intro xs x h
    cases xs with
    | nil => simp [getAt?] at h
    | cons y ys => simp only [getAt?] at h; exact List.mem_cons_of_mem y (ih ys x h)

private lemma replaceAt_spec {m : ℕ} :
    ∀ (i : ℕ) (xs : List (ℕ × Bool × ℕ)) (v : ℕ × Bool × ℕ),
      (∀ x ∈ xs, FactorSpec m x) → FactorSpec m v →
      ∀ x ∈ replaceAt i v xs, FactorSpec m x := by
  intro i
  induction i with
  | zero =>
    intro xs v hxs hv x hx
    cases xs with
    | nil => simp [replaceAt] at hx
    | cons y ys =>
      simp only [replaceAt, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact hv
      · exact hxs x (List.mem_cons_of_mem y hmem)
  | succ i ih =>
    intro xs v hxs hv x hx
    cases xs with
    | nil => simp [replaceAt] at hx
    | cons y ys =>
      simp only [replaceAt, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact hxs x (by simp)
      · exact ih ys v (fun z hz => hxs z (List.mem_cons_of_mem y hz)) hv x hmem

private def kill7 : ℕ → List (ℕ × Bool × ℕ) → Bool
  | fuel, items =>
    let U := evalU D2 items
    let N := evalN D2 items
    if Nat.ble T2 (Nat.mul 26 N) || Nat.blt (Nat.mul 26 U) T2 then true
    else match fuel with
      | 0 => false
      | f + 1 =>
        match pickSplitAux 0 none 0 items with
        | none => false
        | some i =>
          match getAt? i items with
          | some (p, false, e) =>
            kill7 f (replaceAt i (p, true, e) items) &&
            kill7 f (replaceAt i (p, false, Nat.add e 1) items)
          | _ => false

private lemma kill7_sound {m : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hD2m : D2 < m ^ 2) :
    ∀ (fuel : ℕ) (items : List (ℕ × Bool × ℕ)),
      kill7 fuel items = true →
      (∀ x ∈ items, FactorSpec m x) →
      prodB m items = m ^ 2 → prodS m items = sigma 1 (m ^ 2) → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro items hk hspec hB hS
    unfold kill7 at hk; dsimp only at hk
    have hU := evalU_sound (D := D2) items D2 1 1 hspec (by simp)
    have hN := evalN_sound (D := D2) items D2 1 1 hspec (by simp)
    simp only [one_mul, hB, hS] at hU hN
    by_cases hcond : (Nat.ble T2 (Nat.mul 26 (evalN D2 items)) || Nat.blt (Nat.mul 26 (evalU D2 items)) T2) = true
    · simp only [Bool.or_eq_true] at hcond
      rcases hcond with hlo | hup
      · exact elim_lower27 (by norm_num) heq hm0 hN (Nat.le_of_ble_eq_true hlo)
      · exact elim_upper27 heq hm0 hD2m hU (lt_of_blt hup)
    · have hf : (Nat.ble T2 (Nat.mul 26 (evalN D2 items)) || Nat.blt (Nat.mul 26 (evalU D2 items)) T2) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [hf] at hk; simp at hk
  | succ f ih =>
    intro items hk hspec hB hS
    unfold kill7 at hk; dsimp only at hk
    have hU := evalU_sound (D := D2) items D2 1 1 hspec (by simp)
    have hN := evalN_sound (D := D2) items D2 1 1 hspec (by simp)
    simp only [one_mul, hB, hS] at hU hN
    by_cases hcond : (Nat.ble T2 (Nat.mul 26 (evalN D2 items)) || Nat.blt (Nat.mul 26 (evalU D2 items)) T2) = true
    · simp only [Bool.or_eq_true] at hcond
      rcases hcond with hlo | hup
      · exact elim_lower27 (by norm_num) heq hm0 hN (Nat.le_of_ble_eq_true hlo)
      · exact elim_upper27 heq hm0 hD2m hU (lt_of_blt hup)
    · have hf : (Nat.ble T2 (Nat.mul 26 (evalN D2 items)) || Nat.blt (Nat.mul 26 (evalU D2 items)) T2) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [hf] at hk
      simp only [Bool.false_eq_true, ↓reduceIte] at hk
      cases hpick : pickSplitAux 0 none 0 items with
      | none => rw [hpick] at hk; simp at hk
      | some i =>
        rw [hpick] at hk; dsimp only at hk
        cases hget : getAt? i items with
        | none => rw [hget] at hk; simp at hk
        | some v =>
          rw [hget] at hk
          rcases v with ⟨p, b, e⟩
          cases b with
          | true => simp at hk
          | false =>
            simp only [Bool.and_eq_true] at hk
            have hv : FactorSpec m (p, false, e) := hspec _ (mem_of_getAt? i items _ hget)
            rcases Nat.eq_or_lt_of_le hv.2 with heq_e | hlt_e
            · exact ih (replaceAt i (p, true, e) items) hk.1
                (replaceAt_spec i items _ hspec ⟨hv.1, heq_e.symm⟩)
                ((replaceAt_prodB i items p false true e e hget).trans hB)
                ((replaceAt_prodS i items p false true e e hget).trans hS)
            · exact ih (replaceAt i (p, false, e + 1) items) hk.2
                (replaceAt_spec i items _ hspec ⟨hv.1, hlt_e⟩)
                ((replaceAt_prodB i items p false false e (e + 1) hget).trans hB)
                ((replaceAt_prodS i items p false false e (e + 1) hget).trans hS)

private def walkP7 (items : List (ℕ × Bool × ℕ)) (N p6 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, w =>
    if Nat.ble w p6 then true
    else
      let w2 := Nat.mul w w
      if Nat.ble (Nat.mul T2 w2) (Nat.mul (Nat.mul 26 N) (Nat.add (Nat.add w2 w) 1)) then true
      else if hasSmallDiv43 w then
        if Nat.ble 2 w then walkP7 items N p6 fuel (Nat.sub w 2) else false
      else
        kill7 10 (items ++ [(w, false, 1)]) &&
        (if Nat.ble 2 w then walkP7 items N p6 fuel (Nat.sub w 2) else false)

private lemma walkP7_sound {m p6 p7 B6 S6 N : ℕ} {items : List (ℕ × Bool × ℕ)}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hD2m : D2 < m ^ 2)
    (hp7 : p7.Prime) (hp7o : p7 % 2 = 1) (h67 : p6 < p7) (he7 : 1 ≤ m.factorization p7)
    (hm2 : m ^ 2 = B6 * p7 ^ (2 * m.factorization p7))
    (hsig : sigma 1 (m ^ 2) = S6 * sigma 1 (p7 ^ (2 * m.factorization p7)))
    (hN : N * B6 ≤ D2 * S6)
    (hspec : ∀ x ∈ items, FactorSpec m x)
    (hB6 : prodB m items = B6) (hS6 : prodS m items = S6) :
    ∀ (fuel w : ℕ), walkP7 items N p6 fuel w = true → p7 ≤ w → w % 2 = 1 → False := by
  intro fuel
  induction fuel with
  | zero => intro w hw; simp [walkP7] at hw
  | succ fuel ih =>
    intro w hw hpw hwo
    unfold walkP7 at hw
    have hnot1 : Nat.ble w p6 = false := by
      rw [Bool.eq_false_iff]; intro h; have := Nat.le_of_ble_eq_true h; omega
    rw [hnot1] at hw
    simp only [Bool.false_eq_true, ↓reduceIte] at hw
    by_cases hlb : Nat.ble (Nat.mul T2 (Nat.mul w w))
        (Nat.mul (Nat.mul 26 N) (Nat.add (Nat.add (Nat.mul w w) w) 1)) = true
    · have hle : T2 * (w * w) ≤ 26 * N * (w * w + w + 1) := Nat.le_of_ble_eq_true hlb
      have hl7 := lb_q_factor hp7 he7 hpw
      have hL := lo_step hN hl7
      rw [← hm2, ← hsig] at hL
      have hDpos : 0 < D2 * w ^ 2 := Nat.mul_pos (by norm_num) (pow_pos (by omega) 2)
      have hND : 27 * (D2 * w ^ 2) ≤ 26 * (N * (w ^ 2 + w + 1)) := by
        have h1 : 27 * (D2 * w ^ 2) = T2 * (w * w) := by ring
        have h2 : 26 * (N * (w ^ 2 + w + 1)) = 26 * N * (w * w + w + 1) := by ring
        omega
      exact elim_lower27 hDpos heq hm0 hL hND
    · have hlb' : Nat.ble (Nat.mul T2 (Nat.mul w w))
          (Nat.mul (Nat.mul 26 N) (Nat.add (Nat.add (Nat.mul w w) w) 1)) = false :=
        Bool.eq_false_iff.mpr hlb
      rw [hlb'] at hw
      simp only [Bool.false_eq_true, ↓reduceIte] at hw
      by_cases hdiv : hasSmallDiv43 w = true
      · rw [hdiv] at hw; simp only [↓reduceIte] at hw
        have hne : p7 ≠ w := fun h => not_prime_of_hasSmallDiv43 hdiv (h ▸ hp7)
        by_cases h2w : Nat.ble 2 w = true
        · rw [h2w] at hw; simp only [↓reduceIte] at hw
          exact ih (w - 2) hw (by omega) (by omega)
        · have h2w' : Nat.ble 2 w = false := Bool.eq_false_iff.mpr h2w
          rw [h2w'] at hw; simp at hw
      · have hdiv' : hasSmallDiv43 w = false := Bool.eq_false_iff.mpr hdiv
        rw [hdiv'] at hw
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hw
        by_cases heqw : p7 = w
        · subst heqw
          have hspec7 : ∀ x ∈ items ++ [(p7, false, 1)], FactorSpec m x := by
            intro x hx
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with hm | rfl
            · exact hspec x hm
            · exact ⟨hp7, he7⟩
          have hB7 : prodB m (items ++ [(p7, false, 1)]) = m ^ 2 := by
            rw [prodB_append, hB6, hm2]; simp [prodB]
          have hS7 : prodS m (items ++ [(p7, false, 1)]) = sigma 1 (m ^ 2) := by
            rw [prodS_append, hS6, hsig]; simp [prodS]
          exact kill7_sound hm0 heq hD2m 10 (items ++ [(p7, false, 1)]) hw.1 hspec7 hB7 hS7
        · by_cases h2w : Nat.ble 2 w = true
          · have hnext := hw.2
            rw [h2w] at hnext; simp only [↓reduceIte] at hnext
            exact ih (w - 2) hnext (by omega) (by omega)
          · have hnext := hw.2
            have h2w' : Nat.ble 2 w = false := Bool.eq_false_iff.mpr h2w
            rw [h2w'] at hnext; simp at hnext

private def refine6 : ℕ → ℕ → List (ℕ × Bool × ℕ) → Bool
  | fuel, p6, items =>
    let U := evalU D2 items
    let N := evalN D2 items
    if Nat.ble T2 (Nat.mul 26 N) then true
    else
      let prod := Nat.mul 26 U
      if Nat.blt prod T2 then
        let u0 := Nat.div T2 (Nat.sub T2 prod)
        let u := if Nat.beq (Nat.mod u0 2) 0 then u0 - 1 else u0
        if walkP7 items N p6 8 u then true
        else match fuel with
          | 0 => false
          | f + 1 =>
            match pickSplitAux 0 none 0 items with
            | none => false
            | some i =>
              match getAt? i items with
              | some (p, false, e) =>
                refine6 f p6 (replaceAt i (p, true, e) items) &&
                refine6 f p6 (replaceAt i (p, false, Nat.add e 1) items)
              | _ => false
      else match fuel with
        | 0 => false
        | f + 1 =>
          match pickSplitAux 0 none 0 items with
          | none => false
          | some i =>
            match getAt? i items with
            | some (p, false, e) =>
              refine6 f p6 (replaceAt i (p, true, e) items) &&
              refine6 f p6 (replaceAt i (p, false, Nat.add e 1) items)
            | _ => false

private lemma p7_le_u_of_U {m D U B6 S6 p7 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp7 : p7.Prime) (hp7o : p7 % 2 = 1)
    (hm2 : m ^ 2 = B6 * p7 ^ (2 * m.factorization p7))
    (hsig : sigma 1 (m ^ 2) = S6 * sigma 1 (p7 ^ (2 * m.factorization p7)))
    (hDm : D * (p7 - 1) < m ^ 2)
    (hU : S6 * D ≤ U * B6)
    (hlt : 26 * U < 27 * D) :
    let u0 := (27 * D) / (27 * D - 26 * U)
    let u := if Nat.beq (Nat.mod u0 2) 0 then u0 - 1 else u0
    p7 ≤ u ∧ u % 2 = 1 := by
  have hU7 := up_step hU (ub_gen_factor p7 (m.factorization p7) hp7)
  rw [← hm2, ← hsig] at hU7
  have hup : 27 * (D * (p7 - 1)) ≤ 26 * (U * p7) := by
    by_contra hlt2
    exact elim_upper27 heq hm0 hDm hU7 (Nat.lt_of_not_ge hlt2)
  have hden_pos : 0 < 27 * D - 26 * U := by omega
  have hmul : (27 * D - 26 * U) * p7 ≤ 27 * D := by
    have hp7_1 : 1 ≤ p7 := hp7.one_le
    zify [hp7_1, le_of_lt hlt] at hup ⊢
    nlinarith only [hup]
  set u0 := (27 * D) / (27 * D - 26 * U)
  have hp7_le_u0 : p7 ≤ u0 :=
    (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  dsimp only
  split_ifs with hev
  · have hev' : u0 % 2 = 0 := Nat.eq_of_beq_eq_true hev
    have : 1 ≤ u0 := le_trans hp7.one_le hp7_le_u0
    constructor <;> omega
  · have hne : u0 % 2 ≠ 0 := fun h => hev (Nat.beq_eq.mpr h)
    exact ⟨hp7_le_u0, by omega⟩

private lemma refine6_sound {m p6 p7 B6 S6 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hD2m : D2 < m ^ 2) (hD2p7 : D2 * (p7 - 1) < m ^ 2)
    (hp7 : p7.Prime) (hp7o : p7 % 2 = 1) (h67 : p6 < p7) (he7 : 1 ≤ m.factorization p7)
    (hm2 : m ^ 2 = B6 * p7 ^ (2 * m.factorization p7))
    (hsig : sigma 1 (m ^ 2) = S6 * sigma 1 (p7 ^ (2 * m.factorization p7))) :
    ∀ (fuel : ℕ) (items : List (ℕ × Bool × ℕ)),
      refine6 fuel p6 items = true →
      (∀ x ∈ items, FactorSpec m x) →
      prodB m items = B6 → prodS m items = S6 → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro items hr hspec hB6 hS6
    unfold refine6 at hr; dsimp only at hr
    have hU := evalU_sound (D := D2) items D2 1 1 hspec (by simp)
    have hN := evalN_sound (D := D2) items D2 1 1 hspec (by simp)
    simp only [one_mul, hB6, hS6] at hU hN
    by_cases hlo : Nat.ble T2 (Nat.mul 26 (evalN D2 items)) = true
    · have hL7 := lo_step hN (show 1 * p7 ^ (2 * m.factorization p7) ≤
          1 * sigma 1 (p7 ^ (2 * m.factorization p7)) by
        simpa using self_le_sigma_one (pow_ne_zero (2 * m.factorization p7) hp7.ne_zero))
      rw [← hm2, ← hsig, mul_one, mul_one] at hL7
      exact elim_lower27 (by norm_num) heq hm0 hL7 (Nat.le_of_ble_eq_true hlo)
    · have hlo' : Nat.ble T2 (Nat.mul 26 (evalN D2 items)) = false := Bool.eq_false_iff.mpr hlo
      rw [hlo'] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      by_cases hlt : Nat.blt (Nat.mul 26 (evalU D2 items)) T2 = true
      · rw [hlt] at hr; simp only [↓reduceIte] at hr
        have hlt' : 26 * evalU D2 items < 27 * D2 := lt_of_blt hlt
        obtain ⟨hp7u, huo⟩ := p7_le_u_of_U hm0 heq hp7 hp7o hm2 hsig hD2p7 hU hlt'
        by_cases hwk : walkP7 items (evalN D2 items) p6 8
            (if Nat.beq (Nat.mod (Nat.div T2 (Nat.sub T2 (Nat.mul 26 (evalU D2 items)))) 2) 0
             then (Nat.div T2 (Nat.sub T2 (Nat.mul 26 (evalU D2 items)))) - 1
             else Nat.div T2 (Nat.sub T2 (Nat.mul 26 (evalU D2 items)))) = true
        · exact walkP7_sound hm0 heq hD2m hp7 hp7o h67 he7 hm2 hsig hN hspec hB6 hS6 8 _ hwk hp7u huo
        · have hwk' : _ = false := Bool.eq_false_iff.mpr hwk
          rw [hwk'] at hr; simp at hr
      · have hlt' : Nat.blt (Nat.mul 26 (evalU D2 items)) T2 = false := Bool.eq_false_iff.mpr hlt
        rw [hlt'] at hr; simp at hr
  | succ f ih =>
    intro items hr hspec hB6 hS6
    unfold refine6 at hr; dsimp only at hr
    have hU := evalU_sound (D := D2) items D2 1 1 hspec (by simp)
    have hN := evalN_sound (D := D2) items D2 1 1 hspec (by simp)
    simp only [one_mul, hB6, hS6] at hU hN
    by_cases hlo : Nat.ble T2 (Nat.mul 26 (evalN D2 items)) = true
    · have hL7 := lo_step hN (show 1 * p7 ^ (2 * m.factorization p7) ≤
          1 * sigma 1 (p7 ^ (2 * m.factorization p7)) by
        simpa using self_le_sigma_one (pow_ne_zero (2 * m.factorization p7) hp7.ne_zero))
      rw [← hm2, ← hsig, mul_one, mul_one] at hL7
      exact elim_lower27 (by norm_num) heq hm0 hL7 (Nat.le_of_ble_eq_true hlo)
    · have hlo' : Nat.ble T2 (Nat.mul 26 (evalN D2 items)) = false := Bool.eq_false_iff.mpr hlo
      rw [hlo'] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      have hsplit_go : (match pickSplitAux 0 none 0 items with
          | none => false
          | some i =>
            match getAt? i items with
            | some (p, false, e) =>
              refine6 f p6 (replaceAt i (p, true, e) items) &&
              refine6 f p6 (replaceAt i (p, false, Nat.add e 1) items)
            | _ => false) = true → False := by
        intro hsp
        cases hpick : pickSplitAux 0 none 0 items with
        | none => rw [hpick] at hsp; simp at hsp
        | some i =>
          rw [hpick] at hsp; dsimp only at hsp
          cases hget : getAt? i items with
          | none => rw [hget] at hsp; simp at hsp
          | some v =>
            rw [hget] at hsp
            rcases v with ⟨p, b, e⟩
            cases b with
            | true => simp at hsp
            | false =>
              simp only [Bool.and_eq_true] at hsp
              have hv : FactorSpec m (p, false, e) := hspec _ (mem_of_getAt? i items _ hget)
              rcases Nat.eq_or_lt_of_le hv.2 with heq_e | hlt_e
              · exact ih (replaceAt i (p, true, e) items) hsp.1
                  (replaceAt_spec i items _ hspec ⟨hv.1, heq_e.symm⟩)
                  ((replaceAt_prodB i items p false true e e hget).trans hB6)
                  ((replaceAt_prodS i items p false true e e hget).trans hS6)
              · exact ih (replaceAt i (p, false, e + 1) items) hsp.2
                  (replaceAt_spec i items _ hspec ⟨hv.1, hlt_e⟩)
                  ((replaceAt_prodB i items p false false e (e + 1) hget).trans hB6)
                  ((replaceAt_prodS i items p false false e (e + 1) hget).trans hS6)
      by_cases hlt : Nat.blt (Nat.mul 26 (evalU D2 items)) T2 = true
      · rw [hlt] at hr; simp only [↓reduceIte] at hr
        have hlt' : 26 * evalU D2 items < 27 * D2 := lt_of_blt hlt
        obtain ⟨hp7u, huo⟩ := p7_le_u_of_U hm0 heq hp7 hp7o hm2 hsig hD2p7 hU hlt'
        by_cases hwk : walkP7 items (evalN D2 items) p6 8
            (if Nat.beq (Nat.mod (Nat.div T2 (Nat.sub T2 (Nat.mul 26 (evalU D2 items)))) 2) 0
             then (Nat.div T2 (Nat.sub T2 (Nat.mul 26 (evalU D2 items)))) - 1
             else Nat.div T2 (Nat.sub T2 (Nat.mul 26 (evalU D2 items)))) = true
        · exact walkP7_sound hm0 heq hD2m hp7 hp7o h67 he7 hm2 hsig hN hspec hB6 hS6 8 _ hwk hp7u huo
        · have hwk' : _ = false := Bool.eq_false_iff.mpr hwk
          rw [hwk'] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
          exact hsplit_go hr
      · have hlt' : Nat.blt (Nat.mul 26 (evalU D2 items)) T2 = false := Bool.eq_false_iff.mpr hlt
        rw [hlt'] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
        exact hsplit_go hr

private def fastWalkP7 (N6 p6 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, w =>
    if Nat.ble w p6 then true
    else
      let w2 := Nat.mul w w
      if Nat.ble (Nat.mul T1 w2) (Nat.mul (Nat.mul 26 N6) (Nat.add (Nat.add w2 w) 1)) then true
      else if hasSmallDiv43 w && Nat.ble 2 w then fastWalkP7 N6 p6 fuel (Nat.sub w 2)
      else false

private lemma fastWalkP7_sound {m p6 p7 B6 S6 N6 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp7 : p7.Prime) (hp7o : p7 % 2 = 1) (h67 : p6 < p7) (he7 : 1 ≤ m.factorization p7)
    (hm2 : m ^ 2 = B6 * p7 ^ (2 * m.factorization p7))
    (hsig : sigma 1 (m ^ 2) = S6 * sigma 1 (p7 ^ (2 * m.factorization p7)))
    (hN6 : N6 * B6 ≤ D1 * S6) :
    ∀ (fuel w : ℕ), fastWalkP7 N6 p6 fuel w = true → p7 ≤ w → w % 2 = 1 → False := by
  intro fuel
  induction fuel with
  | zero => intro w hw; simp [fastWalkP7] at hw
  | succ fuel ih =>
    intro w hw hpw hwo
    unfold fastWalkP7 at hw
    have hnot1 : Nat.ble w p6 = false := by
      rw [Bool.eq_false_iff]; intro h; have := Nat.le_of_ble_eq_true h; omega
    rw [hnot1] at hw
    simp only [Bool.false_eq_true, ↓reduceIte] at hw
    by_cases hlb : Nat.ble (Nat.mul T1 (Nat.mul w w))
        (Nat.mul (Nat.mul 26 N6) (Nat.add (Nat.add (Nat.mul w w) w) 1)) = true
    · have hle : T1 * (w * w) ≤ 26 * N6 * (w * w + w + 1) := Nat.le_of_ble_eq_true hlb
      have hl7 := lb_q_factor hp7 he7 hpw
      have hL := lo_step hN6 hl7
      rw [← hm2, ← hsig] at hL
      have hDpos : 0 < D1 * w ^ 2 := Nat.mul_pos (by norm_num) (pow_pos (by omega) 2)
      have hND : 27 * (D1 * w ^ 2) ≤ 26 * (N6 * (w ^ 2 + w + 1)) := by
        have h1 : 27 * (D1 * w ^ 2) = T1 * (w * w) := by ring
        have h2 : 26 * (N6 * (w ^ 2 + w + 1)) = 26 * N6 * (w * w + w + 1) := by ring
        omega
      exact elim_lower27 hDpos heq hm0 hL hND
    · have hlb' : Nat.ble (Nat.mul T1 (Nat.mul w w))
          (Nat.mul (Nat.mul 26 N6) (Nat.add (Nat.add (Nat.mul w w) w) 1)) = false :=
        Bool.eq_false_iff.mpr hlb
      rw [hlb'] at hw
      simp only [Bool.false_eq_true, ↓reduceIte] at hw
      by_cases hcond : (hasSmallDiv43 w && Nat.ble 2 w) = true
      · rw [hcond] at hw; simp only [↓reduceIte] at hw
        simp only [Bool.and_eq_true] at hcond
        have hne : p7 ≠ w := fun h => not_prime_of_hasSmallDiv43 hcond.1 (h ▸ hp7)
        exact ih (w - 2) hw (by omega) (by omega)
      · have hcond' : (hasSmallDiv43 w && Nat.ble 2 w) = false := Bool.eq_false_iff.mpr hcond
        rw [hcond'] at hw; simp at hw

private def fastRefineD1 (p6 : ℕ) (U N : ℕ) : List (ℕ × ℕ) → Bool
  | [] =>
    if Nat.ble T1 (Nat.mul 26 N) then true
    else
      let prod := Nat.mul 26 U
      if Nat.blt prod T1 then
        let u0 := Nat.div T1 (Nat.sub T1 prod)
        let u := if Nat.beq (Nat.mod u0 2) 0 then u0 - 1 else u0
        fastWalkP7 N p6 8 u
      else false
  | (p, em) :: rest =>
    if Nat.ble T1 (Nat.mul 26 N) then true
    else if Nat.beq em 1 then
      fastRefineD1 p6 (ubStep1 U p) (lbStep1 N p) rest &&
      fastRefineD1 p6 (ubStepInf U p) (lbStep2 N p) rest
    else
      fastRefineD1 p6 (ubStepInf U p) (lbStep2 N p) rest

private def prodB2 (m : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, _) :: xs => p ^ (2 * m.factorization p) * prodB2 m xs

private def prodS2 (m : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, _) :: xs => sigma 1 (p ^ (2 * m.factorization p)) * prodS2 m xs

private lemma prodB2_le_prodS2 {m : ℕ} :
    ∀ xs : List (ℕ × ℕ), (∀ x ∈ xs, x.1.Prime) → prodB2 m xs ≤ prodS2 m xs := by
  intro xs
  induction xs with
  | nil => intro _; simp [prodB2, prodS2]
  | cons x xs ih =>
    intro h
    rcases x with ⟨p, em⟩
    have hp : p.Prime := h (p, em) (by simp)
    have h1 : p ^ (2 * m.factorization p) ≤ sigma 1 (p ^ (2 * m.factorization p)) :=
      self_le_sigma_one (pow_ne_zero _ hp.ne_zero)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    exact Nat.mul_le_mul h1 h2

private lemma fastRefineD1_sound {m p6 p7 B6 S6 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m)
    (hD1p7 : D1 * (p7 - 1) < m ^ 2)
    (hp7 : p7.Prime) (hp7o : p7 % 2 = 1) (h67 : p6 < p7) (he7 : 1 ≤ m.factorization p7)
    (hm2 : m ^ 2 = B6 * p7 ^ (2 * m.factorization p7))
    (hsig : sigma 1 (m ^ 2) = S6 * sigma 1 (p7 ^ (2 * m.factorization p7))) :
    ∀ (rest : List (ℕ × ℕ)) (U N B0 S0 : ℕ),
      fastRefineD1 p6 U N rest = true →
      (∀ x ∈ rest, x.1.Prime ∧ x.1 ∣ m ∧ EmValid x.1 x.2) →
      B0 * prodB2 m rest = B6 → S0 * prodS2 m rest = S6 →
      S0 * D1 ≤ U * B0 → N * B0 ≤ D1 * S0 → False := by
  intro rest
  induction rest with
  | nil =>
    intro U N B0 S0 hr _ hB hS hU hN
    simp only [prodB2, prodS2, mul_one] at hB hS
    subst hB; subst hS
    unfold fastRefineD1 at hr
    by_cases hlo : Nat.ble T1 (Nat.mul 26 N) = true
    · have hL7 := lo_step hN (show 1 * p7 ^ (2 * m.factorization p7) ≤
          1 * sigma 1 (p7 ^ (2 * m.factorization p7)) by
        simpa using self_le_sigma_one (pow_ne_zero (2 * m.factorization p7) hp7.ne_zero))
      rw [← hm2, ← hsig, mul_one, mul_one] at hL7
      exact elim_lower27 (by norm_num) heq hm0 hL7 (Nat.le_of_ble_eq_true hlo)
    · have hlo' : Nat.ble T1 (Nat.mul 26 N) = false := Bool.eq_false_iff.mpr hlo
      rw [hlo'] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      by_cases hlt : Nat.blt (Nat.mul 26 U) T1 = true
      · rw [hlt] at hr; simp only [↓reduceIte] at hr
        have hlt' : 26 * U < 27 * D1 := lt_of_blt hlt
        obtain ⟨hp7u, huo⟩ := p7_le_u_of_U hm0 heq hp7 hp7o hm2 hsig hD1p7 hU hlt'
        exact fastWalkP7_sound hm0 heq hp7 hp7o h67 he7 hm2 hsig hN 8 _ hr hp7u huo
      · have hlt' : Nat.blt (Nat.mul 26 U) T1 = false := Bool.eq_false_iff.mpr hlt
        rw [hlt'] at hr; simp at hr
  | cons hd rest ih =>
    intro U N B0 S0 hr hrest hB hS hU hN
    rcases hd with ⟨p, em⟩
    unfold fastRefineD1 at hr
    by_cases hlo : Nat.ble T1 (Nat.mul 26 N) = true
    · have hle_rest : prodB2 m ((p, em) :: rest) ≤ prodS2 m ((p, em) :: rest) :=
        prodB2_le_prodS2 _ (fun y hy => (hrest y hy).1)
      have hL6 := lo_step hN (show 1 * prodB2 m ((p, em) :: rest) ≤ 1 * prodS2 m ((p, em) :: rest) by
        simpa using hle_rest)
      rw [hB, hS, mul_one, mul_one] at hL6
      have hL7 := lo_step hL6 (show 1 * p7 ^ (2 * m.factorization p7) ≤
          1 * sigma 1 (p7 ^ (2 * m.factorization p7)) by
        simpa using self_le_sigma_one (pow_ne_zero (2 * m.factorization p7) hp7.ne_zero))
      rw [← hm2, ← hsig, mul_one, mul_one] at hL7
      exact elim_lower27 (by norm_num) heq hm0 hL7 (Nat.le_of_ble_eq_true hlo)
    · have hlo' : Nat.ble T1 (Nat.mul 26 N) = false := Bool.eq_false_iff.mpr hlo
      rw [hlo'] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      have hhd := hrest (p, em) (by simp)
      have htl : ∀ y ∈ rest, y.1.Prime ∧ y.1 ∣ m ∧ EmValid y.1 y.2 := fun y hy => hrest y (by simp [hy])
      have hB' : (B0 * p ^ (2 * m.factorization p)) * prodB2 m rest = B6 := by
        simpa [prodB2, mul_assoc] using hB
      have hS' : (S0 * sigma 1 (p ^ (2 * m.factorization p))) * prodS2 m rest = S6 := by
        simpa [prodS2, mul_assoc] using hS
      have hge := em_le_fact hm0 hm3 hm7 hhd.1 hhd.2.1 hhd.2.2
      by_cases hem1 : Nat.beq em 1 = true
      · rw [hem1] at hr; simp only [↓reduceIte, Bool.and_eq_true] at hr
        have hem_eq : em = 1 := Nat.eq_of_beq_eq_true hem1
        subst hem_eq
        rcases Nat.eq_or_lt_of_le hge with h1 | h2
        · exact ih (ubStep1 U p) (lbStep1 N p) _ _ hr.1 htl hB' hS'
            (ubStep1_sound hhd.1 h1.symm hU) (lbStep1_sound hhd.1 hge hN)
        · exact ih (ubStepInf U p) (lbStep2 N p) _ _ hr.2 htl hB' hS'
            (ubStepInf_sound hhd.1 hhd.1.one_lt le_rfl hU) (lbStep2_sound hhd.1 h2 hN)
      · have hem1' : Nat.beq em 1 = false := Bool.eq_false_iff.mpr hem1
        rw [hem1'] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
        have hem2 : em = 2 := by
          rcases hhd.2.2 with rfl | ⟨rfl, _⟩
          · exfalso; simp at hem1'
          · rfl
        subst hem2
        exact ih (ubStepInf U p) (lbStep2 N p) _ _ hr htl hB' hS'
          (ubStepInf_sound hhd.1 hhd.1.one_lt le_rfl hU) (lbStep2_sound hhd.1 hge hN)

private def checkOneP6 (p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 U5 N5 p6 e6 : ℕ) : Bool :=
  let num := Nat.mul T1 (Nat.sub p6 1)
  let prod := Nat.mul (Nat.mul 26 U5) p6
  if Nat.blt prod num then
    let u0 := Nat.div num (Nat.sub num prod)
    let u := if Nat.beq (Nat.mod u0 2) 0 then u0 - 1 else u0
    let quickOk :=
      if Nat.ble u p6 then true
      else
        let p2s := Nat.mul p6 p6
        let u2 := Nat.mul u u
        Nat.ble (Nat.mul (Nat.mul T1 p2s) u2)
          (Nat.mul (Nat.mul (Nat.mul 26 N5) (Nat.add (Nat.add p2s p6) 1)) (Nat.add (Nat.add u2 u) 1))
    if quickOk then true
    else
      let N6 := lbStepFast N5 p6 e6
      if Nat.ble T1 (Nat.mul 26 N6) then true
      else if fastWalkP7 N6 p6 6 u then true
      else if fastRefineD1 p6 D1 D1 [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5), (p6, e6)] then true
      else
        refine6 12 p6 [(p1, false, e1), (p2, false, e2), (p3, false, e3),
          (p4, false, e4), (p5, false, e5), (p6, false, e6)]
  else
    let N6 := lbStepFast N5 p6 e6
    if Nat.ble T1 (Nat.mul 26 N6) then true
    else if fastRefineD1 p6 D1 D1 [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5), (p6, e6)] then true
    else
      refine6 12 p6 [(p1, false, e1), (p2, false, e2), (p3, false, e3),
        (p4, false, e4), (p5, false, e5), (p6, false, e6)]

private lemma checkOneP6_sound {m p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 p6 e6 p7 U5 N5 B5 S5 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m)
    (hD1p67 : D1 * (p6 - 1) * (p7 - 1) < m ^ 2)
    (hD1p7 : D1 * (p7 - 1) < m ^ 2)
    (hD2m : D2 < m ^ 2) (hD2p7 : D2 * (p7 - 1) < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h1d : p1 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hem1 : EmValid p1 e1) (hem2 : EmValid p2 e2) (hem3 : EmValid p3 e3)
    (hem4 : EmValid p4 e4) (hem5 : EmValid p5 e5) (hem6 : EmValid p6 e6)
    (hp7o : p7 % 2 = 1) (h67 : p6 < p7) (he6 : 1 ≤ m.factorization p6) (he7 : 1 ≤ m.factorization p7)
    (hB5 : B5 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5))
    (hS5 : S5 = sigma 1 (p1 ^ (2 * m.factorization p1)) * sigma 1 (p2 ^ (2 * m.factorization p2)) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)))
    (hm2 : m ^ 2 = B5 * p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7))
    (hsig : sigma 1 (m ^ 2) = S5 * sigma 1 (p6 ^ (2 * m.factorization p6)) * sigma 1 (p7 ^ (2 * m.factorization p7)))
    (hU5 : S5 * D1 ≤ U5 * B5) (hN5 : N5 * B5 ≤ D1 * S5)
    (hcheck : checkOneP6 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 U5 N5 p6 e6 = true) : False := by
  set B6 := B5 * p6 ^ (2 * m.factorization p6)
  set S6 := S5 * sigma 1 (p6 ^ (2 * m.factorization p6))
  have hN6 : lbStepFast N5 p6 e6 * B6 ≤ D1 * S6 := lbStepFast_sound hm0 hm3 hm7 hp6 h6d hem6 hN5
  have href_all : fastRefineD1 p6 D1 D1 [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5), (p6, e6)] = true → False := by
    intro hfr
    have hrest : ∀ x ∈ [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5), (p6, e6)],
        x.1.Prime ∧ x.1 ∣ m ∧ EmValid x.1 x.2 := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hp1, h1d, hem1⟩
      · exact ⟨hp2, h2d, hem2⟩
      · exact ⟨hp3, h3d, hem3⟩
      · exact ⟨hp4, h4d, hem4⟩
      · exact ⟨hp5, h5d, hem5⟩
      · exact ⟨hp6, h6d, hem6⟩
    have hB6eq : 1 * prodB2 m [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5), (p6, e6)] = B6 := by
      dsimp only [B6]; rw [hB5]; simp [prodB2]; ring
    have hS6eq : 1 * prodS2 m [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5), (p6, e6)] = S6 := by
      dsimp only [S6]; rw [hS5]; simp [prodS2]; ring
    exact fastRefineD1_sound hm0 heq hm3 hm7 hD1p7 hp7 hp7o h67 he7 hm2 hsig
      _ D1 D1 1 1 hfr hrest hB6eq hS6eq (by simp) (by simp)
  have href2_all : refine6 12 p6 [(p1, false, e1), (p2, false, e2), (p3, false, e3),
      (p4, false, e4), (p5, false, e5), (p6, false, e6)] = true → False := by
    intro hr
    have hspec : ∀ x ∈ [(p1, false, e1), (p2, false, e2), (p3, false, e3),
        (p4, false, e4), (p5, false, e5), (p6, false, e6)], FactorSpec m x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hp1, em_le_fact hm0 hm3 hm7 hp1 h1d hem1⟩
      · exact ⟨hp2, em_le_fact hm0 hm3 hm7 hp2 h2d hem2⟩
      · exact ⟨hp3, em_le_fact hm0 hm3 hm7 hp3 h3d hem3⟩
      · exact ⟨hp4, em_le_fact hm0 hm3 hm7 hp4 h4d hem4⟩
      · exact ⟨hp5, em_le_fact hm0 hm3 hm7 hp5 h5d hem5⟩
      · exact ⟨hp6, em_le_fact hm0 hm3 hm7 hp6 h6d hem6⟩
    have hB6eq : prodB m [(p1, false, e1), (p2, false, e2), (p3, false, e3),
        (p4, false, e4), (p5, false, e5), (p6, false, e6)] = B6 := by
      dsimp only [B6]; rw [hB5]; simp [prodB]; ring
    have hS6eq : prodS m [(p1, false, e1), (p2, false, e2), (p3, false, e3),
        (p4, false, e4), (p5, false, e5), (p6, false, e6)] = S6 := by
      dsimp only [S6]; rw [hS5]; simp [prodS]; ring
    exact refine6_sound hm0 heq hD2m hD2p7 hp7 hp7o h67 he7 hm2 hsig 12 _ hr hspec hB6eq hS6eq
  have hN6_kill : Nat.ble T1 (Nat.mul 26 (lbStepFast N5 p6 e6)) = true → False := by
    intro hlo
    have hL7 := lo_step hN6 (show 1 * p7 ^ (2 * m.factorization p7) ≤
        1 * sigma 1 (p7 ^ (2 * m.factorization p7)) by
      simpa using self_le_sigma_one (pow_ne_zero (2 * m.factorization p7) hp7.ne_zero))
    rw [← hm2, ← hsig, mul_one, mul_one] at hL7
    exact elim_lower27 (by norm_num) heq hm0 hL7 (Nat.le_of_ble_eq_true hlo)
  unfold checkOneP6 at hcheck; dsimp only at hcheck
  by_cases hlt : Nat.blt (Nat.mul (Nat.mul 26 U5) p6) (Nat.mul T1 (Nat.sub p6 1)) = true
  · rw [hlt] at hcheck; simp only [↓reduceIte] at hcheck
    have hU67 := up_step (up_step hU5 (ub_gen_factor p6 (m.factorization p6) hp6))
      (ub_gen_factor p7 (m.factorization p7) hp7)
    rw [← hm2, ← hsig] at hU67
    have hup : 27 * (D1 * (p6 - 1) * (p7 - 1)) ≤ 26 * (U5 * p6 * p7) := by
      by_contra hlt2
      exact elim_upper27 heq hm0 hD1p67 hU67 (Nat.lt_of_not_ge hlt2)
    have hlt' : 26 * U5 * p6 < T1 * (p6 - 1) := lt_of_blt hlt
    have hden_pos : 0 < T1 * (p6 - 1) - 26 * U5 * p6 := by omega
    have hmul : (T1 * (p6 - 1) - 26 * U5 * p6) * p7 ≤ T1 * (p6 - 1) := by
      have hp7_1 : 1 ≤ p7 := hp7.one_le
      have hup' : T1 * (p6 - 1) * (p7 - 1) ≤ 26 * U5 * p6 * p7 := by
        have h1 : T1 * (p6 - 1) * (p7 - 1) = 27 * (D1 * (p6 - 1) * (p7 - 1)) := by ring
        have h2 : 26 * U5 * p6 * p7 = 26 * (U5 * p6 * p7) := by ring
        omega
      zify [hp7_1, le_of_lt hlt'] at hup' ⊢
      nlinarith only [hup']
    set u0 := Nat.div (Nat.mul T1 (Nat.sub p6 1))
      (Nat.sub (Nat.mul T1 (Nat.sub p6 1)) (Nat.mul (Nat.mul 26 U5) p6))
    have hp7_le_u0 : p7 ≤ u0 :=
      (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
    set u := if Nat.beq (Nat.mod u0 2) 0 then u0 - 1 else u0
    have hp7u : p7 ≤ u ∧ u % 2 = 1 := by
      dsimp only [u]
      split_ifs with hev
      · have hev' : u0 % 2 = 0 := Nat.eq_of_beq_eq_true hev
        have : 1 ≤ u0 := le_trans hp7.one_le hp7_le_u0
        constructor <;> omega
      · have hne : u0 % 2 ≠ 0 := fun h => hev (Nat.beq_eq.mpr h)
        exact ⟨hp7_le_u0, by omega⟩
    have hnot_up6 : Nat.ble u p6 = false := by
      rw [Bool.eq_false_iff]; intro h; have := Nat.le_of_ble_eq_true h; omega
    rw [hnot_up6] at hcheck
    simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
    by_cases hqk : Nat.ble (Nat.mul (Nat.mul T1 (Nat.mul p6 p6)) (Nat.mul u u))
        (Nat.mul (Nat.mul (Nat.mul 26 N5) (Nat.add (Nat.add (Nat.mul p6 p6) p6) 1))
          (Nat.add (Nat.add (Nat.mul u u) u) 1)) = true
    · have hle : T1 * (p6 * p6) * (u * u) ≤ 26 * N5 * (p6 * p6 + p6 + 1) * (u * u + u + 1) :=
        Nat.le_of_ble_eq_true hqk
      have hl6 := lb_q_factor hp6 he6 le_rfl
      have hl7 := lb_q_factor hp7 he7 hp7u.1
      have hL := lo_step (lo_step hN5 hl6) hl7
      rw [← hm2, ← hsig] at hL
      have hDpos : 0 < D1 * p6 ^ 2 * u ^ 2 :=
        Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hp6.pos 2)) (pow_pos (by omega) 2)
      have hND : 27 * (D1 * p6 ^ 2 * u ^ 2) ≤ 26 * (N5 * (p6 ^ 2 + p6 + 1) * (u ^ 2 + u + 1)) := by
        have h1 : 27 * (D1 * p6 ^ 2 * u ^ 2) = T1 * (p6 * p6) * (u * u) := by ring
        have h2 : 26 * (N5 * (p6 ^ 2 + p6 + 1) * (u ^ 2 + u + 1)) =
            26 * N5 * (p6 * p6 + p6 + 1) * (u * u + u + 1) := by ring
        omega
      exact elim_lower27 hDpos heq hm0 hL hND
    · have hqk' : _ = false := Bool.eq_false_iff.mpr hqk
      rw [hqk'] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
      by_cases hlo : Nat.ble T1 (Nat.mul 26 (lbStepFast N5 p6 e6)) = true
      · exact hN6_kill hlo
      · have hlo' : _ = false := Bool.eq_false_iff.mpr hlo
        rw [hlo'] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
        by_cases hfw : fastWalkP7 (lbStepFast N5 p6 e6) p6 6 u = true
        · exact fastWalkP7_sound hm0 heq hp7 hp7o h67 he7 hm2 hsig hN6 6 u hfw hp7u.1 hp7u.2
        · have hfw' : _ = false := Bool.eq_false_iff.mpr hfw
          rw [hfw'] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
          by_cases hfr : fastRefineD1 p6 D1 D1 [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5), (p6, e6)] = true
          · exact href_all hfr
          · have hfr' : _ = false := Bool.eq_false_iff.mpr hfr
            rw [hfr'] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
            exact href2_all hcheck
  · have hlt' : _ = false := Bool.eq_false_iff.mpr hlt
    rw [hlt'] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
    by_cases hlo : Nat.ble T1 (Nat.mul 26 (lbStepFast N5 p6 e6)) = true
    · exact hN6_kill hlo
    · have hlo' : _ = false := Bool.eq_false_iff.mpr hlo
      rw [hlo'] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
      by_cases hfr : fastRefineD1 p6 D1 D1 [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5), (p6, e6)] = true
      · exact href_all hfr
      · have hfr' : _ = false := Bool.eq_false_iff.mpr hfr
        rw [hfr'] at hcheck; simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
        exact href2_all hcheck

private def stopAt2 (U : ℕ) : List (ℕ × ℕ) → Bool
  | (p, _) :: (q, _) :: _ =>
    Nat.blt (Nat.mul (Nat.mul (Nat.mul 26 U) p) q) (Nat.mul (Nat.mul T1 (Nat.sub p 1)) (Nat.sub q 1))
  | _ => false

private def ubRem : ℕ → ℕ → List (ℕ × ℕ) → Option ℕ
  | 0, U, _ => some U
  | _, _, [] => none
  | k + 1, U, (q, _) :: qs => ubRem k (ubStepInf U q) qs

private def stopAt (rem U : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  match ubRem rem U ps with
  | none => false
  | some Urem => Nat.blt (Nat.mul 26 Urem) T1

private def prodBList (m : ℕ) : List ℕ → ℕ
  | [] => 1
  | q :: qs => q ^ (2 * m.factorization q) * prodBList m qs

private def prodSList (m : ℕ) : List ℕ → ℕ
  | [] => 1
  | q :: qs => sigma 1 (q ^ (2 * m.factorization q)) * prodSList m qs

private lemma ubRem_sound {m : ℕ} :
    ∀ (qs : List ℕ) (ps : List (ℕ × ℕ)) (x U Urem B0 S0 : ℕ),
      qs.Pairwise (· < ·) →
      (∀ q ∈ qs, q.Prime) →
      (∀ q ∈ qs, x ≤ q) →
      PrimeSuffix x ps →
      ubRem qs.length U ps = some Urem →
      S0 * D1 ≤ U * B0 →
      (S0 * prodSList m qs) * D1 ≤ Urem * (B0 * prodBList m qs) := by
  intro qs
  induction qs with
  | nil =>
    intro ps x U Urem B0 S0 _ _ _ _ hrem h0
    simp only [List.length_nil, ubRem, Option.some.injEq] at hrem
    subst hrem
    simpa [prodBList, prodSList] using h0
  | cons q qs ih =>
    intro ps x U Urem B0 S0 hpw hpr hge hsuf hrem h0
    cases ps with
    | nil => simp [ubRem] at hrem
    | cons hd tl =>
      rcases hd with ⟨r, em⟩
      simp only [List.length_cons, ubRem] at hrem
      have hq : q.Prime := hpr q (by simp)
      have hxq : x ≤ q := hge q (by simp)
      have hrq : r ≤ q := hsuf.1 q hq hxq
      have hr1 : 1 < r := by have := hsuf.2.1; omega
      have h1 := ubStepInf_sound (eq := m.factorization q) hq hr1 hrq h0
      have hpw' := (List.pairwise_cons.mp hpw)
      have hge' : ∀ q' ∈ qs, r + 1 ≤ q' := fun q' hq' => by
        have hlt := hpw'.1 q' hq'
        omega
      have h2 := ih tl (r + 1) (ubStepInf U r) Urem
        (B0 * q ^ (2 * m.factorization q)) (S0 * sigma 1 (q ^ (2 * m.factorization q)))
        hpw'.2 (fun q' hq' => hpr q' (by simp [hq'])) hge' hsuf.2.2.2.2 hrem h1
      simpa [prodBList, prodSList, mul_assoc] using h2

private lemma stopAt_sound {m : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) (hD1m : D1 < m ^ 2)
    {qs : List ℕ} {ps : List (ℕ × ℕ)} {x U B0 S0 : ℕ}
    (hpw : qs.Pairwise (· < ·)) (hpr : ∀ q ∈ qs, q.Prime) (hge : ∀ q ∈ qs, x ≤ q)
    (hsuf : PrimeSuffix x ps) (hstop : stopAt qs.length U ps = true)
    (hB : B0 * prodBList m qs = m ^ 2) (hS : S0 * prodSList m qs = sigma 1 (m ^ 2))
    (hU : S0 * D1 ≤ U * B0) : False := by
  unfold stopAt at hstop
  cases hrem : ubRem qs.length U ps with
  | none => rw [hrem] at hstop; simp at hstop
  | some Urem =>
    rw [hrem] at hstop
    have hlt : 26 * Urem < 27 * D1 := lt_of_blt hstop
    have hU' := ubRem_sound (m := m) qs ps x U Urem B0 S0 hpw hpr hge hsuf hrem hU
    rw [hB, hS] at hU'
    exact elim_upper27 heq hm0 hD1m hU' hlt

private lemma stopAt2_sound {m p6 p7 B5 S5 U5 x : ℕ} {ps : List (ℕ × ℕ)}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hD1p67 : D1 * (p6 - 1) * (p7 - 1) < m ^ 2)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (h67 : p6 < p7) (hx6 : x ≤ p6)
    (hsuf : PrimeSuffix x ps) (hstop : stopAt2 U5 ps = true)
    (hm2 : m ^ 2 = B5 * p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7))
    (hsig : sigma 1 (m ^ 2) = S5 * sigma 1 (p6 ^ (2 * m.factorization p6)) * sigma 1 (p7 ^ (2 * m.factorization p7)))
    (hU5 : S5 * D1 ≤ U5 * B5) : False := by
  rcases ps with _ | ⟨⟨r, er⟩, _ | ⟨⟨s, es⟩, tl⟩⟩
  · simp [stopAt2] at hstop
  · simp [stopAt2] at hstop
  · unfold stopAt2 at hstop
    have hlt : 26 * U5 * r * s < T1 * (r - 1) * (s - 1) := lt_of_blt hstop
    have hr6 : r ≤ p6 := hsuf.1 p6 hp6 hx6
    have hr1 : 1 < r := by have := hsuf.2.1; omega
    have hs7 : s ≤ p7 := hsuf.2.2.2.2.1 p7 hp7 (by omega)
    have hs1 : 1 < s := by have := hsuf.2.2.2.2.2.1; omega
    have hu6 := ub_q_factor (eq := m.factorization p6) hp6 hr1 hr6
    have hu7 := ub_q_factor (eq := m.factorization p7) hp7 hs1 hs7
    have hU := up_step (up_step hU5 hu6) hu7
    rw [← hm2, ← hsig] at hU
    have hDm : D1 * (r - 1) * (s - 1) < m ^ 2 := by
      have hle : D1 * (r - 1) * (s - 1) ≤ D1 * (p6 - 1) * (p7 - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left D1 (by omega)) (by omega)
      exact lt_of_le_of_lt hle hD1p67
    have hND : 26 * (U5 * r * s) < 27 * (D1 * (r - 1) * (s - 1)) := by
      have h1 : 26 * (U5 * r * s) = 26 * U5 * r * s := by ring
      have h2 : 27 * (D1 * (r - 1) * (s - 1)) = T1 * (r - 1) * (s - 1) := by ring
      omega
    exact elim_upper27 heq hm0 hDm hU hND

private def checkTree (stop : List (ℕ × ℕ) → Bool) (step : ℕ → ℕ → List (ℕ × ℕ) → Bool) :
    ℕ → List (ℕ × ℕ) → Bool × List (ℕ × ℕ)
  | 0, [] => (false, [])
  | 0, (p, em) :: ps =>
    if stop ((p, em) :: ps) then (true, [])
    else match ps with
      | [] => (false, [])
      | _ :: _ => (step p em ps, ps)
  | d + 1, ps =>
    match checkTree stop step d ps with
    | (false, _) => (false, [])
    | (true, []) => (true, [])
    | (true, r1) => checkTree stop step d r1

private def checkAll (stop : List (ℕ × ℕ) → Bool) (step : ℕ → ℕ → List (ℕ × ℕ) → Bool)
    (d : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  match checkTree stop step d ps with
  | (true, []) => true
  | _ => false

private lemma checkTree_sound {stop : List (ℕ × ℕ) → Bool} {step : ℕ → ℕ → List (ℕ × ℕ) → Bool}
    {qt : ℕ} (hqt : qt.Prime)
    (hstop : ∀ y qs, PrimeSuffix y qs → stop qs = true → y ≤ qt → False)
    (hstep : ∀ p em qs, PrimeSuffix (p + 1) qs → EmValid p em → step p em qs = true → qt = p → False) :
    ∀ (d x : ℕ) (ps r : List (ℕ × ℕ)),
      PrimeSuffix x ps → x ≤ qt → checkTree stop step d ps = (true, r) →
      (r = [] → False) ∧ (r ≠ [] → ∃ y, y ≤ qt ∧ PrimeSuffix y r) := by
  intro d
  induction d with
  | zero =>
    intro x ps r hsuf hxq hres
    cases ps with
    | nil => simp [checkTree] at hres
    | cons hd tl =>
      rcases hd with ⟨p, em⟩
      unfold checkTree at hres
      by_cases hst : stop ((p, em) :: tl) = true
      · exact False.elim (hstop x ((p, em) :: tl) hsuf hst hxq)
      · have hst' : stop ((p, em) :: tl) = false := Bool.eq_false_iff.mpr hst
        rw [hst'] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
        cases tl with
        | nil => simp at hres
        | cons hd2 tl2 =>
          simp only [Prod.mk.injEq] at hres
          rcases hres with ⟨hstep_ok, rfl⟩
          have hpq : p ≤ qt := hsuf.1 qt hqt hxq
          have hne : qt ≠ p := fun heq => hstep p em (hd2 :: tl2) hsuf.2.2.2.2 hsuf.2.2.2.1 hstep_ok heq
          refine ⟨fun h => by simp at h, fun _ => ⟨p + 1, by omega, hsuf.2.2.2.2⟩⟩
  | succ d ih =>
    intro x ps r hsuf hxq hres
    unfold checkTree at hres
    cases h1 : checkTree stop step d ps with
    | mk b r1 =>
      rw [h1] at hres
      cases b with
      | false => simp at hres
      | true =>
        have ih1 := ih x ps r1 hsuf hxq h1
        cases r1 with
        | nil => exact False.elim (ih1.1 rfl)
        | cons hd1 tl1 =>
          obtain ⟨y, hyq, hy_suf⟩ := ih1.2 (by simp)
          exact ih y (hd1 :: tl1) r hy_suf hyq hres

private lemma checkAll_sound {stop : List (ℕ × ℕ) → Bool} {step : ℕ → ℕ → List (ℕ × ℕ) → Bool}
    {qt d x : ℕ} {ps : List (ℕ × ℕ)} (hqt : qt.Prime)
    (hsuf : PrimeSuffix x ps) (hxq : x ≤ qt) (hall : checkAll stop step d ps = true)
    (hstop : ∀ y qs, PrimeSuffix y qs → stop qs = true → y ≤ qt → False)
    (hstep : ∀ p em qs, PrimeSuffix (p + 1) qs → EmValid p em → step p em qs = true → qt = p → False) :
    False := by
  unfold checkAll at hall
  cases h : checkTree stop step d ps with
  | mk b r =>
    rw [h] at hall
    cases b with
    | false => simp at hall
    | true =>
      cases r with
      | nil => exact (checkTree_sound hqt hstop hstep d x ps [] hsuf hxq h).1 rfl
      | cons _ _ => simp at hall

private def checkP6 (p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 U5 N5 : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  checkAll (stopAt2 U5) (fun p6 e6 _ => checkOneP6 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 U5 N5 p6 e6) 9 ps

private def checkP5 (p1 e1 p2 e2 p3 e3 p4 e4 U4 N4 : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  checkAll (stopAt 3 U4) (fun p5 e5 rest =>
    let N5 := lbStepFast N4 p5 e5
    Nat.ble T1 (Nat.mul 26 N5) || checkP6 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 (ubStepInf U4 p5) N5 rest) 7 ps

private def checkP4 (p1 e1 p2 e2 p3 e3 U3 N3 : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (p4, e4) :: ps =>
    if stopAt 4 U3 ((p4, e4) :: ps) then true
    else
      let N4 := lbStepFast N3 p4 e4
      (Nat.ble T1 (Nat.mul 26 N4) || checkP5 p1 e1 p2 e2 p3 e3 p4 e4 (ubStepInf U3 p4) N4 ps) &&
      checkP4 p1 e1 p2 e2 p3 e3 U3 N3 ps

private def checkP3 (p1 e1 p2 e2 U2 N2 : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (p3, e3) :: ps =>
    if stopAt 5 U2 ((p3, e3) :: ps) then true
    else
      let N3 := lbStepFast N2 p3 e3
      (Nat.ble T1 (Nat.mul 26 N3) || checkP4 p1 e1 p2 e2 p3 e3 (ubStepInf U2 p3) N3 ps) &&
      checkP3 p1 e1 p2 e2 U2 N2 ps

private def checkP2 (p1 e1 U1 N1 : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (p2, e2) :: ps =>
    if stopAt 6 U1 ((p2, e2) :: ps) then true
    else
      let N2 := lbStepFast N1 p2 e2
      (Nat.ble T1 (Nat.mul 26 N2) || checkP3 p1 e1 p2 e2 (ubStepInf U1 p2) N2 ps) &&
      checkP2 p1 e1 U1 N1 ps

private lemma checkP4_step {p1 e1 p2 e2 p3 e3 U3 N3 p4 e4 : ℕ} {ps qs : List (ℕ × ℕ)}
    (hcons : ps = (p4, e4) :: qs)
    (h1 : checkP5 p1 e1 p2 e2 p3 e3 p4 e4 (ubStepInf U3 p4) (lbStepFast N3 p4 e4) qs = true)
    (h2 : checkP4 p1 e1 p2 e2 p3 e3 U3 N3 qs = true) :
    checkP4 p1 e1 p2 e2 p3 e3 U3 N3 ps = true := by
  rw [hcons]; unfold checkP4; dsimp only; split_ifs; rfl; simp only [h1, h2, Bool.or_true, Bool.true_and]

private lemma checkP4_step_lb {p1 e1 p2 e2 p3 e3 U3 N3 p4 e4 : ℕ} {ps qs : List (ℕ × ℕ)}
    (hcons : ps = (p4, e4) :: qs)
    (h1 : Nat.ble T1 (Nat.mul 26 (lbStepFast N3 p4 e4)) = true)
    (h2 : checkP4 p1 e1 p2 e2 p3 e3 U3 N3 qs = true) :
    checkP4 p1 e1 p2 e2 p3 e3 U3 N3 ps = true := by
  rw [hcons]; unfold checkP4; dsimp only; split_ifs; rfl; simp only [h1, h2, Bool.true_or, Bool.true_and]

private lemma checkP3_step {p1 e1 p2 e2 U2 N2 p3 e3 : ℕ} {ps qs : List (ℕ × ℕ)}
    (hcons : ps = (p3, e3) :: qs)
    (h1 : checkP4 p1 e1 p2 e2 p3 e3 (ubStepInf U2 p3) (lbStepFast N2 p3 e3) qs = true)
    (h2 : checkP3 p1 e1 p2 e2 U2 N2 qs = true) :
    checkP3 p1 e1 p2 e2 U2 N2 ps = true := by
  rw [hcons]; unfold checkP3; dsimp only; split_ifs; rfl; simp only [h1, h2, Bool.or_true, Bool.true_and]

private lemma checkP3_step_lb {p1 e1 p2 e2 U2 N2 p3 e3 : ℕ} {ps qs : List (ℕ × ℕ)}
    (hcons : ps = (p3, e3) :: qs)
    (h1 : Nat.ble T1 (Nat.mul 26 (lbStepFast N2 p3 e3)) = true)
    (h2 : checkP3 p1 e1 p2 e2 U2 N2 qs = true) :
    checkP3 p1 e1 p2 e2 U2 N2 ps = true := by
  rw [hcons]; unfold checkP3; dsimp only; split_ifs; rfl; simp only [h1, h2, Bool.true_or, Bool.true_and]

private lemma checkP2_step {p1 e1 U1 N1 p2 e2 : ℕ} {ps qs : List (ℕ × ℕ)}
    (hcons : ps = (p2, e2) :: qs)
    (h1 : checkP3 p1 e1 p2 e2 (ubStepInf U1 p2) (lbStepFast N1 p2 e2) qs = true)
    (h2 : checkP2 p1 e1 U1 N1 qs = true) :
    checkP2 p1 e1 U1 N1 ps = true := by
  rw [hcons]; unfold checkP2; dsimp only; split_ifs; rfl; simp only [h1, h2, Bool.or_true, Bool.true_and]

private lemma checkP2_step_lb {p1 e1 U1 N1 p2 e2 : ℕ} {ps qs : List (ℕ × ℕ)}
    (hcons : ps = (p2, e2) :: qs)
    (h1 : Nat.ble T1 (Nat.mul 26 (lbStepFast N1 p2 e2)) = true)
    (h2 : checkP2 p1 e1 U1 N1 qs = true) :
    checkP2 p1 e1 U1 N1 ps = true := by
  rw [hcons]; unfold checkP2; dsimp only; split_ifs; rfl; simp only [h1, h2, Bool.true_or, Bool.true_and]

private lemma elim_prefix_lb {m N B S R_B R_S : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm2 : m ^ 2 = B * R_B) (hsig : sigma 1 (m ^ 2) = S * R_S)
    (hR : R_B ≤ R_S) (hN : N * B ≤ D1 * S) (hlo : Nat.ble T1 (Nat.mul 26 N) = true) : False := by
  have hL := lo_step hN (show 1 * R_B ≤ 1 * R_S by simpa using hR)
  rw [← hm2, ← hsig, mul_one, mul_one] at hL
  exact elim_lower27 (by norm_num) heq hm0 hL (Nat.le_of_ble_eq_true hlo)

private lemma checkP6_sound {m p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 p6 p7 U5 N5 B5 S5 x : ℕ}
    {ps : List (ℕ × ℕ)}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m)
    (hD1p67 : D1 * (p6 - 1) * (p7 - 1) < m ^ 2)
    (hD1p7 : D1 * (p7 - 1) < m ^ 2) (hD2m : D2 < m ^ 2) (hD2p7 : D2 * (p7 - 1) < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h1d : p1 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hem1 : EmValid p1 e1) (hem2 : EmValid p2 e2) (hem3 : EmValid p3 e3)
    (hem4 : EmValid p4 e4) (hem5 : EmValid p5 e5)
    (hp7o : p7 % 2 = 1) (h67 : p6 < p7) (he6 : 1 ≤ m.factorization p6) (he7 : 1 ≤ m.factorization p7)
    (hx6 : x ≤ p6) (hsuf : PrimeSuffix x ps)
    (hB5 : B5 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5))
    (hS5 : S5 = sigma 1 (p1 ^ (2 * m.factorization p1)) * sigma 1 (p2 ^ (2 * m.factorization p2)) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)))
    (hm2 : m ^ 2 = B5 * p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7))
    (hsig : sigma 1 (m ^ 2) = S5 * sigma 1 (p6 ^ (2 * m.factorization p6)) * sigma 1 (p7 ^ (2 * m.factorization p7)))
    (hU5 : S5 * D1 ≤ U5 * B5) (hN5 : N5 * B5 ≤ D1 * S5)
    (hchk : checkP6 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 U5 N5 ps = true) : False := by
  exact checkAll_sound hp6 hsuf hx6 hchk
    (fun y qs hqs hst hy6 => stopAt2_sound hm0 heq hD1p67 hp6 hp7 h67 hy6 hqs hst hm2 hsig hU5)
    (fun q em _ _ hem hstep hqp => by
      subst hqp
      exact checkOneP6_sound hm0 heq hm3 hm7 hD1p67 hD1p7 hD2m hD2p7
        hp1 hp2 hp3 hp4 hp5 hp6 hp7 h1d h2d h3d h4d h5d h6d
        hem1 hem2 hem3 hem4 hem5 hem hp7o h67 he6 he7 hB5 hS5 hm2 hsig hU5 hN5 hstep)

private lemma checkP5_sound {m p1 e1 p2 e2 p3 e3 p4 e4 p5 p6 p7 U4 N4 B4 S4 x : ℕ}
    {ps : List (ℕ × ℕ)}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m)
    (hD1m : D1 < m ^ 2) (hD1p67 : D1 * (p6 - 1) * (p7 - 1) < m ^ 2)
    (hD1p7 : D1 * (p7 - 1) < m ^ 2) (hD2m : D2 < m ^ 2) (hD2p7 : D2 * (p7 - 1) < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h1d : p1 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hem1 : EmValid p1 e1) (hem2 : EmValid p2 e2) (hem3 : EmValid p3 e3) (hem4 : EmValid p4 e4)
    (hp7o : p7 % 2 = 1) (h56 : p5 < p6) (h67 : p6 < p7)
    (he6 : 1 ≤ m.factorization p6) (he7 : 1 ≤ m.factorization p7)
    (hx5 : x ≤ p5) (hsuf : PrimeSuffix x ps)
    (hB4 : B4 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4))
    (hS4 : S4 = sigma 1 (p1 ^ (2 * m.factorization p1)) * sigma 1 (p2 ^ (2 * m.factorization p2)) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hm2 : m ^ 2 = B4 * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7))
    (hsig : sigma 1 (m ^ 2) = S4 * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) * sigma 1 (p7 ^ (2 * m.factorization p7)))
    (hU4 : S4 * D1 ≤ U4 * B4) (hN4 : N4 * B4 ≤ D1 * S4)
    (hchk : checkP5 p1 e1 p2 e2 p3 e3 p4 e4 U4 N4 ps = true) : False := by
  exact checkAll_sound hp5 hsuf hx5 hchk
    (fun y qs hqs hst hy5 =>
      stopAt_sound hm0 heq hD1m (qs := [p5, p6, p7])
        (by simp [h56, h67, h56.trans h67])
        (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> assumption)
        (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> omega)
        hqs hst
        (by simp [prodBList, hm2]; ring)
        (by simp [prodSList, hsig]; ring) hU4)
    (fun q em rest hrest hem hstep hqp => by
      subst hqp
      simp only [Bool.or_eq_true] at hstep
      have hN5 := lbStepFast_sound hm0 hm3 hm7 hp5 h5d hem hN4
      rcases hstep with hlo | hnext
      · exact elim_prefix_lb hm0 heq
          (by rw [hm2]; ring) (by rw [hsig]; ring)
          (Nat.mul_le_mul (self_le_sigma_one (pow_ne_zero (2 * m.factorization p6) hp6.ne_zero))
            (self_le_sigma_one (pow_ne_zero (2 * m.factorization p7) hp7.ne_zero)))
          hN5 hlo
      · have hU5 := ubStepInf_sound (eq := m.factorization p5) hp5 hp5.one_lt le_rfl hU4
        exact checkP6_sound hm0 heq hm3 hm7 hD1p67 hD1p7 hD2m hD2p7
          hp1 hp2 hp3 hp4 hp5 hp6 hp7 h1d h2d h3d h4d h5d h6d
          hem1 hem2 hem3 hem4 hem hp7o h67 he6 he7 (by omega) hrest
          (by rw [hB4]) (by rw [hS4]) hm2 hsig hU5 hN5 hnext)

private lemma checkP4_sound {m p1 e1 p2 e2 p3 e3 p4 p5 p6 p7 U3 N3 B3 S3 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m)
    (hD1m : D1 < m ^ 2) (hD1p67 : D1 * (p6 - 1) * (p7 - 1) < m ^ 2)
    (hD1p7 : D1 * (p7 - 1) < m ^ 2) (hD2m : D2 < m ^ 2) (hD2p7 : D2 * (p7 - 1) < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h1d : p1 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hem1 : EmValid p1 e1) (hem2 : EmValid p2 e2) (hem3 : EmValid p3 e3)
    (hp7o : p7 % 2 = 1) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (he6 : 1 ≤ m.factorization p6) (he7 : 1 ≤ m.factorization p7)
    (hB3 : B3 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3))
    (hS3 : S3 = sigma 1 (p1 ^ (2 * m.factorization p1)) * sigma 1 (p2 ^ (2 * m.factorization p2)) *
      sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hm2 : m ^ 2 = B3 * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7))
    (hsig : sigma 1 (m ^ 2) = S3 * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)) *
      sigma 1 (p7 ^ (2 * m.factorization p7)))
    (hU3 : S3 * D1 ≤ U3 * B3) (hN3 : N3 * B3 ≤ D1 * S3) :
    ∀ (ps : List (ℕ × ℕ)) (x : ℕ),
      PrimeSuffix x ps → x ≤ p4 → checkP4 p1 e1 p2 e2 p3 e3 U3 N3 ps = true → False := by
  intro ps
  induction ps with
  | nil => intro x _ _ h; simp [checkP4] at h
  | cons hd tl ih =>
    intro x hsuf hx4 hchk
    rcases hd with ⟨q, em⟩
    unfold checkP4 at hchk
    by_cases hst : stopAt 4 U3 ((q, em) :: tl) = true
    · exact stopAt_sound hm0 heq hD1m (qs := [p4, p5, p6, p7])
        (by simp [h45, h56, h67, h45.trans h56, h56.trans h67, (h45.trans h56).trans h67])
        (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> assumption)
        (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega)
        hsuf hst
        (by simp [prodBList, hm2]; ring)
        (by simp [prodSList, hsig]; ring) hU3
    · have hst' : stopAt 4 U3 ((q, em) :: tl) = false := Bool.eq_false_iff.mpr hst
      rw [hst'] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hchk
      have hq4 : q ≤ p4 := hsuf.1 p4 hp4 hx4
      rcases Nat.eq_or_lt_of_le hq4 with rfl | hlt
      · have hN4 := lbStepFast_sound hm0 hm3 hm7 hp4 h4d hsuf.2.2.2.1 hN3
        rcases hchk.1 with hlo | hnext
        · exact elim_prefix_lb hm0 heq
            (by rw [hm2]; ring) (by rw [hsig]; ring)
            (Nat.mul_le_mul (Nat.mul_le_mul (self_le_sigma_one (pow_ne_zero (2 * m.factorization p5) hp5.ne_zero))
              (self_le_sigma_one (pow_ne_zero (2 * m.factorization p6) hp6.ne_zero)))
              (self_le_sigma_one (pow_ne_zero (2 * m.factorization p7) hp7.ne_zero)))
            hN4 hlo
        · have hU4 := ubStepInf_sound (eq := m.factorization q) hp4 hp4.one_lt le_rfl hU3
          exact checkP5_sound hm0 heq hm3 hm7 hD1m hD1p67 hD1p7 hD2m hD2p7
            hp1 hp2 hp3 hp4 hp5 hp6 hp7 h1d h2d h3d h4d h5d h6d
            hem1 hem2 hem3 hsuf.2.2.2.1 hp7o h56 h67 he6 he7 (by omega) hsuf.2.2.2.2
            (by rw [hB3]) (by rw [hS3]) hm2 hsig hU4 hN4 hnext
      · exact ih (q + 1) hsuf.2.2.2.2 (by omega) hchk.2

private lemma checkP3_sound {m p1 e1 p2 e2 p3 p4 p5 p6 p7 U2 N2 B2 S2 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m)
    (hD1m : D1 < m ^ 2) (hD1p67 : D1 * (p6 - 1) * (p7 - 1) < m ^ 2)
    (hD1p7 : D1 * (p7 - 1) < m ^ 2) (hD2m : D2 < m ^ 2) (hD2p7 : D2 * (p7 - 1) < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h1d : p1 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hem1 : EmValid p1 e1) (hem2 : EmValid p2 e2)
    (hp7o : p7 % 2 = 1) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (he6 : 1 ≤ m.factorization p6) (he7 : 1 ≤ m.factorization p7)
    (hB2 : B2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2))
    (hS2 : S2 = sigma 1 (p1 ^ (2 * m.factorization p1)) * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hm2 : m ^ 2 = B2 * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7))
    (hsig : sigma 1 (m ^ 2) = S2 * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) * sigma 1 (p7 ^ (2 * m.factorization p7)))
    (hU2 : S2 * D1 ≤ U2 * B2) (hN2 : N2 * B2 ≤ D1 * S2) :
    ∀ (ps : List (ℕ × ℕ)) (x : ℕ),
      PrimeSuffix x ps → x ≤ p3 → checkP3 p1 e1 p2 e2 U2 N2 ps = true → False := by
  intro ps
  induction ps with
  | nil => intro x _ _ h; simp [checkP3] at h
  | cons hd tl ih =>
    intro x hsuf hx3 hchk
    rcases hd with ⟨q, em⟩
    unfold checkP3 at hchk
    by_cases hst : stopAt 5 U2 ((q, em) :: tl) = true
    · exact stopAt_sound hm0 heq hD1m (qs := [p3, p4, p5, p6, p7])
        (by simp [h34, h45, h56, h67, h34.trans h45, h45.trans h56, h56.trans h67,
            (h34.trans h45).trans h56, (h45.trans h56).trans h67, ((h34.trans h45).trans h56).trans h67])
        (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
        hsuf hst
        (by simp [prodBList, hm2]; ring)
        (by simp [prodSList, hsig]; ring) hU2
    · have hst' : stopAt 5 U2 ((q, em) :: tl) = false := Bool.eq_false_iff.mpr hst
      rw [hst'] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hchk
      have hq3 : q ≤ p3 := hsuf.1 p3 hp3 hx3
      rcases Nat.eq_or_lt_of_le hq3 with rfl | hlt
      · have hN3 := lbStepFast_sound hm0 hm3 hm7 hp3 h3d hsuf.2.2.2.1 hN2
        rcases hchk.1 with hlo | hnext
        · exact elim_prefix_lb hm0 heq
            (by rw [hm2]; ring) (by rw [hsig]; ring)
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (self_le_sigma_one (pow_ne_zero (2 * m.factorization p4) hp4.ne_zero))
              (self_le_sigma_one (pow_ne_zero (2 * m.factorization p5) hp5.ne_zero)))
              (self_le_sigma_one (pow_ne_zero (2 * m.factorization p6) hp6.ne_zero)))
              (self_le_sigma_one (pow_ne_zero (2 * m.factorization p7) hp7.ne_zero)))
            hN3 hlo
        · have hU3 := ubStepInf_sound (eq := m.factorization q) hp3 hp3.one_lt le_rfl hU2
          exact checkP4_sound hm0 heq hm3 hm7 hD1m hD1p67 hD1p7 hD2m hD2p7
            hp1 hp2 hp3 hp4 hp5 hp6 hp7 h1d h2d h3d h4d h5d h6d
            hem1 hem2 hsuf.2.2.2.1 hp7o h45 h56 h67 he6 he7
            (by rw [hB2]) (by rw [hS2]) hm2 hsig hU3 hN3 tl (q + 1) hsuf.2.2.2.2 (by omega) hnext
      · exact ih (q + 1) hsuf.2.2.2.2 (by omega) hchk.2

private lemma checkP2_sound {m p1 e1 p2 p3 p4 p5 p6 p7 U1 N1 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m)
    (hD1m : D1 < m ^ 2) (hD1p67 : D1 * (p6 - 1) * (p7 - 1) < m ^ 2)
    (hD1p7 : D1 * (p7 - 1) < m ^ 2) (hD2m : D2 < m ^ 2) (hD2p7 : D2 * (p7 - 1) < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h1d : p1 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hem1 : EmValid p1 e1)
    (hp7o : p7 % 2 = 1) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (he6 : 1 ≤ m.factorization p6) (he7 : 1 ≤ m.factorization p7)
    (hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) * sigma 1 (p7 ^ (2 * m.factorization p7)))
    (hU1 : sigma 1 (p1 ^ (2 * m.factorization p1)) * D1 ≤ U1 * p1 ^ (2 * m.factorization p1))
    (hN1 : N1 * p1 ^ (2 * m.factorization p1) ≤ D1 * sigma 1 (p1 ^ (2 * m.factorization p1))) :
    ∀ (ps : List (ℕ × ℕ)) (x : ℕ),
      PrimeSuffix x ps → x ≤ p2 → checkP2 p1 e1 U1 N1 ps = true → False := by
  intro ps
  induction ps with
  | nil => intro x _ _ h; simp [checkP2] at h
  | cons hd tl ih =>
    intro x hsuf hx2 hchk
    rcases hd with ⟨q, em⟩
    unfold checkP2 at hchk
    by_cases hst : stopAt 6 U1 ((q, em) :: tl) = true
    · exact stopAt_sound hm0 heq hD1m (qs := [p2, p3, p4, p5, p6, p7])
        (by simp [h23, h34, h45, h56, h67,
            h23.trans h34, h34.trans h45, h45.trans h56, h56.trans h67,
            (h23.trans h34).trans h45, (h34.trans h45).trans h56, (h45.trans h56).trans h67,
            ((h23.trans h34).trans h45).trans h56, ((h34.trans h45).trans h56).trans h67,
            (((h23.trans h34).trans h45).trans h56).trans h67])
        (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        hsuf hst
        (by simp [prodBList, hm2]; ring)
        (by simp [prodSList, hsig]; ring) hU1
    · have hst' : stopAt 6 U1 ((q, em) :: tl) = false := Bool.eq_false_iff.mpr hst
      rw [hst'] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hchk
      have hq2 : q ≤ p2 := hsuf.1 p2 hp2 hx2
      rcases Nat.eq_or_lt_of_le hq2 with rfl | hlt
      · have hN2 := lbStepFast_sound hm0 hm3 hm7 hp2 h2d hsuf.2.2.2.1 hN1
        rcases hchk.1 with hlo | hnext
        · exact elim_prefix_lb hm0 heq
            (by rw [hm2]; ring) (by rw [hsig]; ring)
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (self_le_sigma_one (pow_ne_zero (2 * m.factorization p3) hp3.ne_zero))
              (self_le_sigma_one (pow_ne_zero (2 * m.factorization p4) hp4.ne_zero)))
              (self_le_sigma_one (pow_ne_zero (2 * m.factorization p5) hp5.ne_zero)))
              (self_le_sigma_one (pow_ne_zero (2 * m.factorization p6) hp6.ne_zero)))
              (self_le_sigma_one (pow_ne_zero (2 * m.factorization p7) hp7.ne_zero)))
            hN2 hlo
        · have hU2 := ubStepInf_sound (eq := m.factorization q) hp2 hp2.one_lt le_rfl hU1
          exact checkP3_sound hm0 heq hm3 hm7 hD1m hD1p67 hD1p7 hD2m hD2p7
            hp1 hp2 hp3 hp4 hp5 hp6 hp7 h1d h2d h3d h4d h5d h6d
            hem1 hsuf.2.2.2.1 hp7o h34 h45 h56 h67 he6 he7
            rfl rfl hm2 hsig hU2 hN2 tl (q + 1) hsuf.2.2.2.2 (by omega) hnext
      · exact ih (q + 1) hsuf.2.2.2.2 (by omega) hchk.2

private lemma close_p1 {m p1 e1 p2 p3 p4 p5 p6 p7 : ℕ} {ps : List (ℕ × ℕ)}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m)
    (hD1m : D1 < m ^ 2) (hD1p67 : D1 * (p6 - 1) * (p7 - 1) < m ^ 2)
    (hD1p7 : D1 * (p7 - 1) < m ^ 2) (hD2m : D2 < m ^ 2) (hD2p7 : D2 * (p7 - 1) < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h1d : p1 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hem1 : EmValid p1 e1)
    (hp7o : p7 % 2 = 1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (he6 : 1 ≤ m.factorization p6) (he7 : 1 ≤ m.factorization p7)
    (hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) * sigma 1 (p7 ^ (2 * m.factorization p7)))
    (hsuf : PrimeSuffix (p1 + 1) ps)
    (hchk : checkP2 p1 e1 (ubStepInf D1 p1) (lbStepFast D1 p1 e1) ps = true) : False := by
  have hU1 : sigma 1 (p1 ^ (2 * m.factorization p1)) * D1 ≤ ubStepInf D1 p1 * p1 ^ (2 * m.factorization p1) := by
    simpa [one_mul] using ubStepInf_sound (D := D1) (U := D1) (B := 1) (S := 1)
      (eq := m.factorization p1) hp1 hp1.one_lt le_rfl (by simp)
  have hN1 : lbStepFast D1 p1 e1 * p1 ^ (2 * m.factorization p1) ≤ D1 * sigma 1 (p1 ^ (2 * m.factorization p1)) := by
    simpa [one_mul] using lbStepFast_sound (D := D1) (N := D1) (B := 1) (S := 1)
      hm0 hm3 hm7 hp1 h1d hem1 (by simp)
  exact checkP2_sound hm0 heq hm3 hm7 hD1m hD1p67 hD1p7 hD2m hD2p7
    hp1 hp2 hp3 hp4 hp5 hp6 hp7 h1d h2d h3d h4d h5d h6d
    hem1 hp7o h23 h34 h45 h56 h67 he6 he7 hm2 hsig hU1 hN1 ps (p1 + 1) hsuf (by omega) hchk

private lemma primes_127_157 {q : ℕ} (h1 : 127 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q = 127 ∨ q = 131 ∨ q = 137 ∨ q = 139 ∨ q = 149 ∨ q = 151 ∨ q = 157 := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma dec_p5_1 : checkP5 127 2 131 1 137 2 139 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 137) 139) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 137 2) 139 2) (primesList.drop 4) = true := by decide
private lemma dec_p5_2 : checkP5 127 2 131 1 137 2 149 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 137) 149) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 137 2) 149 2) (primesList.drop 5) = true := by decide
private lemma dec_p5_3 : checkP5 127 2 131 1 137 2 151 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 137) 151) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 137 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_p5_4 : checkP5 127 2 131 1 137 2 157 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 137) 157) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 137 2) 157 2) (primesList.drop 7) = true := by decide
private lemma dec_p5_5 : checkP5 127 2 131 1 137 2 163 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 137) 163) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 137 2) 163 2) (primesList.drop 8) = true := by decide
private lemma dec_p5_6 : checkP5 127 2 131 1 137 2 167 1 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 137) 167) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 137 2) 167 1) (primesList.drop 9) = true := by decide
private lemma dec_tail_p4_7 : checkP4 127 2 131 1 137 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 137) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 137 2) (primesList.drop 9) = true := by decide
private lemma dec_p5_9 : checkP5 127 2 131 1 139 2 149 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 139) 149) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 139 2) 149 2) (primesList.drop 5) = true := by decide
private lemma dec_p5_10 : checkP5 127 2 131 1 139 2 151 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 139) 151) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 139 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_p5_11 : checkP5 127 2 131 1 139 2 157 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 139) 157) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 139 2) 157 2) (primesList.drop 7) = true := by decide
private lemma dec_p5_12 : checkP5 127 2 131 1 139 2 163 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 139) 163) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 139 2) 163 2) (primesList.drop 8) = true := by decide
private lemma dec_p5_13 : checkP5 127 2 131 1 139 2 167 1 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 139) 167) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 139 2) 167 1) (primesList.drop 9) = true := by decide
private lemma dec_tail_p4_14 : checkP4 127 2 131 1 139 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 139) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 139 2) (primesList.drop 9) = true := by decide
private lemma dec_p5_16 : checkP5 127 2 131 1 149 2 151 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 149) 151) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 149 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_p5_17 : checkP5 127 2 131 1 149 2 157 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 149) 157) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 149 2) 157 2) (primesList.drop 7) = true := by decide
private lemma dec_p5_18 : checkP5 127 2 131 1 149 2 163 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 149) 163) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 149 2) 163 2) (primesList.drop 8) = true := by decide
private lemma dec_tail_p4_19 : checkP4 127 2 131 1 149 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 149) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 149 2) (primesList.drop 8) = true := by decide
private lemma dec_p5_21 : checkP5 127 2 131 1 151 2 157 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 151) 157) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 151 2) 157 2) (primesList.drop 7) = true := by decide
private lemma dec_p5_22 : checkP5 127 2 131 1 151 2 163 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 151) 163) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 151 2) 163 2) (primesList.drop 8) = true := by decide
private lemma dec_tail_p4_23 : checkP4 127 2 131 1 151 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 151) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 151 2) (primesList.drop 8) = true := by decide
private lemma dec_p4_25 : checkP4 127 2 131 1 157 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 157) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 157 2) (primesList.drop 7) = true := by decide
private lemma dec_p4_26 : checkP4 127 2 131 1 163 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 163) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 163 2) (primesList.drop 8) = true := by decide
private lemma dec_tail_p3_27 : checkP3 127 2 131 1 (ubStepInf (ubStepInf D1 127) 131) (lbStepFast (lbStepFast D1 127 2) 131 1) (primesList.drop 8) = true := by decide
private lemma dec_p5_29 : checkP5 127 2 137 2 139 2 149 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 137) 139) 149) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 137 2) 139 2) 149 2) (primesList.drop 5) = true := by decide
private lemma dec_p5_30 : checkP5 127 2 137 2 139 2 151 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 137) 139) 151) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 137 2) 139 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_p5_31 : checkP5 127 2 137 2 139 2 157 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 137) 139) 157) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 137 2) 139 2) 157 2) (primesList.drop 7) = true := by decide
private lemma dec_tail_p4_32 : checkP4 127 2 137 2 139 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 137) 139) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 137 2) 139 2) (primesList.drop 7) = true := by decide
private lemma dec_p5_34 : checkP5 127 2 137 2 149 2 151 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 127) 137) 149) 151) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 127 2) 137 2) 149 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_tail_p4_35 : checkP4 127 2 137 2 149 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 137) 149) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 137 2) 149 2) (primesList.drop 6) = true := by decide
private lemma dec_p4_37 : checkP4 127 2 137 2 151 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 137) 151) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 137 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_p4_38 : checkP4 127 2 137 2 157 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 137) 157) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 137 2) 157 2) (primesList.drop 7) = true := by decide
private lemma dec_tail_p3_39 : checkP3 127 2 137 2 (ubStepInf (ubStepInf D1 127) 137) (lbStepFast (lbStepFast D1 127 2) 137 2) (primesList.drop 7) = true := by decide
private lemma dec_p4_41 : checkP4 127 2 139 2 149 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 139) 149) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 139 2) 149 2) (primesList.drop 5) = true := by decide
private lemma dec_p4_42 : checkP4 127 2 139 2 151 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 139) 151) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 139 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_p4_43 : checkP4 127 2 139 2 157 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 139) 157) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 139 2) 157 2) (primesList.drop 7) = true := by decide
private lemma dec_tail_p3_44 : checkP3 127 2 139 2 (ubStepInf (ubStepInf D1 127) 139) (lbStepFast (lbStepFast D1 127 2) 139 2) (primesList.drop 7) = true := by decide
private lemma dec_p4_46 : checkP4 127 2 149 2 151 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 149) 151) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 149 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_tail_p3_47 : checkP3 127 2 149 2 (ubStepInf (ubStepInf D1 127) 149) (lbStepFast (lbStepFast D1 127 2) 149 2) (primesList.drop 6) = true := by decide
private lemma dec_p3_49 : checkP3 127 2 151 2 (ubStepInf (ubStepInf D1 127) 151) (lbStepFast (lbStepFast D1 127 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_tail_p2_50 : checkP2 127 2 (ubStepInf D1 127) (lbStepFast D1 127 2) (primesList.drop 6) = true := by decide
private lemma dec_p5_52 : checkP5 131 1 137 2 139 2 149 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 131) 137) 139) 149) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 131 1) 137 2) 139 2) 149 2) (primesList.drop 5) = true := by decide
private lemma dec_p5_53 : checkP5 131 1 137 2 139 2 151 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 131) 137) 139) 151) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 131 1) 137 2) 139 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_p5_54 : checkP5 131 1 137 2 139 2 157 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 131) 137) 139) 157) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 131 1) 137 2) 139 2) 157 2) (primesList.drop 7) = true := by decide
private lemma dec_p5_55 : checkP5 131 1 137 2 139 2 163 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 131) 137) 139) 163) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 131 1) 137 2) 139 2) 163 2) (primesList.drop 8) = true := by decide
private lemma dec_tail_p4_56 : checkP4 131 1 137 2 139 2 (ubStepInf (ubStepInf (ubStepInf D1 131) 137) 139) (lbStepFast (lbStepFast (lbStepFast D1 131 1) 137 2) 139 2) (primesList.drop 8) = true := by decide
private lemma dec_p5_58 : checkP5 131 1 137 2 149 2 151 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 131) 137) 149) 151) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 131 1) 137 2) 149 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_tail_p4_59 : checkP4 131 1 137 2 149 2 (ubStepInf (ubStepInf (ubStepInf D1 131) 137) 149) (lbStepFast (lbStepFast (lbStepFast D1 131 1) 137 2) 149 2) (primesList.drop 6) = true := by decide
private lemma dec_p4_61 : checkP4 131 1 137 2 151 2 (ubStepInf (ubStepInf (ubStepInf D1 131) 137) 151) (lbStepFast (lbStepFast (lbStepFast D1 131 1) 137 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_p4_62 : checkP4 131 1 137 2 157 2 (ubStepInf (ubStepInf (ubStepInf D1 131) 137) 157) (lbStepFast (lbStepFast (lbStepFast D1 131 1) 137 2) 157 2) (primesList.drop 7) = true := by decide
private lemma dec_tail_p3_63 : checkP3 131 1 137 2 (ubStepInf (ubStepInf D1 131) 137) (lbStepFast (lbStepFast D1 131 1) 137 2) (primesList.drop 7) = true := by decide
private lemma dec_p5_65 : checkP5 131 1 139 2 149 2 151 2 (ubStepInf (ubStepInf (ubStepInf (ubStepInf D1 131) 139) 149) 151) (lbStepFast (lbStepFast (lbStepFast (lbStepFast D1 131 1) 139 2) 149 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_tail_p4_66 : checkP4 131 1 139 2 149 2 (ubStepInf (ubStepInf (ubStepInf D1 131) 139) 149) (lbStepFast (lbStepFast (lbStepFast D1 131 1) 139 2) 149 2) (primesList.drop 6) = true := by decide
private lemma dec_p4_68 : checkP4 131 1 139 2 151 2 (ubStepInf (ubStepInf (ubStepInf D1 131) 139) 151) (lbStepFast (lbStepFast (lbStepFast D1 131 1) 139 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_p4_69 : checkP4 131 1 139 2 157 2 (ubStepInf (ubStepInf (ubStepInf D1 131) 139) 157) (lbStepFast (lbStepFast (lbStepFast D1 131 1) 139 2) 157 2) (primesList.drop 7) = true := by decide
private lemma dec_tail_p3_70 : checkP3 131 1 139 2 (ubStepInf (ubStepInf D1 131) 139) (lbStepFast (lbStepFast D1 131 1) 139 2) (primesList.drop 7) = true := by decide
private lemma dec_p4_72 : checkP4 131 1 149 2 151 2 (ubStepInf (ubStepInf (ubStepInf D1 131) 149) 151) (lbStepFast (lbStepFast (lbStepFast D1 131 1) 149 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_tail_p3_73 : checkP3 131 1 149 2 (ubStepInf (ubStepInf D1 131) 149) (lbStepFast (lbStepFast D1 131 1) 149 2) (primesList.drop 6) = true := by decide
private lemma dec_p3_75 : checkP3 131 1 151 2 (ubStepInf (ubStepInf D1 131) 151) (lbStepFast (lbStepFast D1 131 1) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_tail_p2_76 : checkP2 131 1 (ubStepInf D1 131) (lbStepFast D1 131 1) (primesList.drop 6) = true := by decide
private lemma dec_p4_78 : checkP4 137 2 139 2 149 2 (ubStepInf (ubStepInf (ubStepInf D1 137) 139) 149) (lbStepFast (lbStepFast (lbStepFast D1 137 2) 139 2) 149 2) (primesList.drop 5) = true := by decide
private lemma dec_p4_79 : checkP4 137 2 139 2 151 2 (ubStepInf (ubStepInf (ubStepInf D1 137) 139) 151) (lbStepFast (lbStepFast (lbStepFast D1 137 2) 139 2) 151 2) (primesList.drop 6) = true := by decide
private lemma dec_tail_p3_80 : checkP3 137 2 139 2 (ubStepInf (ubStepInf D1 137) 139) (lbStepFast (lbStepFast D1 137 2) 139 2) (primesList.drop 6) = true := by decide
private lemma dec_p3_82 : checkP3 137 2 149 2 (ubStepInf (ubStepInf D1 137) 149) (lbStepFast (lbStepFast D1 137 2) 149 2) (primesList.drop 5) = true := by decide
private lemma dec_tail_p2_83 : checkP2 137 2 (ubStepInf D1 137) (lbStepFast D1 137 2) (primesList.drop 5) = true := by decide
private lemma dec_p3_85 : checkP3 139 2 149 2 (ubStepInf (ubStepInf D1 139) 149) (lbStepFast (lbStepFast D1 139 2) 149 2) (primesList.drop 5) = true := by decide
private lemma dec_tail_p2_86 : checkP2 139 2 (ubStepInf D1 139) (lbStepFast D1 139 2) (primesList.drop 5) = true := by decide
private lemma dec_p2_88 : checkP2 149 2 (ubStepInf D1 149) (lbStepFast D1 149 2) (primesList.drop 5) = true := by decide
private lemma dec_p2_89 : checkP2 151 2 (ubStepInf D1 151) (lbStepFast D1 151 2) (primesList.drop 6) = true := by decide
private lemma dec_p2_90 : checkP2 157 2 (ubStepInf D1 157) (lbStepFast D1 157 2) (primesList.drop 7) = true := by decide

private lemma glue_p4_8 : checkP4 127 2 131 1 137 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 137) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 137 2) (primesList.drop 3) = true :=
  (checkP4_step (by rfl) dec_p5_1 (checkP4_step (by rfl) dec_p5_2 (checkP4_step (by rfl) dec_p5_3 (checkP4_step (by rfl) dec_p5_4 (checkP4_step (by rfl) dec_p5_5 (checkP4_step (by rfl) dec_p5_6 dec_tail_p4_7))))))
private lemma glue_p4_15 : checkP4 127 2 131 1 139 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 139) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 139 2) (primesList.drop 4) = true :=
  (checkP4_step (by rfl) dec_p5_9 (checkP4_step (by rfl) dec_p5_10 (checkP4_step (by rfl) dec_p5_11 (checkP4_step (by rfl) dec_p5_12 (checkP4_step (by rfl) dec_p5_13 dec_tail_p4_14)))))
private lemma glue_p4_20 : checkP4 127 2 131 1 149 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 149) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 149 2) (primesList.drop 5) = true :=
  (checkP4_step (by rfl) dec_p5_16 (checkP4_step (by rfl) dec_p5_17 (checkP4_step (by rfl) dec_p5_18 dec_tail_p4_19)))
private lemma glue_p4_24 : checkP4 127 2 131 1 151 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 131) 151) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 131 1) 151 2) (primesList.drop 6) = true :=
  (checkP4_step (by rfl) dec_p5_21 (checkP4_step (by rfl) dec_p5_22 dec_tail_p4_23))
private lemma glue_p3_28 : checkP3 127 2 131 1 (ubStepInf (ubStepInf D1 127) 131) (lbStepFast (lbStepFast D1 127 2) 131 1) (primesList.drop 2) = true :=
  (checkP3_step (by rfl) glue_p4_8 (checkP3_step (by rfl) glue_p4_15 (checkP3_step (by rfl) glue_p4_20 (checkP3_step (by rfl) glue_p4_24 (checkP3_step (by rfl) dec_p4_25 (checkP3_step (by rfl) dec_p4_26 dec_tail_p3_27))))))
private lemma glue_p4_33 : checkP4 127 2 137 2 139 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 137) 139) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 137 2) 139 2) (primesList.drop 4) = true :=
  (checkP4_step (by rfl) dec_p5_29 (checkP4_step (by rfl) dec_p5_30 (checkP4_step (by rfl) dec_p5_31 dec_tail_p4_32)))
private lemma glue_p4_36 : checkP4 127 2 137 2 149 2 (ubStepInf (ubStepInf (ubStepInf D1 127) 137) 149) (lbStepFast (lbStepFast (lbStepFast D1 127 2) 137 2) 149 2) (primesList.drop 5) = true :=
  (checkP4_step (by rfl) dec_p5_34 dec_tail_p4_35)
private lemma glue_p3_40 : checkP3 127 2 137 2 (ubStepInf (ubStepInf D1 127) 137) (lbStepFast (lbStepFast D1 127 2) 137 2) (primesList.drop 3) = true :=
  (checkP3_step (by rfl) glue_p4_33 (checkP3_step (by rfl) glue_p4_36 (checkP3_step (by rfl) dec_p4_37 (checkP3_step (by rfl) dec_p4_38 dec_tail_p3_39))))
private lemma glue_p3_45 : checkP3 127 2 139 2 (ubStepInf (ubStepInf D1 127) 139) (lbStepFast (lbStepFast D1 127 2) 139 2) (primesList.drop 4) = true :=
  (checkP3_step (by rfl) dec_p4_41 (checkP3_step (by rfl) dec_p4_42 (checkP3_step (by rfl) dec_p4_43 dec_tail_p3_44)))
private lemma glue_p3_48 : checkP3 127 2 149 2 (ubStepInf (ubStepInf D1 127) 149) (lbStepFast (lbStepFast D1 127 2) 149 2) (primesList.drop 5) = true :=
  (checkP3_step (by rfl) dec_p4_46 dec_tail_p3_47)
private lemma glue_p2_51 : checkP2 127 2 (ubStepInf D1 127) (lbStepFast D1 127 2) (primesList.drop 1) = true :=
  (checkP2_step (by rfl) glue_p3_28 (checkP2_step (by rfl) glue_p3_40 (checkP2_step (by rfl) glue_p3_45 (checkP2_step (by rfl) glue_p3_48 (checkP2_step (by rfl) dec_p3_49 dec_tail_p2_50)))))
private lemma glue_p4_57 : checkP4 131 1 137 2 139 2 (ubStepInf (ubStepInf (ubStepInf D1 131) 137) 139) (lbStepFast (lbStepFast (lbStepFast D1 131 1) 137 2) 139 2) (primesList.drop 4) = true :=
  (checkP4_step (by rfl) dec_p5_52 (checkP4_step (by rfl) dec_p5_53 (checkP4_step (by rfl) dec_p5_54 (checkP4_step (by rfl) dec_p5_55 dec_tail_p4_56))))
private lemma glue_p4_60 : checkP4 131 1 137 2 149 2 (ubStepInf (ubStepInf (ubStepInf D1 131) 137) 149) (lbStepFast (lbStepFast (lbStepFast D1 131 1) 137 2) 149 2) (primesList.drop 5) = true :=
  (checkP4_step (by rfl) dec_p5_58 dec_tail_p4_59)
private lemma glue_p3_64 : checkP3 131 1 137 2 (ubStepInf (ubStepInf D1 131) 137) (lbStepFast (lbStepFast D1 131 1) 137 2) (primesList.drop 3) = true :=
  (checkP3_step (by rfl) glue_p4_57 (checkP3_step (by rfl) glue_p4_60 (checkP3_step (by rfl) dec_p4_61 (checkP3_step (by rfl) dec_p4_62 dec_tail_p3_63))))
private lemma glue_p4_67 : checkP4 131 1 139 2 149 2 (ubStepInf (ubStepInf (ubStepInf D1 131) 139) 149) (lbStepFast (lbStepFast (lbStepFast D1 131 1) 139 2) 149 2) (primesList.drop 5) = true :=
  (checkP4_step (by rfl) dec_p5_65 dec_tail_p4_66)
private lemma glue_p3_71 : checkP3 131 1 139 2 (ubStepInf (ubStepInf D1 131) 139) (lbStepFast (lbStepFast D1 131 1) 139 2) (primesList.drop 4) = true :=
  (checkP3_step (by rfl) glue_p4_67 (checkP3_step (by rfl) dec_p4_68 (checkP3_step (by rfl) dec_p4_69 dec_tail_p3_70)))
private lemma glue_p3_74 : checkP3 131 1 149 2 (ubStepInf (ubStepInf D1 131) 149) (lbStepFast (lbStepFast D1 131 1) 149 2) (primesList.drop 5) = true :=
  (checkP3_step (by rfl) dec_p4_72 dec_tail_p3_73)
private lemma glue_p2_77 : checkP2 131 1 (ubStepInf D1 131) (lbStepFast D1 131 1) (primesList.drop 2) = true :=
  (checkP2_step (by rfl) glue_p3_64 (checkP2_step (by rfl) glue_p3_71 (checkP2_step (by rfl) glue_p3_74 (checkP2_step (by rfl) dec_p3_75 dec_tail_p2_76))))
private lemma glue_p3_81 : checkP3 137 2 139 2 (ubStepInf (ubStepInf D1 137) 139) (lbStepFast (lbStepFast D1 137 2) 139 2) (primesList.drop 4) = true :=
  (checkP3_step (by rfl) dec_p4_78 (checkP3_step (by rfl) dec_p4_79 dec_tail_p3_80))
private lemma glue_p2_84 : checkP2 137 2 (ubStepInf D1 137) (lbStepFast D1 137 2) (primesList.drop 3) = true :=
  (checkP2_step (by rfl) glue_p3_81 (checkP2_step (by rfl) dec_p3_82 dec_tail_p2_83))
private lemma glue_p2_87 : checkP2 139 2 (ubStepInf D1 139) (lbStepFast D1 139 2) (primesList.drop 4) = true :=
  (checkP2_step (by rfl) dec_p3_85 dec_tail_p2_86)

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro m hodd hc7 hge127 hle157 hm3 hm7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, h12, h23, h34, h45, h56, h67,
    hp1, hp2, hp3, hp4, hp5, hp6, hp7, h1d, h2d, h3d, h4d, h5d, h6d, h7d, hpf⟩ :=
    omega7_decompose hc7
  have hp1_ge : 127 ≤ p1 := hge127 p1 hp1 h1d
  have hp1_le : p1 ≤ 157 := by
    obtain ⟨q, hqp, hqd, hq157⟩ := hle157
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      linarith only [h12, h23, h34, h45, h56, h67, hq157]
  have hp7o : p7 % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hodd h7d)
  obtain ⟨hm2, hsig⟩ := factor_m7 hm0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 h12 h23 h34 h45 h56 h67 hpf
  have he1 : 1 ≤ m.factorization p1 := (hp1.dvd_iff_one_le_factorization hm0).mp h1d
  have he2 : 1 ≤ m.factorization p2 := (hp2.dvd_iff_one_le_factorization hm0).mp h2d
  have he3 : 1 ≤ m.factorization p3 := (hp3.dvd_iff_one_le_factorization hm0).mp h3d
  have he4 : 1 ≤ m.factorization p4 := (hp4.dvd_iff_one_le_factorization hm0).mp h4d
  have he5 : 1 ≤ m.factorization p5 := (hp5.dvd_iff_one_le_factorization hm0).mp h5d
  have he6 : 1 ≤ m.factorization p6 := (hp6.dvd_iff_one_le_factorization hm0).mp h6d
  have he7 : 1 ≤ m.factorization p7 := (hp7.dvd_iff_one_le_factorization hm0).mp h7d
  have hpow_ge : ∀ {p e : ℕ}, 127 ≤ p → 1 ≤ e → 127 ^ 2 ≤ p ^ (2 * e) := fun hp he =>
    le_trans (Nat.pow_le_pow_left hp 2) (Nat.pow_le_pow_right (by omega) (by omega))
  have hb1 : 127 ^ 2 ≤ p1 ^ (2 * m.factorization p1) := hpow_ge hp1_ge he1
  have hb2 : 127 ^ 2 ≤ p2 ^ (2 * m.factorization p2) := hpow_ge (by omega) he2
  have hb3 : 127 ^ 2 ≤ p3 ^ (2 * m.factorization p3) := hpow_ge (by omega) he3
  have hb4 : 127 ^ 2 ≤ p4 ^ (2 * m.factorization p4) := hpow_ge (by omega) he4
  have hb5 : 127 ^ 2 ≤ p5 ^ (2 * m.factorization p5) := hpow_ge (by omega) he5
  have hb6 : 127 ^ 2 ≤ p6 ^ (2 * m.factorization p6) := hpow_ge (by omega) he6
  have hb7 : 127 ^ 2 ≤ p7 ^ (2 * m.factorization p7) := hpow_ge (by omega) he7
  have hB5_ge : 127 ^ 10 ≤ p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3) hb4) hb5
    simpa [show 127 ^ 2 * 127 ^ 2 * 127 ^ 2 * 127 ^ 2 * 127 ^ 2 = 127 ^ 10 by norm_num] using h
  have hB6_ge : 127 ^ 12 ≤ p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
    have h := Nat.mul_le_mul hB5_ge hb6
    simpa [show 127 ^ 10 * 127 ^ 2 = 127 ^ 12 by norm_num] using h
  have h6lt : p6 - 1 < p6 ^ (2 * m.factorization p6) :=
    lt_of_lt_of_le (Nat.sub_lt hp6.pos zero_lt_one) (Nat.le_self_pow (by omega) p6)
  have h7lt : p7 - 1 < p7 ^ (2 * m.factorization p7) :=
    lt_of_lt_of_le (Nat.sub_lt hp7.pos zero_lt_one) (Nat.le_self_pow (by omega) p7)
  have hD2_lt_B6 : D2 < p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) :=
    lt_of_lt_of_le (by norm_num) hB6_ge
  have hD1_lt_B5 : D1 < p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) :=
    lt_of_lt_of_le (by norm_num) hB5_ge
  have hD2p7 : D2 * (p7 - 1) < m ^ 2 := by
    rw [hm2]
    exact Nat.mul_lt_mul_of_lt_of_le hD2_lt_B6 h7lt.le (pow_pos hp7.pos _)
  have hD2m : D2 < m ^ 2 := by
    rw [hm2]
    exact lt_of_lt_of_le hD2_lt_B6 (Nat.le_mul_of_pos_right _ (pow_pos hp7.pos _))
  have hD1p7 : D1 * (p7 - 1) < m ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num : D1 ≤ D2)) hD2p7
  have hD1m : D1 < m ^ 2 := lt_trans (by norm_num : D1 < D2) hD2m
  have hD1p67 : D1 * (p6 - 1) * (p7 - 1) < m ^ 2 := by
    rw [hm2]
    exact Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le hD1_lt_B5 h6lt.le (pow_pos hp6.pos _))
      h7lt.le (pow_pos hp7.pos _)
  have hs0 := primesList_suffix
  have hs1 : PrimeSuffix 128 (primesList.drop 1) := hs0.2.2.2.2
  have hs2 : PrimeSuffix 132 (primesList.drop 2) := hs1.2.2.2.2
  have hs3 : PrimeSuffix 138 (primesList.drop 3) := hs2.2.2.2.2
  have hs4 : PrimeSuffix 140 (primesList.drop 4) := hs3.2.2.2.2
  have hs5 : PrimeSuffix 150 (primesList.drop 5) := hs4.2.2.2.2
  have hs6 : PrimeSuffix 152 (primesList.drop 6) := hs5.2.2.2.2
  have hs7 : PrimeSuffix 158 (primesList.drop 7) := hs6.2.2.2.2
  rcases primes_127_157 hp1_ge hp1_le hp1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_p1 hm0 heq hm3 hm7 hD1m hD1p67 hD1p7 hD2m hD2p7
      hp1 hp2 hp3 hp4 hp5 hp6 hp7 h1d h2d h3d h4d h5d h6d
      (Or.inr ⟨rfl, Or.inl (by norm_num)⟩) hp7o h12 h23 h34 h45 h56 h67 he6 he7 hm2 hsig hs1 glue_p2_51
  · exact close_p1 hm0 heq hm3 hm7 hD1m hD1p67 hD1p7 hD2m hD2p7
      hp1 hp2 hp3 hp4 hp5 hp6 hp7 h1d h2d h3d h4d h5d h6d
      (Or.inl rfl) hp7o h12 h23 h34 h45 h56 h67 he6 he7 hm2 hsig hs2 glue_p2_77
  · exact close_p1 hm0 heq hm3 hm7 hD1m hD1p67 hD1p7 hD2m hD2p7
      hp1 hp2 hp3 hp4 hp5 hp6 hp7 h1d h2d h3d h4d h5d h6d
      (Or.inr ⟨rfl, Or.inr (Or.inr (by norm_num))⟩) hp7o h12 h23 h34 h45 h56 h67 he6 he7 hm2 hsig hs3 glue_p2_84
  · exact close_p1 hm0 heq hm3 hm7 hD1m hD1p67 hD1p7 hD2m hD2p7
      hp1 hp2 hp3 hp4 hp5 hp6 hp7 h1d h2d h3d h4d h5d h6d
      (Or.inr ⟨rfl, Or.inl (by norm_num)⟩) hp7o h12 h23 h34 h45 h56 h67 he6 he7 hm2 hsig hs4 glue_p2_87
  · exact close_p1 hm0 heq hm3 hm7 hD1m hD1p67 hD1p7 hD2m hD2p7
      hp1 hp2 hp3 hp4 hp5 hp6 hp7 h1d h2d h3d h4d h5d h6d
      (Or.inr ⟨rfl, Or.inr (Or.inl (by norm_num))⟩) hp7o h12 h23 h34 h45 h56 h67 he6 he7 hm2 hsig hs5 dec_p2_88
  · exact close_p1 hm0 heq hm3 hm7 hD1m hD1p67 hD1p7 hD2m hD2p7
      hp1 hp2 hp3 hp4 hp5 hp6 hp7 h1d h2d h3d h4d h5d h6d
      (Or.inr ⟨rfl, Or.inl (by norm_num)⟩) hp7o h12 h23 h34 h45 h56 h67 he6 he7 hm2 hsig hs6 dec_p2_89
  · exact close_p1 hm0 heq hm3 hm7 hD1m hD1p67 hD1p7 hD2m hD2p7
      hp1 hp2 hp3 hp4 hp5 hp6 hp7 h1d h2d h3d h4d h5d h6d
      (Or.inr ⟨rfl, Or.inl (by norm_num)⟩) hp7o h12 h23 h34 h45 h56 h67 he6 he7 hm2 hsig hs7 dec_p2_90

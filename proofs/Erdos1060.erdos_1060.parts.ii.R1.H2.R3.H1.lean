import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R3

-- Credit: @PythonProgrammer77

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem geometric_bound {q : ℕ} (hq : 2 ≤ q) (e : ℕ) :
    ∑ i ∈ range (e + 1), q ^ i < 2 * q ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left (q ^ e) hq]

private theorem prime_dvd_sigma_lt {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : p ∣ σ 1 k) : p < 2*k := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (Nat.ne_of_gt hk)] at h
  simp only [mul_one] at h
  obtain ⟨q, hq, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hpos : 0 < ∑ i ∈ range (k.factorization q + 1), q ^ i :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩
  have hb : q ^ k.factorization q ≤ k := Nat.le_of_dvd hk (Nat.ordProj_dvd k q)
  exact (Nat.le_of_dvd hpos hd).trans_lt ((geometric_bound hprime.two_le _).trans_le (by omega))

private theorem fiber_bound {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) :
    (n.divisors.filter fun k => k ≤ n.sqrt ∧ k * σ 1 k = n).card ≤
      n / p ^ 2 + (2 * n - 1) / p ^ 2 := by
  let A := (Icc 1 (n/p^2)).image (fun a => p*a)
  let B := (Icc 1 ((2*n-1)/p^2)).image (fun b => n/(p*b))
  have hsubset : (n.divisors.filter fun k => k ≤ n.sqrt ∧ k * σ 1 k = n) ⊆ A ∪ B := by
    intro k hk
    obtain ⟨hkdiv, hks, he⟩ := mem_filter.mp hk
    have hkpos := Nat.pos_of_mem_divisors hkdiv
    have hsq : k*k ≤ n := (Nat.mul_le_mul hks hks).trans (Nat.sqrt_le _)
    have hprod : p ∣ k * σ 1 k := he ▸ hpn
    rcases hp.dvd_mul.mp hprod with hpk | hps
    · obtain ⟨a, ha⟩ := hpk
      have hap : 0 < a := by by_contra! hz; simp [show a = 0 by omega] at ha; omega
      have hl : a * p^2 ≤ n := calc
        a * p^2 = p*k := by rw [ha]; ring
        _ ≤ k*k := Nat.mul_le_mul_right k (Nat.le_of_dvd hkpos ⟨a,ha⟩)
        _ ≤ n := hsq
      exact mem_union_left _ (mem_image.mpr ⟨a, mem_Icc.mpr
        ⟨hap, (Nat.le_div_iff_mul_le (pow_pos hp.pos 2)).mpr hl⟩, ha.symm⟩)
    · have hsmall := prime_dvd_sigma_lt hp hkpos hps
      obtain ⟨b, hb⟩ := hps
      have hspos := ArithmeticFunction.sigma_pos 1 k hkpos.ne'
      have hbp : 0 < b := by by_contra! hz; simp [show b = 0 by omega] at hb; omega
      have hl : b*p^2 < 2*n := calc
        b*p^2 = p*(σ 1 k) := by rw [hb]; ring
        _ < (2*k)*(σ 1 k) := Nat.mul_lt_mul_of_pos_right hsmall hspos
        _ = 2*n := by rw [← he]; ring
      have hval : n / (p*b) = k := Nat.div_eq_of_eq_mul_left (Nat.mul_pos hp.pos hbp)
        (by rw [← hb]; exact he.symm)
      exact mem_union_right _ (mem_image.mpr ⟨b, mem_Icc.mpr
        ⟨hbp, (Nat.le_div_iff_mul_le (pow_pos hp.pos 2)).mpr (by omega)⟩, hval⟩)
  calc
    _ ≤ (A ∪ B).card := card_le_card hsubset
    _ ≤ A.card + B.card := card_union_le A B
    _ ≤ (Icc 1 (n / p^2)).card + (Icc 1 ((2*n-1)/p^2)).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp [Nat.card_Icc]

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R3.H1 := by
  intro n p hn hp hpn
  exact fiber_bound hn hp hpn

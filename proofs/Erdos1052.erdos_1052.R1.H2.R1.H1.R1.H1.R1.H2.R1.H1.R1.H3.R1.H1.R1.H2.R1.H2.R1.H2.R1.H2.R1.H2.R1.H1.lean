import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- The Lucas certificate and the dyadic forced-prime calculation are adapted from
-- The other chain starts from the exact 3-primary component in this step.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace DyadicPrimeCertificate

theorem pne {p q e x : ℕ} {a : ZMod p} (he : (p - 1) / q = e := by norm_num)
    (h2 : a ^ e = ((x : ℕ) : ZMod p) := by (push_cast; reduce_mod_char)) (hx : x % p ≠ 1 % p := by norm_num) :
    a ^ ((p - 1) / q) ≠ 1 := by
  rw [he, h2]; exact zmod_ne_one hx

private theorem prime_286297736737 : Nat.Prime 286297736737 := by
  refine lucas_primality 286297736737 (7 : ZMod 286297736737) ?_ (fun q hq hd => ?_)
  · rw [show 286297736737 - 1 = 286297736736 from by norm_num]
    reduce_mod_char
  · have e : 286297736737 - 1 = [2 ^ 5, 3 ^ 1, 11 ^ 1, 79 ^ 2, 43441 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 143148868368) (x := 286297736736)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 95432578912) (x := 178026525535)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 26027066976) (x := 122434056610)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 3624021984) (x := 217095428881)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 6590496) (x := 180568610765)

private theorem impossible {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 632 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 632 = (2 ^ 200) ^ 3 * 2 ^ 32 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 3 * 2 ^ 32 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g286297736737 : 286297736737 ∈ P :=
    S2 286297736737 prime_286297736737 (by norm_num) (hnz (by norm_num)) (R 286297736737 (by norm_num))
  have h661 : 661 ∈ P :=
    S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have h331 : 331 ∈ P :=
    S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 h661 (by norm_num)
  have h83 : 83 ∈ P :=
    S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 h331 (by norm_num)
  have h13 : 13 ∈ P :=
    S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 286297736737 g286297736737 (by norm_num)
  have heq := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num))
    13 h13 83 h83 (by norm_num) (by norm_num)
  norm_num at heq

end DyadicPrimeCertificate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hiff he _ _ _ hcls
  intros
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 632) = 632 := by
    rw [ha]
    exact hcls
  rw [he] at E
  exact DyadicPrimeCertificate.impossible hP E (two_pow_add_one_dvd_of_odd_mul (d := 632) hD)

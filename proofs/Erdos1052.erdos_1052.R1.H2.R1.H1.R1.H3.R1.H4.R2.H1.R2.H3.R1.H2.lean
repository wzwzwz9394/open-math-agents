import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H3_R1
import Mathlib

/-!
A reciprocal bound for the large terminal labels on seven prime bases.
A large smooth successor has at least one prime-power component above 2^24.
In each such group, divide by a common power of that prime and bound the
reciprocal sum over the resulting distinct smooth numbers with the finite
Euler product. A logarithmic inequality converts the summed tail bound to
the requested product bound.

CurioSAI Lab, @parton69 (Codex, gpt-6.2-astra and gpt-6.2-sol). This proof
uses Mathlib’s finite Euler product and the terminal-prime setting of @novnski.
-/

namespace OMA.SixBaseTail

open Finset

private theorem reciprocal_mass (S M : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (hM : ∀ m ∈ M, m ∈ Nat.factoredNumbers S) :
    (∑ m ∈ M, (m : ℝ)⁻¹) ≤ 2 ^ S.card := by
  classical
  let f : ℕ →* ℝ :=
    { toFun := fun m => (m : ℝ)⁻¹
      map_one' := by simp
      map_mul' := fun m n => by simp [Nat.cast_mul, mul_comm] }
  have hprime (q : ℕ) (hq : q.Prime) : ‖f q‖ < 1 := by
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    have hq0 : (0 : ℝ) ≤ q := by positivity
    change ‖(q : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hq0)]
    exact inv_lt_one_of_one_lt₀ hq1
  obtain ⟨_, hsum⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := f) (fun {q} => hprime q) S
  let emb : {m // m ∈ M} ↪ Nat.factoredNumbers S :=
    ⟨fun m => ⟨m, hM _ m.property⟩, fun x y h => Subtype.ext (congrArg (fun z : Nat.factoredNumbers S => (z : ℕ)) h)⟩
  have hle := hsum.summable.sum_le_tsum (M.attach.map emb) (by
    intro m _
    change 0 ≤ ((m : ℕ) : ℝ)⁻¹
    positivity)
  rw [hsum.tsum_eq, Finset.sum_map, Finset.filter_true_of_mem hS] at hle
  change (∑ m ∈ M.attach, ((m : ℕ) : ℝ)⁻¹) ≤
    ∏ q ∈ S, (1 - (q : ℝ)⁻¹)⁻¹ at hle
  rw [Finset.sum_attach M (fun m : ℕ => (m : ℝ)⁻¹)] at hle
  refine hle.trans ?_
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod
  · intro q hq
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (hS q hq).one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hq1).le)
  · intro q hq
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hS q hq).two_le
    have hi : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hq2
    apply inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2)
    linarith

private theorem large_component {S : Finset ℕ} {m : ℕ} (hS : S.card = 7)
    (hm : 2^168 < m) (hsub : m.primeFactors ⊆ S) :
    ∃ q ∈ m.primeFactors, 2^24 < q ^ m.factorization q := by
  by_contra! h
  have hb : ∏ q ∈ m.primeFactors, q ^ m.factorization q ≤
      ∏ _ ∈ m.primeFactors, (2^24 : ℕ) :=
    Finset.prod_le_prod' h
  rw [← Nat.prod_primeFactors_pow_factorization (show m ≠ 0 by omega), Finset.prod_const] at hb
  have hc : m.primeFactors.card ≤ 7 := by simpa [hS] using Finset.card_le_card hsub
  have hp : (2^24 : ℕ)^m.primeFactors.card ≤ (2^24 : ℕ)^7 :=
    Nat.pow_le_pow_right (by decide) hc
  exact (not_le_of_gt hm) (hb.trans (hp.trans_eq (by decide +kernel)))

private theorem grouped_mass (S T : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (hcard : S.card = 7) (hT : ∀ p ∈ T, (p+1) ∈ Nat.factoredNumbers S)
    (j : ℕ) (hj : 2^24 < j) (hdiv : ∀ p ∈ T, j ∣ p+1) :
    (∑ p ∈ T, ((p+1 : ℕ) : ℝ)⁻¹) ≤ 128 / 2^24 := by
  classical
  let M := T.image (fun p => (p+1)/j)
  have hm : ∀ m ∈ M, m ∈ Nat.factoredNumbers S := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact Nat.mem_factoredNumbers_of_dvd (hT p hp) (Nat.div_dvd_of_dvd (hdiv p hp))
  have inj : Set.InjOn (fun p => (p+1)/j) ↑T := by
    intro p hp q hq he
    have he' := congrArg (fun k => j*k) he
    rw [Nat.mul_div_cancel' (hdiv p hp), Nat.mul_div_cancel' (hdiv q hq)] at he'
    omega
  have hl := reciprocal_mass S M hS hm
  change (∑ m ∈ T.image (fun p => (p+1)/j), (m : ℝ)⁻¹) ≤ _ at hl
  rw [Finset.sum_image inj, hcard] at hl
  have hreal : (2^24 : ℝ) < j := by exact_mod_cast hj
  have hjpos : 0 ≤ (j : ℝ)⁻¹ := by positivity
  calc
    (∑ p ∈ T, ((p+1 : ℕ) : ℝ)⁻¹) =
        ∑ p ∈ T, (j : ℝ)⁻¹ * (((p+1)/j : ℕ) : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      have he := congrArg (fun m : ℕ => (m : ℝ)) (Nat.mul_div_cancel' (hdiv p hp)).symm
      push_cast at he
      simp only [Nat.cast_add, Nat.cast_one, he, mul_inv]
    _ = (j : ℝ)⁻¹ * ∑ p ∈ T, (((p+1)/j : ℕ) : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (j : ℝ)⁻¹ * 2^7 := mul_le_mul_of_nonneg_left hl hjpos
    _ ≤ 128 / 2^24 := by
      have hi : (j : ℝ)⁻¹ ≤ (2^24 : ℝ)⁻¹ := by
        simpa [one_div] using (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2^24) hreal.le)
      calc
        _ ≤ (2^24 : ℝ)⁻¹ * 2^7 := mul_le_mul_of_nonneg_right hi (by positivity)
        _ = _ := by norm_num

theorem reciprocal_tail (S T : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (hcard : S.card = 7)
    (hT : ∀ p ∈ T, 2^168 < p ∧ (p+1).primeFactors ⊆ S) :
    (∑ p ∈ T, ((p+1 : ℕ) : ℝ)⁻¹) ≤ 7 * (128 / 2^24) := by
  classical
  let J (q : ℕ) := q ^ (Nat.log q (2^24) + 1)
  have hbig : ∀ q ∈ S, 2^24 < J q := fun q hq =>
    Nat.lt_pow_succ_log_self (hS q hq).one_lt (2^24)
  have hJ : ∀ p ∈ T, ∃ q ∈ S, J q ∣ p+1 := by
    intro p hp
    obtain ⟨hlarge, hs⟩ := hT p hp
    obtain ⟨q, hq, hqbig⟩ := large_component hcard (show 2^168 < p+1 by omega) hs
    have hqS := hs hq
    have hle : Nat.log q (2^24) + 1 ≤ (p+1).factorization q := by
      by_contra! h
      have hs := Nat.pow_le_pow_right (hS q hqS).pos (show (p+1).factorization q ≤ Nat.log q (2^24) by omega)
      exact (not_le_of_gt hqbig) (hs.trans (Nat.pow_log_le_self q (by decide)))
    exact ⟨q, hqS, ((hS q hqS).pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr hle⟩
  calc
    (∑ p ∈ T, ((p+1 : ℕ) : ℝ)⁻¹) ≤
        ∑ p ∈ T, ∑ q ∈ S, if J q ∣ p+1 then ((p+1 : ℕ) : ℝ)⁻¹ else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨q, hm, hd⟩ := hJ p hp
      have h := Finset.single_le_sum (f := fun q => if J q ∣ p+1 then ((p+1 : ℕ) : ℝ)⁻¹ else 0)
        (fun r _ => by split <;> positivity) hm
      simpa only [if_pos hd] using h
    _ = ∑ q ∈ S, ∑ p ∈ T.filter (fun p => J q ∣ p+1), ((p+1 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _ ∈ S, (128 / 2^24 : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact grouped_mass S _ hS hcard (fun p hp => Nat.mem_factoredNumbers_of_primeFactors_subset
        (Nat.succ_ne_zero p) (hT p (Finset.mem_filter.mp hp).1).2) (J q) (hbig q hq)
        (fun p hp => (Finset.mem_filter.mp hp).2)
    _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num

private theorem term_log_bound (p : ℕ) (hp : 3 ≤ p) :
    Real.log (((p : ℝ) + 1) / (p-1)) ≤ 4 * (((p+1 : ℕ) : ℝ)⁻¹) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : (0 : ℝ) < (p : ℝ)-1 := by linarith
  have hnum : (0 : ℝ) < (p : ℝ)+1 := by linarith
  refine (Real.log_le_sub_one_of_pos (div_pos hnum hden)).trans ?_
  push_cast
  rw [show ((p : ℝ)+1)/((p : ℝ)-1) - 1 = 2/((p : ℝ)-1) by field_simp; ring]
  rw [← div_eq_mul_inv, div_le_div_iff₀ hden hnum]
  linarith

theorem large_terminal_product (E T : Finset ℕ) (hE : E.card = 6)
    (hpr : ∀ q ∈ E, q.Prime ∧ 5 ≤ q)
    (hT : ∀ p ∈ T, p.Prime ∧ 2^168 < p ∧ (p+1).primeFactors ⊆ insert 2 E) :
    (∏ p ∈ T, (((p : ℝ)+1)/(p-1))) ≤ 1024/1023 := by
  classical
  have h2 : 2 ∉ E := fun he => by have := (hpr 2 he).2; omega
  have hcard : (insert 2 E).card = 7 := by rw [Finset.card_insert_of_notMem h2, hE]
  have hS : ∀ q ∈ insert 2 E, q.Prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hm
    · exact Nat.prime_two
    · exact (hpr q hm).1
  have hsum := reciprocal_tail (insert 2 E) T hS hcard (fun p hp => (hT p hp).2)
  have h3 (p : ℕ) (hp : p ∈ T) : 3 ≤ p := by
    have := (hT p hp).2.1
    omega
  have hpos (p : ℕ) (hp : p ∈ T) : 0 < (((p : ℝ)+1)/(p-1)) := by
    have b : (3 : ℝ) ≤ p := by exact_mod_cast h3 p hp
    apply div_pos <;> linarith
  have hlog : (1 : ℝ)/1024 ≤ Real.log (1024/1023) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1023/1024)
    rw [show (1023/1024 : ℝ) = (1024/1023)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  apply (Real.log_le_log_iff (Finset.prod_pos hpos) (by norm_num : (0 : ℝ) < 1024/1023)).mp
  rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
  calc
    _ ≤ ∑ p ∈ T, 4 * (((p+1 : ℕ) : ℝ)⁻¹) :=
      Finset.sum_le_sum (fun p hp => term_log_bound p (h3 p hp))
    _ = 4 * ∑ p ∈ T, (((p+1 : ℕ) : ℝ)⁻¹) := by rw [Finset.mul_sum]
    _ ≤ 4 * (7 * (128 / 2^24)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ (1 : ℝ)/1024 := by norm_num
    _ ≤ _ := hlog

end OMA.SixBaseTail

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H3_R1.H2 := OMA.SixBaseTail.large_terminal_product

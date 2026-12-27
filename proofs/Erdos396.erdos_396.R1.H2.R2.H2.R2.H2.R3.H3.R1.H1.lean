import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R1
import Mathlib
open Finset Nat

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3.R1
-- Credit: @futurum-dev

/-! Kummer: v_p C(2c, c) is the number of carry positions l >= 1 of c (p^l <= 2 (c mod p^l)). For n = c p^v + i
with i < p, each carry position l of c gives the carry position l + v >= 2 of n, because
n mod p^(l+v) = (c mod p^l) p^v + i; and position 1 is a carry of n exactly when p <= 2 i. -/

namespace OMA396Kc

lemma count_aux {Cc Tn : Finset ℕ} {v : ℕ} (P : Prop) [Decidable P]
    (hmem : ∀ l ∈ Cc, l + v ∈ Tn ∧ l + v ≠ 1) (h1 : P → 1 ∈ Tn) :
    Cc.card + (if P then 1 else 0) ≤ Tn.card := by
  have hcard : (Cc.image (fun l => l + v)).card = Cc.card :=
    card_image_of_injective _ (add_left_injective v)
  by_cases hP : P
  · rw [if_pos hP]
    have h1mem := h1 hP
    have hsub : Cc.image (fun l => l + v) ⊆ Tn.erase 1 := by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨(hmem l hl).2, (hmem l hl).1⟩
    have h3 := card_le_card hsub
    rw [hcard, card_erase_of_mem h1mem] at h3
    have h4 := card_pos.mpr ⟨1, h1mem⟩
    omega
  · rw [if_neg hP]
    have hsub : Cc.image (fun l => l + v) ⊆ Tn := by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
      exact (hmem l hl).1
    have h3 := card_le_card hsub
    rw [hcard] at h3
    omega

lemma le_log_aux {p x y : ℕ} (hp : 2 ≤ p) (h : p ^ x ≤ y) : x ≤ log p y := by
  have hy : y ≠ 0 := by
    have := pow_pos (show 0 < p by omega) x
    omega
  exact le_log_of_pow_le (by omega) h

end OMA396Kc

open OMA396Kc in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R1.H1 := by
  intro p n i v c hp hn hi hv
  have hp2 : 2 ≤ p := hp.two_le
  have hpv : p ≤ p ^ v := le_self_pow hv.ne' p
  have key := factorization_choose' (p := p) (n := c) (k := c) (b := log p (c + c) + 1) hp
    (lt_succ_self _)
  rw [centralBinom_eq_two_mul_choose, two_mul, key]
  obtain ⟨V, hV⟩ : ∃ V, V = p ^ v := ⟨_, rfl⟩
  have hn' : n = c * V + i := by rw [hV]; exact hn
  have hpV : p ≤ V := by rw [hV]; exact hpv
  refine count_aux (v := v) (p ≤ 2 * i) ?_ ?_
  · intro l hl
    obtain ⟨hl1, hcar⟩ := mem_filter.mp hl
    have hl1' := (mem_Ico.mp hl1).1
    have hpl : 0 < p ^ l := pow_pos (by omega) l
    obtain ⟨q, r, A, hA, hdm, hr, hcar'⟩ : ∃ q r A, A = p ^ l ∧ A * q + r = c ∧ r < A ∧ A ≤ r + r :=
      ⟨c / p ^ l, c % p ^ l, p ^ l, rfl, div_add_mod c (p ^ l), mod_lt _ hpl, hcar⟩
    have hpow : p ^ (l + v) = A * V := by rw [hA, hV, pow_add]
    have hnq : n = q * (A * V) + (r * V + i) := by rw [hn', ← hdm]; ring
    have h1 : A * V ≤ (r + r) * V := mul_le_mul_right V hcar'
    have h2 : (r + 1) * V ≤ A * V := mul_le_mul_right V hr
    have hlt : r * V + i < A * V := by nlinarith
    have hmod : n % (A * V) = r * V + i := by rw [hnq]; exact mul_add_mod_of_lt hlt
    have hrc : r ≤ c := by rw [← hdm]; exact le_add_left _ _
    have h3 : r * V ≤ c * V := mul_le_mul_right V hrc
    have H2n : A * V ≤ 2 * n := by nlinarith
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩, by omega⟩
    · exact le_log_aux hp2 (by rw [hpow]; exact H2n)
    · rw [hpow, hmod]
      nlinarith
  · intro h2i
    have hmod1 : n % p ^ 1 = i := by
      rw [pow_one]
      obtain ⟨w, hw⟩ : p ∣ c * p ^ v := Dvd.dvd.mul_left (dvd_pow_self p hv.ne') c
      rw [hn, hw, mul_comm p w]
      exact mul_add_mod_of_lt hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, ?_⟩, ?_⟩
    · apply le_log_aux hp2
      rw [pow_one]
      omega
    · rw [hmod1, pow_one]
      exact h2i

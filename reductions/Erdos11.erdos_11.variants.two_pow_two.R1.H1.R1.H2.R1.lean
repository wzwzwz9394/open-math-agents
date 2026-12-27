import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R1

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R1_H2_R1

open Finset

/-- Distinct residues in one short initial segment. -/
def H1 : Prop :=
  (∀ i j : Fin 6, (2 : ℕ) ^ i.val ≡ 2 ^ j.val [MOD 3 * 3] → i = j) ∧ (∀ i j : Fin 12, (2 : ℕ) ^ i.val ≡ 2 ^ j.val [MOD 5 * 5] → i = j) ∧ (∀ i j : Fin 12, (2 : ℕ) ^ i.val ≡ 2 ^ j.val [MOD 7 * 7] → i = j) ∧
  (∀ i j : Fin 12, (2 : ℕ) ^ i.val ≡ 2 ^ j.val [MOD 11 * 11] → i = j) ∧ (∀ i j : Fin 12, (2 : ℕ) ^ i.val ≡ 2 ^ j.val [MOD 13 * 13] → i = j)

/-- Find a window in which at most five positions are hit by any large prime square. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 1 → 1000000 < n →
    ∃ a : ℕ, 0 < a ∧ 2 ^ (a + 11) < n ∧
      ∃ S : Finset ℕ, S.card ≤ 5 ∧
        ∀ l ∈ Ico a (a + 12), ∀ p : ℕ, p.Prime → 17 ≤ p →
          p * p ∣ n - 2 ^ l → l ∈ S

lemma finite_check : H1 := by
  unfold H1 Nat.ModEq
  decide

lemma bound (n a p w : ℕ) (hc : Nat.Coprime (p * p) 2) (hs : ∀ i j : Fin w, (2 : ℕ) ^ i.val ≡ 2 ^ j.val [MOD p * p] → i = j) :
    ((Ico a (a + w)).filter fun l => n ≡ 2 ^ l [MOD p * p]).card ≤ 1 := by
  rw [card_le_one_iff]
  intro i j hi hj
  obtain ⟨hi, ei⟩ := mem_filter.mp hi
  obtain ⟨hj, ej⟩ := mem_filter.mp hj
  rw [mem_Ico] at hi hj
  have e := ei.symm.trans ej
  have h : 2 ^ a * 2 ^ (i - a) ≡ 2 ^ a * 2 ^ (j - a) [MOD p * p] := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hi.1, Nat.add_sub_of_le hj.1]
    exact e
  have eq := hs ⟨i - a, by omega⟩ ⟨j - a, by omega⟩
    (Nat.ModEq.cancel_left_of_coprime (hc.pow_right a) h)
  have hval : i - a = j - a := congrArg Fin.val eq
  omega

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R1.H2 := by
  rintro ⟨h3, h5, h7, h11, h13⟩ h n hm hn
  obtain ⟨a, ha, ht, S, hS, hs⟩ := h n hm hn
  let hits := fun (n a p w : ℕ) => (Ico a (a + w)).filter fun l => n ≡ 2 ^ l [MOD p * p]
  let B := S ∪ hits n a 3 6 ∪ hits n (a + 6) 3 6 ∪ hits n a 5 12 ∪
    hits n a 7 12 ∪ hits n a 11 12 ∪ hits n a 13 12
  have hb : B.card < (Ico a (a + 12)).card := by
    rw [Nat.card_Ico]
    have step (U V : Finset ℕ) (k : ℕ) (hv : V.card ≤ 1) (hu : U.card ≤ k) :
        (U ∪ V).card ≤ k + 1 := (card_union_le U V).trans (Nat.add_le_add hu hv)
    have b : B.card ≤ 11 := by
      unfold B hits
      exact step _ _ 10 (bound n a 13 12 (by decide) h13) <|
        step _ _ 9 (bound n a 11 12 (by decide) h11) <|
        step _ _ 8 (bound n a 7 12 (by decide) h7) <|
        step _ _ 7 (bound n a 5 12 (by decide) h5) <|
        step _ _ 6 (bound n (a + 6) 3 6 (by decide) h3) <|
        step _ _ 5 (bound n a 3 6 (by decide) h3) hS
    omega
  obtain ⟨l, hl, hout⟩ := exists_mem_notMem_of_card_lt_card hb
  have hl' := mem_Ico.mp hl
  have hlt : 2 ^ l < n := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) ht
  refine ⟨n - 2 ^ l, l, Nat.squarefree_iff_prime_squarefree.mpr ?_, by omega⟩
  intro p hp hd
  apply hout
  by_cases big : 17 ≤ p
  · have := hs l hl p hp big hd
    simp only [B, mem_union]
    tauto
  have he := ((Nat.modEq_iff_dvd' hlt.le).mpr hd).symm
  have cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    revert hp
    interval_cases p <;> decide
  simp only [B, mem_union, hits, mem_filter, mem_Ico]
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hd2 : 2 ∣ 2 ^ l := dvd_pow_self _ (by omega)
    change 4 ∣ n - 2 ^ l at hd
    omega
  all_goals simp only [he, and_true] <;> omega
end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R1_H2_R1

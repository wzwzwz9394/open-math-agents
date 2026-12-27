-- Source: https://oeis.org/A005809
-- Credit: @Nealanio
import OMAReductions.R_oeis_a005809_R1_H2_R1_H3_R1_H2_R1

namespace OeisA005809H2

private def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChoose n k * (n - k) / (k + 1)

private lemma fastChoose_eq (n : ℕ) : ∀ k, fastChoose n k = Nat.choose n k
  | 0 => by simp [fastChoose]
  | k + 1 => by
    simp only [fastChoose, fastChoose_eq n k]
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def checkRange : Bool :=
  (List.range 301).all fun i =>
    let n := 102 + i
    if n % 2 = 0 && n % 3 != 0 then
      fastChoose (3 * n) n % (n ^ 3) != 3
    else true

private lemma checkRange_true : checkRange = true := by decide +kernel

end OeisA005809H2

theorem OMA.solution : OMA.R_oeis_a005809_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi h2 h3 _ _ _ _ _ hmod
  have hmem : n - 102 ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hchk := (List.all_eq_true.mp OeisA005809H2.checkRange_true) (n - 102) hmem
  have hn : 102 + (n - 102) = n := by omega
  have h3' : n % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  simp only [hn, h2, h3', bne_iff_ne, ne_eq, decide_true, Bool.true_and,
    not_false_eq_true, ↓reduceIte] at hchk
  rw [OeisA005809H2.fastChoose_eq] at hchk
  have hlt : 3 < n ^ 3 := by
    calc 3 < 102 ^ 3 := by decide
      _ ≤ n ^ 3 := Nat.pow_le_pow_left hlo 3
  have hrem : Nat.choose (3 * n) n % n ^ 3 = 3 := by
    change Nat.choose (3 * n) n % n ^ 3 = 3 % n ^ 3 at hmod
    rwa [Nat.mod_eq_of_lt hlt] at hmod
  exact hchk hrem

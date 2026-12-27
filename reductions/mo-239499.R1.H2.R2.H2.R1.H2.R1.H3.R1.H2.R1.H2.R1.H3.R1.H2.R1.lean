import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

private def Window (lo hi : ℕ) : Prop := ∀ m p q n : ℕ,
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  lo < m → m ≤ hi → p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  (p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
  p * q ≠ 4 + n ^ 2

private def Covers (xs : List (ℕ × Bool)) : Prop :=
  ∀ m p q n : ℕ, ∀ plus : Bool, (m, plus) ∈ xs →
    p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
    4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
    p * q ∣ (if plus then 2 ^ m + 2 ^ ((m + 1) / 2) + 1
      else 2 ^ m - 2 ^ ((m + 1) / 2) + 1) → p * q ≠ 4 + n ^ 2

private def badPrimes : List ℕ := [5, 11, 17, 29, 47, 89, 197, 593, 599, 617]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem valid_block_591 : ∀ k : Fin 41,
    let m := k.val + 591
    m % 2 = 1 → ¬ 9 ∣ m → (∀ r ∈ badPrimes, ¬ r ∣ m) →
    m ∈ [597, 601, 607, 613, 619, 631] := by
  decide +kernel

private theorem valid_m_mem (m : ℕ) (hlo : 590 < m)
    (hhi : m ≤ 631) (hodd : m % 2 = 1) (h9 : ¬ 9 ∣ m)
    (hbad : ∀ r ∈ badPrimes, ¬ r ∣ m) :
    m ∈ [597, 601, 607, 613, 619, 631] := by
  have hmEq : m - 591 + 591 = m := by omega
  have hmem := valid_block_591 ⟨m - 591, by omega⟩
  change (m - 591 + 591) % 2 = 1 → ¬ 9 ∣ m - 591 + 591 →
    (∀ r ∈ badPrimes, ¬ r ∣ m - 591 + 591) →
    m - 591 + 591 ∈ [597, 601, 607, 613, 619, 631] at hmem
  rw [hmEq] at hmem
  specialize hmem hodd h9 hbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def H1 : Prop := Window 541 578
def H2 : Prop := Window 578 590
def H3 : Prop := Covers [(597, false), (597, true), (601, false), (601, true), (607, false), (607, true)]
def H4 : Prop := Covers [(613, false), (613, true), (619, false), (619, true), (631, false), (631, true)]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 m p q n hm hm9 hmr hlo hhi hp hq hpq hmod hmp hmq hbranch
  by_cases h578 : m ≤ 578
  · exact h1 m p q n hm hm9 hmr hlo h578 hp hq hpq hmod hmp hmq hbranch
  by_cases h590 : m ≤ 590
  · exact h2 m p q n hm hm9 hmr (by omega) h590 hp hq hpq hmod hmp hmq hbranch
  have hbad : ∀ r ∈ badPrimes, ¬ r ∣ m := by
    intro r hr hrd
    obtain ⟨hrp, hr3, hrmod⟩ := badPrimes_prop r hr
    rcases hmr r hrp hrd with h | h
    · exact hr3 h
    · exact hrmod h
  have hh := valid_m_mem m (by omega) hhi hm hm9 hbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hbranch with hL | hM
    · exact h3 597 p q n false (by decide) hp hq hpq hmod hmp hmq hL
    · exact h3 597 p q n true (by decide) hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact h3 601 p q n false (by decide) hp hq hpq hmod hmp hmq hL
    · exact h3 601 p q n true (by decide) hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact h3 607 p q n false (by decide) hp hq hpq hmod hmp hmq hL
    · exact h3 607 p q n true (by decide) hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact h4 613 p q n false (by decide) hp hq hpq hmod hmp hmq hL
    · exact h4 613 p q n true (by decide) hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact h4 619 p q n false (by decide) hp hq hpq hmod hmp hmq hL
    · exact h4 619 p q n true (by decide) hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact h4 631 p q n false (by decide) hp hq hpq hmod hmp hmq hL
    · exact h4 631 p q n true (by decide) hp hq hpq hmod hmp hmq hM

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

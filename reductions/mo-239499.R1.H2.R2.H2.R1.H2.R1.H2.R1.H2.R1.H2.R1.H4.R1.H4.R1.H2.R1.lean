import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1

private def branch (m : ℕ) (plus : Bool) : ℕ :=
  if plus then 2 ^ m + 2 ^ ((m + 1) / 2) + 1 else 2 ^ m - 2 ^ ((m + 1) / 2) + 1

private def Covers (group : List (ℕ × Bool)) : Prop := ∀ (m p q n : ℕ) (plus : Bool),
  (m, plus) ∈ group → p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 → p * q ∣ branch m plus → p * q ≠ 4 + n ^ 2

def H1 : Prop := Covers [(601, false), (613, false)]
def H2 : Prop := Covers [(597, false), (597, true), (601, true)]
def H3 : Prop := Covers [(607, true), (619, false), (631, false)]
def H4 : Prop := Covers [(607, false), (613, true), (619, true), (631, true)]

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


theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 m p q n hm_odd hm9 hmr3 hm495 hm_le hp hq hlt hmod8 h4p h4q hbranch
  have hnbad : ∀ r ∈ badPrimes, ¬ r ∣ m := by
    intro r hr hrm
    obtain ⟨hrp, hr3, hrmod⟩ := badPrimes_prop r hr
    rcases hmr3 r hrp hrm with h | h
    · exact hr3 h
    · exact hrmod h
  have hmem := valid_m_mem m hm495 hm_le hm_odd hm9 hnbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hbranch with hL | hM
    · exact h2 597 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h2 597 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h1 601 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h2 601 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h4 607 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h3 607 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h1 613 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h4 613 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h3 619 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h4 619 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h3 631 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h4 631 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1

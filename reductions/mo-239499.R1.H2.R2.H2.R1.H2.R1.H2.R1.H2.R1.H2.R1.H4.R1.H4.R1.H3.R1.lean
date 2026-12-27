import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1

private def branch (m : ℕ) (plus : Bool) : ℕ :=
  if plus then 2 ^ m + 2 ^ ((m + 1) / 2) + 1 else 2 ^ m - 2 ^ ((m + 1) / 2) + 1

private def Covers (group : List (ℕ × Bool)) : Prop := ∀ (m p q n : ℕ) (plus : Bool),
  (m, plus) ∈ group → p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 → p * q ∣ branch m plus → p * q ≠ 4 + n ^ 2


private def badPrimes : List ℕ := [5, 11, 17, 23, 53, 227, 233, 641, 647, 653, 659, 677, 683]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem valid_block_632 : ∀ k : Fin 64,
    let m := k.val + 632
    m % 2 = 1 → ¬ 9 ∣ m → (∀ r ∈ badPrimes, ¬ r ∣ m) →
    m ∈ [633, 637, 643, 651, 661, 669, 673, 679, 687, 691] := by
  decide +kernel

private theorem valid_block_696 : ∀ k : Fin 5,
    let m := k.val + 696
    m % 2 = 1 → ¬ 9 ∣ m → (∀ r ∈ badPrimes, ¬ r ∣ m) →
    m ∈ [] := by
  decide +kernel

private theorem valid_m_mem (m : ℕ) (hlo : 631 < m)
    (hhi : m ≤ 700) (hodd : m % 2 = 1) (h9 : ¬ 9 ∣ m)
    (hbad : ∀ r ∈ badPrimes, ¬ r ∣ m) :
    m ∈ [633, 637, 643, 651, 661, 669, 673, 679, 687, 691] := by
  by_cases hblock : m ≤ 695
  · have hmEq : m - 632 + 632 = m := by omega
    have hmem := valid_block_632 ⟨m - 632, by omega⟩
    change (m - 632 + 632) % 2 = 1 → ¬ 9 ∣ m - 632 + 632 →
      (∀ r ∈ badPrimes, ¬ r ∣ m - 632 + 632) →
      m - 632 + 632 ∈ [633, 637, 643, 651, 661, 669, 673, 679, 687, 691] at hmem
    rw [hmEq] at hmem
    specialize hmem hodd h9 hbad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  ·
    have hmEq : m - 696 + 696 = m := by omega
    have hmem := valid_block_696 ⟨m - 696, by omega⟩
    change (m - 696 + 696) % 2 = 1 → ¬ 9 ∣ m - 696 + 696 →
      (∀ r ∈ badPrimes, ¬ r ∣ m - 696 + 696) →
      m - 696 + 696 ∈ [] at hmem
    rw [hmEq] at hmem
    specialize hmem hodd h9 hbad
    simp at hmem


def H1 : Prop := Covers [(691, false)]
def H2 : Prop := Covers [(651, false), (669, false), (673, true), (679, false)]
def H3 : Prop := Covers [(633, false), (633, true), (643, true), (661, true), (669, true), (679, true), (687, true)]
def H4 : Prop := Covers [(637, false), (637, true), (643, false), (651, true), (661, false), (673, false), (687, false), (691, true)]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 m p q n hm_odd hm9 hmr3 hm495 hm_le hp hq hlt hmod8 h4p h4q hbranch
  have hnbad : ∀ r ∈ badPrimes, ¬ r ∣ m := by
    intro r hr hrm
    obtain ⟨hrp, hr3, hrmod⟩ := badPrimes_prop r hr
    rcases hmr3 r hrp hrm with h | h
    · exact hr3 h
    · exact hrmod h
  have hmem := valid_m_mem m hm495 hm_le hm_odd hm9 hnbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hbranch with hL | hM
    · exact h3 633 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h3 633 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h4 637 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h4 637 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h4 643 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h3 643 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h2 651 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h4 651 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h4 661 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h3 661 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h2 669 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h3 669 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h4 673 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h2 673 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h2 679 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h3 679 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h4 687 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h3 687 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact h1 691 p q n false (by decide) hp hq hlt hmod8 h4p h4q hL
    · exact h4 691 p q n true (by decide) hp hq hlt hmod8 h4p h4q hM

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1

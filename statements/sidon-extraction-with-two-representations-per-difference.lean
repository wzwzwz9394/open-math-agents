import Mathlib

namespace OMA.S_sidon_extraction_with_two_representations_per_difference

def AtMostTwo (A : Finset ℤ) : Prop :=
  ∀ d : ℤ, 0 < d → ((A ×ˢ A).filter fun p => p.1 - p.2 = d).card ≤ 2

def IsSidon (S : Finset ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d

/-- 对任意满足差值重数限制的整数集，提取大小至少为 |A|^(2/3) / 6 的 Sidon 子集。 -/
theorem main :
    ∀ A : Finset ℤ, AtMostTwo A →
      ∃ S : Finset ℤ, S ⊆ A ∧ IsSidon S ∧ A.card ^ 2 ≤ 216 * S.card ^ 3 := by sorry

end OMA.S_sidon_extraction_with_two_representations_per_difference

import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1

private theorem branch_dvd {m p q c : ℕ} {e : ℤ}
    (hm : m % 2 = 1) (he : e = -1 ∨ e = 1)
    (hB : (p * q : ℤ) * c =
      (2 : ℤ) ^ m + e * (2 : ℤ) ^ ((m + 1) / 2) + 1) :
    p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨
    p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1 := by
  rcases he with rfl | rfl
  · left
    refine ⟨c, ?_⟩
    have hpow : (2 : ℕ) ^ ((m + 1) / 2) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    have h : ((2 ^ m - 2 ^ ((m + 1) / 2) + 1 : ℕ) : ℤ) = (p * q : ℤ) * c := by
      push_cast [Nat.cast_sub hpow]
      simpa [sub_eq_add_neg] using hB.symm
    exact_mod_cast h
  · right
    refine ⟨c, ?_⟩
    have h : ((2 ^ m + 2 ^ ((m + 1) / 2) + 1 : ℕ) : ℤ) = (p * q : ℤ) * c := by
      push_cast
      simpa using hB.symm
    exact_mod_cast h

private def branch (m : ℕ) (plus : Bool) : ℕ :=
  if plus then 2 ^ m + 2 ^ ((m + 1) / 2) + 1 else 2 ^ m - 2 ^ ((m + 1) / 2) + 1

private def Covers (group : List (ℕ × Bool)) : Prop := ∀ (m p q n : ℕ) (plus : Bool),
  (m, plus) ∈ group → p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 → p * q ∣ branch m plus → p * q ≠ 4 + n ^ 2

private def badPrimes : List ℕ := [5, 11, 17, 41, 59, 113, 257, 263, 761, 773, 797]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem valid_block_761 : ∀ k : Fin 40,
    let m := k.val + 761
    m % 2 = 1 → ¬ 9 ∣ m → (∀ r ∈ badPrimes, ¬ r ∣ m) →
    m ∈ [763, 769, 777, 787, 793] := by
  decide +kernel

private theorem valid_m_mem (m : ℕ) (hlo : 760 < m)
    (hhi : m ≤ 800) (hodd : m % 2 = 1) (h9 : ¬ 9 ∣ m)
    (hbad : ∀ r ∈ badPrimes, ¬ r ∣ m) :
    m ∈ [763, 769, 777, 787, 793] := by
  have hmEq : m - 761 + 761 = m := by omega
  have hmem := valid_block_761 ⟨m - 761, by omega⟩
  change (m - 761 + 761) % 2 = 1 → ¬ 9 ∣ m - 761 + 761 →
    (∀ r ∈ badPrimes, ¬ r ∣ m - 761 + 761) →
    m - 761 + 761 ∈ [763, 769, 777, 787, 793] at hmem
  rw [hmEq] at hmem
  specialize hmem hodd h9 hbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide

def H1 : Prop := Covers [(763, false), (763, true), (769, false), (769, true), (777, false)]
def H2 : Prop := Covers [(777, true), (787, false), (787, true), (793, false), (793, true)]

def H3 : Prop := ∀ m p q n c : ℕ, ∀ e s d : ℤ,
  n % 2 = 1 → m % 2 = 1 → ¬ 9 ∣ m →
  (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) → 800 < m →
  p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  (e = -1 ∨ e = 1) → (s = 1 ∨ s = -1) →
  0 < d → d % 2 = 1 → (m.Prime → 39 ≤ d) →
  (p * q : ℤ) * c = (2 : ℤ) ^ m + e * (2 : ℤ) ^ ((m + 1) / 2) + 1 →
  (p * q : ℤ) * d = 2 * (2 : ℤ) ^ ((m + 1) / 2) + e * (s * n + 2) →
  (p * q : ℤ) ∣ (2 : ℤ) ^ (m + 1) - s * n →
  12 * (m : ℤ) ^ 2 * d ^ 2 ≤ c →
  c % 8 = 5 → ¬ 25 ∣ c →
  (∀ r : ℕ, r.Prime → r ∣ c →
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) →
  (∀ r : ℕ, r.Prime → r ∣ m →
    let sign : ℤ := if r % 8 = 1 ∨ r % 8 = 7 then 1 else -1
    let A := 2 * sign * (2 : ℤ) ^ ((m / r + 1) / 2)
    (r : ℤ) ∣ (d - 2 * e - A) ^ 2 + 3) →
  p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → H3 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 m p q n c e s d hn hm hm9 hmr hlo hp hq hpq hmod hmp hmq
    he hs hd hdodd hsmall hB hquot halign hlarge hc8 hc25 hcprime hcong
  by_cases hhi : m ≤ 800
  · have hbranch := branch_dvd hm he hB
    have hnbad : ∀ r ∈ badPrimes, ¬ r ∣ m := by
      intro r hr hrm
      obtain ⟨hrp, hr3, hrmod⟩ := badPrimes_prop r hr
      rcases hmr r hrp hrm with h | h
      · exact hr3 h
      · exact hrmod h
    have hmem := valid_m_mem m hlo hhi hm hm9 hnbad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · rcases hbranch with hL | hM
      · exact h1 763 p q n false (by decide) hp hq hpq hmod hmp hmq hL
      · exact h1 763 p q n true (by decide) hp hq hpq hmod hmp hmq hM
    · rcases hbranch with hL | hM
      · exact h1 769 p q n false (by decide) hp hq hpq hmod hmp hmq hL
      · exact h1 769 p q n true (by decide) hp hq hpq hmod hmp hmq hM
    · rcases hbranch with hL | hM
      · exact h1 777 p q n false (by decide) hp hq hpq hmod hmp hmq hL
      · exact h2 777 p q n true (by decide) hp hq hpq hmod hmp hmq hM
    · rcases hbranch with hL | hM
      · exact h2 787 p q n false (by decide) hp hq hpq hmod hmp hmq hL
      · exact h2 787 p q n true (by decide) hp hq hpq hmod hmp hmq hM
    · rcases hbranch with hL | hM
      · exact h2 793 p q n false (by decide) hp hq hpq hmod hmp hmq hL
      · exact h2 793 p q n true (by decide) hp hq hpq hmod hmp hmq hM
  · exact h3 m p q n c e s d hn hm hm9 hmr (by omega) hp hq hpq hmod hmp hmq
      he hs hd hdodd hsmall hB hquot halign hlarge hc8 hc25 hcprime hcong

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1

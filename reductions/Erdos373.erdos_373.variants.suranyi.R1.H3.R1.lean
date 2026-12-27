import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R1

-- Credit: @PythonProgrammer77

/-! In a block of k consecutive positive integers, one can remove factors
with product exactly (k−1)! so that what remains is pairwise coprime.
For the equation b! = (a+1)⋯(a+k), this separates two ordered
factorizations of known integers, eliminating the free starting point a.
The divisibility underlying the decomposition is classical (Farhi,
J. Number Theory 125 (2007), 393–411). -/

namespace OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H3_R1

open Finset

/-- A decomposition of any consecutive positive block into pairwise
coprime factors and complementary factors of prescribed total product. -/
def H1 : Prop := ∀ a k : ℕ, 0 < a → 0 < k → ∃ d u : ℕ → ℕ,
    (∀ i < k, d i * u i = a+i) ∧
    (∀ i < k, ∀ j < k, i ≠ j → (d i).Coprime (d j)) ∧
    (∏ i ∈ range k, u i) = (k-1).factorial ∧
    (∏ i ∈ range k, d i) = a.ascFactorial k / (k-1).factorial

/-- For each b,k this is a finite problem on factorizations of
b!/(k−1)! and (k−1)!. The first is restricted to coprime blocks. -/
def H2 : Prop := ∀ b k : ℕ, 32 < b → 4 ≤ k → k+2 ≤ b →
    ∀ d u : ℕ → ℕ, (∀ i < k, ∀ j < k, i ≠ j → (d i).Coprime (d j)) →
    (∏ i ∈ range k, d i) = b.factorial/(k-1).factorial →
    (∏ i ∈ range k, u i) = (k-1).factorial →
    (∀ i, i+1 < k → d (i+1)*u (i+1) = d i*u i+1) → d 0*u 0 ≤ b

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_suranyi_R1.H3 := by
  intro decomp obstruction a b k hb hba hk hkb _ he
  obtain ⟨d,u,hterm,hcop,hsmall,hlarge⟩ := decomp (a+1) k (by omega) (by omega)
  rw [he] at hlarge
  have h := obstruction b k hb hk hkb d u hcop hlarge hsmall (by
    intro i hi
    rw [hterm _ hi, hterm i (by omega)]
    omega)
  rw [hterm 0 (by omega)] at h
  omega

end OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H3_R1

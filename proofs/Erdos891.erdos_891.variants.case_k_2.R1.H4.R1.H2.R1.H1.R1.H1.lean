import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H2_R1_H1_R1

/-!
# The exponent class seven modulo twelve

For M = 2·3^b the offset M+1 belongs to all three windows. In this
class it is divisible by both 5 and 7. If it has no further prime
factor, a test modulo 9·29·43 forces 7 ∣ b. This excludes all prime
exponents b > 7, without the additional prime-power hypotheses.
-/

namespace SixWindow891

open Finset
open scoped ArithmeticFunction.omega
open OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1

/- Test the residues for the six possible classes 19,31,...,79 modulo 84.
The powers of 5 and 7 both have period 42 modulo 9·29·43. -/
set_option maxHeartbeats 1000000 in
lemma residue_table : ∀ r < 42, ∀ s < 42,
    let n := 5^r * 7^s % 11223
    n ≠ 3952 ∧ n ≠ 1099 ∧ n ≠ 4780 ∧ n ≠ 2863 ∧ n ≠ 9514 ∧ n ≠ 7093 := by
  decide +kernel

lemma reduction (b : ℕ) (h : 2 ≤ b) :
    3 ^ b % 11223 = 3 ^ ((b-2) % 84 + 2) % 11223 := by
  have aux (n : ℕ) : 3^(n+2)%11223 = (3^n%1247)*9 := by
    rw [pow_add, show (11223:ℕ) = 1247*9 by decide, show (3:ℕ)^2 = 9 by decide,
      Nat.mul_mod_mul_right]
  conv_lhs => rw [← Nat.sub_add_cancel h]
  rw [aux,aux,pow_mod_period 3 (k:=84) (m:=1247) (by decide) (by decide)]

lemma no_two_factors (b : ℕ) (hb : 7 < b) (hp : b.Prime) (hc : b%12=7)
    (r s : ℕ) : 2 * 3^b + 1 ≠ 5^r * 7^s := by
  have hn : ¬ 7 ∣ b := fun h => by
    rcases (Nat.dvd_prime hp).mp h with he|he <;> omega
  have hi : (b-2)%84 = 17 ∨ (b-2)%84 = 29 ∨ (b-2)%84 = 41 ∨
      (b-2)%84 = 53 ∨ (b-2)%84 = 65 ∨ (b-2)%84 = 77 := by omega
  intro he
  have hmod := congrArg (fun n : ℕ => n%11223) he
  change (2*3^b+1)%11223 = 5^r * 7^s %11223 at hmod
  rw [Nat.add_mod, Nat.mul_mod, reduction b (by omega), Nat.mul_mod (5^r),
    pow_mod_period 5 (k:=42) (m:=11223) (by decide) (by decide),
    pow_mod_period 7 (k:=42) (m:=11223) (by decide) (by decide),
    ←Nat.mul_mod (5^(r%42))] at hmod
  have ht := residue_table (r%42) (Nat.mod_lt _ (by decide))
    (s%42) (Nat.mod_lt _ (by decide))
  rw [←hmod] at ht
  rcases hi with h|h|h|h|h|h <;> rw [h] at ht <;> exact (by revert ht;decide)

lemma window (b : ℕ) (hb : 7 < b) (hp : b.Prime) (hc : b%12=7) :
    3 ≤ ω (2 * 3^b + 1) := by
  let n := 2 * 3^b + 1
  have h0 : n ≠ 0 := by dsimp [n];omega
  have h5 : 5 ∣ n := by
    apply Nat.dvd_of_mod_eq_zero
    rw [show n = 2*3^b+1 from rfl,Nat.add_mod,Nat.mul_mod,
      pow_mod_period 3 (k:=12) (m:=5) (by decide) (by decide),hc]
    decide
  have h7 : 7 ∣ n := by
    apply Nat.dvd_of_mod_eq_zero
    rw [show n = 2*3^b+1 from rfl,Nat.add_mod,Nat.mul_mod,
      pow_mod_period 3 (k:=12) (m:=7) (by decide) (by decide),hc]
    decide
  change 3 ≤ ω n
  by_contra h
  have eq : n.primeFactors = {5,7} := by
    ext p
    simp only [Nat.mem_primeFactors,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hpp,hd,_⟩
      by_contra! hn
      exact h (three_le_omega h0 (by decide : Nat.Prime 5) (by decide : Nat.Prime 7)
        hpp (by decide) hn.1.symm hn.2.symm h5 h7 hd)
    · rintro (rfl|rfl)
      · exact ⟨by decide,h5,h0⟩
      · exact ⟨by decide,h7,h0⟩
  have fac := Nat.prod_primeFactors_pow_factorization h0
  rw [eq,prod_insert (by decide),prod_singleton] at fac
  exact no_two_factors b hb hp hc _ _ fac

end SixWindow891

open Finset Filter in
theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  filter_upwards [eventually_ge_atTop 4375] with M hM
  intro b _ h hp hc _ _ i hi
  have hb : 7 < b := by
    by_contra! hl
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hl
    omega
  exact ⟨M+1,mem_Ico.mpr ⟨by omega,by omega⟩,by rw [h]; exact SixWindow891.window b hb hp hc⟩

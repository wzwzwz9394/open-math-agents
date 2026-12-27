import OMAStatements.S_wp_erdos_mollin_walsh_conjecture

/-!
# Unconditional Mod-4 Elimination (`n ≡ 3 [MOD 4]`) and Mod-8 Split for Erdős–Mollin–Walsh (`R2`)

Unconditionally proves that any number `m ≡ 2 (mod 4)` cannot be `Powerful` (since `2 ∣ m` while
`¬ 4 ∣ m`), eliminating `n % 4 ∈ {0, 1, 2}` and forcing `n % 4 = 3` for any triple of consecutive
powerful numbers. Splits remaining `n % 4 = 3` into `n % 8 = 3` (`H1`) and `n % 8 = 7` (`H2`).
-/

open OMA.S_wp_erdos_mollin_walsh_conjecture

namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R2

private lemma not_powerful_of_mod_four_eq_two {m : ℕ} (hm : m % 4 = 2) : ¬ Powerful m := by
  intro hpow
  have h2mem : 2 ∈ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, by omega, by omega⟩
  have h4dvd : 2 ^ 2 ∣ m := hpow 2 h2mem
  omega

/-- No triple of consecutive powerful numbers starts at `n ≡ 3 (mod 8)`. -/
def H1 : Prop :=
  ¬ ∃ n : ℕ, n % 8 = 3 ∧ Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)

/-- No triple of consecutive powerful numbers starts at `n ≡ 7 (mod 8)`. -/
def H2 : Prop :=
  ¬ ∃ n : ℕ, n % 8 = 7 ∧ Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)

theorem main : H1 → H2 → type_of% @OMA.S_wp_erdos_mollin_walsh_conjecture.main := by
  rintro h1 h2 ⟨n, hp0, hp1, hp2⟩
  have h0 : n % 4 ≠ 2 := fun h => not_powerful_of_mod_four_eq_two h hp0
  have h1m : (n + 1) % 4 ≠ 2 := fun h => not_powerful_of_mod_four_eq_two h hp1
  have h2m : (n + 2) % 4 ≠ 2 := fun h => not_powerful_of_mod_four_eq_two h hp2
  have hmod8 : n % 8 = 3 ∨ n % 8 = 7 := by omega
  rcases hmod8 with h3 | h7
  · exact h1 ⟨n, h3, hp0, hp1, hp2⟩
  · exact h2 ⟨n, h7, hp0, hp1, hp2⟩

end OMA.R_wp_erdos_mollin_walsh_conjecture_R2

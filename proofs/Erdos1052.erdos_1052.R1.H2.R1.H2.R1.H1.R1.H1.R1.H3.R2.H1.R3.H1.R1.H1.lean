import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R3_H1_R1

-- Credit: @damred
-- The parent brief notes a residue obstruction for 16 ∣ a. The three
-- odd periods below exclude every exponent for the listed primes ≥ 128.
/- The two modular identities test an odd period directly. Raising a
putative equality 2^a ≡ -1 to this power gives incompatible residues. -/
private theorem impossibleBinary {p k a : Nat} (hp : 1 < p)
    (period : 2 ^ k % p = 1) (neg : (p - 1) ^ k % p ≠ 1)
    (h : p ∣ 2 ^ a + 1) : False := by
  have hm : 2 ^ a % p = p - 1 := by
    have hz := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod, Nat.mod_eq_of_lt hp] at hz
    have lt := Nat.mod_lt (2 ^ a) (by omega : 0 < p)
    have ge : p ≤ 2 ^ a % p + 1 := by
      apply Nat.le_of_not_lt
      intro hlt
      rw [Nat.mod_eq_of_lt hlt] at hz
      omega
    omega
  apply neg
  rw [← hm, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm a k, Nat.pow_mul,
      Nat.pow_mod (2 ^ k) a, period, Nat.one_pow, Nat.mod_eq_of_lt hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem noSmallBinarySupplier {r a : Nat} (hr : 128 ≤ r)
    (small : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨
      r = 223 ∨ r = 991 ∨ r = 1783) (hd : r ∣ 2 ^ a + 1) : False := by
  have candidates : r = 223 ∨ r = 991 ∨ r = 1783 := by omega
  rcases candidates with h | h | h <;> subst r
  · exact impossibleBinary (p := 223) (k := 37) (by decide) (by decide +kernel) (by decide +kernel) hd
  · exact impossibleBinary (p := 991) (k := 495) (by decide) (by decide +kernel) (by decide +kernel) hd
  · exact impossibleBinary (p := 1783) (k := 891) (by decide) (by decide +kernel) (by decide +kernel) hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R3_H1_R1.H1 := by
  intro r hr _
  refine ⟨0, ?_⟩
  intro n _unitary _nonsq S hS hlo _prod _four _three _five _seven _nineteen
    _ext _sixteen _res _thirtyOne small _p223 _p991 _p1783 _age _lower _size hrS hd
  have hp := (hS r).mp hrS
  have hrsq : r ∣ r ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.dvd_mul_right r r
  have hrn : r ∣ n := Nat.dvd_trans hrsq hp.2.2
  have hlt : r < 1899 := Nat.lt_of_le_of_lt hr (by decide : 300 < 1899)
  exact (noSmallBinarySupplier (hlo r hrS).1 (small r hp.1 hrn hlt) hd).elim

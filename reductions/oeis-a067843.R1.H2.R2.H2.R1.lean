import OMAReductions.R_oeis_a067843_R1_H2_R2

-- Reduction oeis-a067843.R1.H2.R2.H2.R1 of step oeis-a067843.R1.H2.R2.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a067843_R1_H2_R2_H2_R1

/-!
For m = 2q^b−3 with b even, the balance equation forces φ(m) to be
an odd multiple of q+1. Charge each support prime p the cost
min(5, v₂(p−1)). The total cost bounds v₂(q+1) from below.
Compare (p−1)/p with ((D−1)/D)^cost. This weighted Euler comparison
and the ordinary one give v₂(q+1) ≥ 304 and at least 185 support primes.

When 5 divides m, b is 2 modulo 4. In the noncubic case, six pivots
19,29,53,67,73,97 cannot divide both m and φ(m). Split at the first
missing pivot and exclude neighbors of all the preceding ones.
Other branches give stronger bounds directly from their residues.

Modulo (q+1)^2 the balance fixes both low digits of φ(m) in base q+1.
Only a quotient comparison remains, split by the classes of q and by 5.
The Euler and tangent comparisons build on @para1lel (#268401).
-/

open Finset

/-- Base 1 modulo 3. Only two residue classes of prime factors remain. -/
def H1 : Prop := ∀ q b : ℕ, q.Prime → q%4=3 → 7 ≤ q → q%3=1 → Even b → 2 ≤ b →
    let m := 2*q^b-3
    let k := m.primeFactors.card
    16383 < k → 2^k ∣ q+1 → 2^304 ∣ q+1 → b ≤ 2^(k-16378) → 2^16378*b ≤ q+1 →
    (∀ p ∈ m.primeFactors, p%24=5 ∨ p%24=23) →
    q+1 ∣ m.totient → padicValNat 2 (q+1) = padicValNat 2 m.totient →
    (m.totient/(q+1))%(q+1) + 2*b = q+2 →
    m.totient / (q+1)^2 ≠ ((q-1)*q^(b-1)-2) / (q+1)^2

/-- Base 2 modulo 3 with 5 absent from the support. -/
def H2 : Prop := ∀ q b : ℕ, q.Prime → q%4=3 → 7 ≤ q → q%3=2 → Even b → 2 ≤ b →
    let m := 2*q^b-3
    let k := m.primeFactors.card
    5 ∉ m.primeFactors →
    5829 < k → 2^k ∣ q+1 → 2^304 ∣ q+1 → b ≤ 2^(k-5824) → 2^5824*b ≤ q+1 →
    (∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ)) →
    q+1 ∣ m.totient → padicValNat 2 (q+1) = padicValNat 2 m.totient →
    (m.totient/(q+1))%(q+1) + 2*b = q+2 →
    m.totient / (q+1)^2 ≠ ((q-1)*q^(b-1)-2) / (q+1)^2

/-- Base 2 modulo 3 with 5 present and q equal to 3 modulo 5. -/
def H3 : Prop := ∀ q b : ℕ, q.Prime → q%4=3 → 7 ≤ q → q%3=2 → Even b → 2 ≤ b →
    let m := 2*q^b-3
    let k := m.primeFactors.card
    5 ∈ m.primeFactors → q%5=3 → b%4=2 → ¬ 25 ∣ m →
    (∀ p ∈ m.primeFactors, p%5 ≠ 1) →
    395 < k → 2^k ∣ q+1 → 2^304 ∣ q+1 → b ≤ 2^(k-390) → 2^390*b ≤ q+1 →
    (∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ)) →
    q+1 ∣ m.totient → padicValNat 2 (q+1) = padicValNat 2 m.totient →
    (m.totient/(q+1))%(q+1) + 2*b = q+2 →
    m.totient / (q+1)^2 ≠ ((q-1)*q^(b-1)-2) / (q+1)^2

/-- Base 2 modulo 3 with 5 present and q equal to 2 modulo 5. -/
def H4 : Prop := ∀ q b : ℕ, q.Prime → q%4=3 → 7 ≤ q → q%3=2 → Even b → 2 ≤ b →
    let m := 2*q^b-3
    let k := m.primeFactors.card
    5 ∈ m.primeFactors → q%5=2 → b%4=2 →
    (3 ∣ b → 330 < k ∧ b ≤ 2^(k-325)) →
    184 < k → 2^k ∣ q+1 → 2^304 ∣ q+1 → b ≤ 2^(k-179) → 2^179*b ≤ q+1 →
    (∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ)) →
    q+1 ∣ m.totient → padicValNat 2 (q+1) = padicValNat 2 m.totient →
    (m.totient/(q+1))%(q+1) + 2*b = q+2 →
    m.totient / (q+1)^2 ≠ ((q-1)*q^(b-1)-2) / (q+1)^2

namespace Lift

-- Adapted from @para1lel's factorization in even_dvd.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268401
theorem odd_factor {q b m : ℕ} (hq : q%4=3) (ha : 2 ≤ b) (hb : Even b)
    (he : m.totient+2=(q-1)*q^(b-1)) :
    ∃ u : ℕ, Odd u ∧ m.totient = (q+1)*u := by
  have odd : Odd (b-1) := by
    rw [Nat.even_iff] at hb
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨t, ht⟩ : q+1 ∣ q^(b-1)+1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow q 1
  have sum : m.totient + (q+1)*(2*t) = (q+1)*q^(b-1) := by
    rw [mul_left_comm (q+1) 2 t, ← ht]
    calc
      _ = (m.totient+2) + 2*q^(b-1) := by ring
      _ = _ := by rw [he, ← add_mul, show q-1+2 = q+1 by omega]
  have div : q+1 ∣ m.totient :=
    (Nat.dvd_add_iff_left (dvd_mul_right (q+1) (2*t))).mpr
      (sum.symm ▸ dvd_mul_right (q+1) (q^(b-1)))
  obtain ⟨u, hu⟩ := div
  refine ⟨u, ?_, hu⟩
  rw [hu, ← mul_add] at sum
  have eq := Nat.mul_left_cancel (Nat.succ_pos q) sum
  have parity : Odd (q^(b-1)) := (Nat.odd_iff.mpr (show q%2=1 by omega)).pow
  rw [Nat.odd_iff] at parity ⊢
  omega

theorem exact_power {q b m : ℕ} (hq : q%4=3) (ha : 2 ≤ b) (hb : Even b)
    (he : m.totient+2=(q-1)*q^(b-1)) :
    padicValNat 2 (q+1) = padicValNat 2 m.totient ∧ q+1 ∣ m.totient := by
  obtain ⟨u, odd, hu⟩ := odd_factor hq ha hb he
  refine ⟨?_, ⟨u, hu⟩⟩
  rw [Nat.odd_iff] at odd
  rw [hu, padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ u), add_zero]

theorem transfer {q b m s : ℕ} (hq : q%4=3) (ha : 2 ≤ b) (hb : Even b)
    (he : m.totient+2=(q-1)*q^(b-1)) (h : 2^s ∣ m.totient) : 2^s ∣ q+1 := by
  obtain ⟨u, odd, hu⟩ := odd_factor hq ha hb he
  rw [hu] at h
  exact (odd.coprime_two_left.pow_left s).dvd_of_dvd_mul_right h

end Lift

namespace Budget

theorem base {q k N : ℕ} (h : N < k) (v : 2^k ∣ q+1) : 2^(18*N) ≤ q^18 := by
  have lt : 2^N < 2^k := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  have le := Nat.le_of_dvd (Nat.succ_pos q) v
  rw [mul_comm 18 N, pow_mul]
  exact Nat.pow_le_pow_left (by omega) 18

theorem tighten {q b k N : ℕ} (hN : 184 ≤ N) (h : N < k) (v : 2^k ∣ q+1)
    (bound : b ≤ 2+19*2^(k-N)) : b ≤ 2^(k-(N-5)) ∧ 2^(N-5)*b ≤ q+1 := by
  have upper : b ≤ 2^(k-(N-5)) := by
    rw [show k-(N-5) = k-N+5 by omega, pow_add, show (2:ℕ)^5 = 32 by decide]
    have := Nat.one_le_pow (k-N) 2 (by decide)
    omega
  refine ⟨upper, (Nat.mul_le_mul_left _ upper).trans ?_⟩
  rw [← pow_add, Nat.add_sub_of_le (by omega : N-5 ≤ k)]
  exact Nat.le_of_dvd (Nat.succ_pos q) v

end Budget

namespace Cost

theorem power {m : ℕ} (hm : 0 < m) (c : ℕ → ℕ)
    (cost : ∀ p ∈ m.primeFactors, 2^(c p) ∣ p-1) :
    2^(∑ p ∈ m.primeFactors, c p) ∣ m.totient := by
  rw [← prod_pow_eq_pow_sum, Nat.totient_eq_prod_factorization hm.ne',
    Finsupp.prod, Nat.support_factorization]
  exact prod_dvd_prod_of_dvd _ _ fun p hp => dvd_mul_of_dvd_right (cost p hp) _

theorem capped {m : ℕ}
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (p : ℕ) (hp : p ∈ m.primeFactors) :
    2^(if p%32=1 then 5 else if p%16=1 then 4 else if p%8=1 then 3
      else if p%4=1 then 2 else 1) ∣ p-1 := by
  have cls := res p hp
  simp only [mem_insert, mem_singleton] at cls
  split_ifs <;> norm_num <;> omega

end Cost

namespace Wheel
open Finset

theorem correct {D : ℕ} (hD : D%24=0) :
    let l := (List.range (D/6)).map (fun i =>
      24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))
    l.Nodup ∧ (∀ p ∈ l, p < D) ∧
      (∀ p : ℕ, p < D → p%24 ∈ ({1,5,19,23} : Finset ℕ) → p ∈ l) := by
  intro l
  let f (i : ℕ) :=
    24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23)
  have inj : Function.Injective f := by
    intro i j eq
    unfold f at eq
    split_ifs at eq <;> omega
  refine ⟨List.nodup_range.map inj, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hi
    split_ifs <;> omega
  · intro p lt cls
    simp only [mem_insert, mem_singleton] at cls
    apply List.mem_map.mpr
    rcases cls with h | h | h | h
    · exact ⟨4*(p/24), List.mem_range.mpr (by omega), by split_ifs <;> omega⟩
    · exact ⟨4*(p/24)+1, List.mem_range.mpr (by omega), by split_ifs <;> omega⟩
    · exact ⟨4*(p/24)+2, List.mem_range.mpr (by omega), by split_ifs <;> omega⟩
    · exact ⟨4*(p/24)+3, List.mem_range.mpr (by omega), by split_ifs <;> omega⟩

end Wheel

namespace Compare

theorem relative {q D c : ℕ} (hq : 1 < q) (hD : 1 < D) :
    ((q-1)*D^c ≤ q*(D-1)^c) ↔ (1 - (q : ℚ)⁻¹ ≤ (1 - (D : ℚ)⁻¹)^c) := by
  have frac (a : ℕ) (ha : 1 < a) : 1 - (a : ℚ)⁻¹ = ((a-1 : ℕ) : ℚ) / a := by
    rw [Nat.cast_sub ha.le, Nat.cast_one, sub_div, div_self (by positivity), one_div]
  rw [frac q hq, frac D hD, div_pow, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm (((D-1 : ℕ) : ℚ)^c)]
  norm_cast

theorem large {q D c : ℕ} (hq : D ≤ q) (hD : 1 < D) (hc : 1 ≤ c) :
    (1 - (D : ℚ)⁻¹)^c ≤ 1 - (q : ℚ)⁻¹ := by
  have h : (D : ℚ)⁻¹ ≤ 1 := by
    simpa using inv_anti₀ (by norm_num : (0 : ℚ) < 1) (by exact_mod_cast hD.le : (1 : ℚ) ≤ D)
  refine (pow_le_of_le_one (sub_nonneg.mpr h) (sub_le_self _ (by positivity))
    (by omega : c ≠ 0)).trans ?_
  exact sub_le_sub_left (inv_anti₀ (by positivity) (by exact_mod_cast hq)) 1

end Compare

namespace Cube

theorem absent {q b m : ℕ} (hb : 3 ∣ b) (hm : m+3=2*q^b)
    {p : ℕ} (hp : p ∈ m.primeFactors) : p ≠ 43 ∧ p ≠ 67 ∧ p ≠ 73 ∧ p ≠ 139 ∧ p ≠ 163 := by
  obtain ⟨i, rfl⟩ := hb
  rw [mul_comm 3 i, pow_mul] at hm
  have pos := (Nat.prime_of_mem_primeFactors hp).pos
  have congr : 2 * (q^i % p)^3 ≡ 3 [MOD p] := by
    calc
      _ ≡ 2 * (q^i)^3 [MOD p] := ((Nat.mod_modEq _ _).pow _).mul_left _
      _ = m+3 := hm.symm
      _ ≡ 3 [MOD p] := by
        simpa only [zero_add] using (Nat.dvd_of_mem_primeFactors hp).modEq_zero_nat.add_right 3
  have witness : ¬ ∀ a : Fin p, ¬ 2 * a.val^3 ≡ 3 [MOD p] :=
    fun h => h ⟨q^i % p, Nat.mod_lt _ pos⟩ congr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact witness (by decide +kernel)

theorem narrow {q b m : ℕ} (hq : q%3=1) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ)) :
    ∀ p ∈ m.primeFactors, p%24=5 ∨ p%24=23 := by
  have three : 3 ∣ m.totient+2 := by
    rw [he]
    exact dvd_mul_of_dvd_left (by omega : 3 ∣ q-1) _
  intro p hp
  have tot := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)] at tot
  have not_three : ¬ 3 ∣ p-1 := by
    intro h
    have := h.trans tot
    omega
  have cls := res p hp
  simp only [mem_insert, mem_singleton] at cls
  omega

end Cube

namespace Five

theorem force {q b m : ℕ} (ha : 2 ≤ b) (hb : Even b) (hm : m+3=2*q^b)
    (hf : 5 ∈ m.primeFactors) : b%4=2 ∧ (q%5=2 ∨ q%5=3) := by
  have val : q^b%5=4 := by
    have d := Nat.dvd_of_mem_primeFactors hf
    omega
  have nz : q%5 ≠ 0 := by
    intro hz
    rw [Nat.pow_mod q b 5, hz, zero_pow (by omega : b ≠ 0)] at val
    omega
  have cyc : q^4 ≡ 1 [MOD 5] := by
    have t : ∀ a : Fin 5, a.val ≠ 0 → a.val^4%5=1%5 := by decide
    change q^4%5=1%5
    rw [Nat.pow_mod]
    exact t ⟨q%5, Nat.mod_lt _ (by decide)⟩ nz
  have reduce : q^b%5 = q^(b%4)%5 := by
    have h := (cyc.pow (b/4)).mul_right (q^(b%4))
    rw [← pow_mul, ← pow_add, one_pow, one_mul, Nat.div_add_mod] at h
    exact h
  have eq : (q%5)^(b%4)%5=4 := by
    rw [← Nat.pow_mod]
    exact reduce.symm.trans val
  have even : b%4%2=0 := by
    obtain ⟨i,hi⟩ := hb
    omega
  have table : ∀ a : Fin 5, ∀ e : Fin 4, e.val%2=0 →
      a.val^e.val%5=4 → e.val=2 ∧ (a.val=2 ∨ a.val=3) := by decide
  exact table ⟨q%5, Nat.mod_lt _ (by decide)⟩ ⟨b%4, Nat.mod_lt _ (by decide)⟩ even eq

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268401
-- Credit to @joce and @para1lel for the observation gcd(m, φ(m)) ∣ q+3.
theorem avoid {q b m : ℕ} (ha : 2 ≤ b) (hm : m+3=2*q^b)
    (he : m.totient+2=(q-1)*q^(b-1)) (hf : 5 ∈ m.primeFactors)
    (hq : q%5=3) : (¬ 25 ∣ m) ∧ (∀ p ∈ m.primeFactors, p%5 ≠ 1) := by
  have shift : q^b = q*q^(b-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have split : (q-1)*q^(b-1) + q^(b-1) = q^b := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ q), ← shift]
  rw [← he] at split
  have diff : m = 2*m.totient + (2*q^(b-1)+1) := by omega
  have nd : ¬ 5 ∣ m.totient := by
    intro h
    have d := Nat.dvd_of_mem_primeFactors hf
    have d1 : 5 ∣ 2*q^(b-1)+1 := by omega
    have d2 : 5 ∣ q*(2*q^(b-1)+1) := dvd_mul_of_dvd_right d1 q
    have eq : q*(2*q^(b-1)+1) = m+3+q := by rw [hm,shift]; ring
    rw [eq] at d2
    omega
  constructor
  · intro h25
    have dt : 5 ∣ Nat.totient 25 := by
      rw [show (25:ℕ) = 5^(1+1:ℕ) by decide, Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
      decide
    exact nd (dt.trans (Nat.totient_dvd_of_dvd h25))
  · intro p hp hmod
    have dt := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)] at dt
    exact nd ((show 5 ∣ p-1 by omega).trans dt)

end Five

namespace Conflict

private theorem obstruction {p b : ℕ} (hb : b%4=2) (hc : ¬ 3 ∣ b)
    (hp : p ∈ ({19,29,53,67,73,97} : Finset ℕ)) : ¬ (2*3^b ≡ 3 [MOD p]) := by
  have table : ∀ t ∈ ({19,29,53,67,73,97} : Finset ℕ), 1 < t ∧
      3^(t-1) % t = 1 % t ∧ ∀ i ∈ range (t-1), (3 ∣ t-1 → i%3 ≠ 0) →
      (4 ∣ t-1 → i%4 = 2) → (2*3^i)%t ≠ 3%t := by decide +kernel
  obtain ⟨pos, period, reject⟩ := table p hp
  have per : 3^(p-1) ≡ 1 [MOD p] := period
  have reduce : 3^b ≡ 3^(b%(p-1)) [MOD p] := by
    calc
      3^b = 3^(b%(p-1))*(3^(p-1))^(b/(p-1)) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 3^(b%(p-1))*1^(b/(p-1)) [MOD p] := (per.pow _).mul_left _
      _ = _ := by simp
  intro eq
  apply reject (b%(p-1)) (mem_range.mpr (Nat.mod_lt _ (by omega)))
  · intro dv
    rw [Nat.mod_mod_of_dvd _ dv]
    exact mt Nat.dvd_of_mod_eq_zero hc
  · intro dv
    rw [Nat.mod_mod_of_dvd _ dv, hb]
  · exact (reduce.symm.mul_left 2).trans eq

-- The shared-divisor observation q ≡ −3 is due to @joce and @para1lel.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268401
theorem forbid {q b m : ℕ} (ha : 2 ≤ b) (hb : b%4=2) (hc : ¬ 3 ∣ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    {p : ℕ} (hp : p ∈ ({19,29,53,67,73,97} : Finset ℕ)) (hf : p ∈ m.primeFactors) :
    ∀ r ∈ m.primeFactors, r%p ≠ 1 := by
  intro r hr eq
  have prime := Nat.prime_of_mem_primeFactors hr
  have pred : p ∣ r-1 := by
    have e : 1 ≡ r [MOD p] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.prime_of_mem_primeFactors hf).one_lt, eq]
    exact (Nat.modEq_iff_dvd' prime.one_le).mp e
  have tot := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hr)
  rw [Nat.totient_prime prime] at tot
  have zm := (ZMod.natCast_eq_zero_iff m p).mpr (Nat.dvd_of_mem_primeFactors hf)
  have zf := (ZMod.natCast_eq_zero_iff m.totient p).mpr (pred.trans tot)
  have ge : 1 ≤ q := by
    by_contra! h
    rw [show q = 0 by omega] at he
    simp at he
  have e := congrArg (fun x : ℕ => (x : ZMod p)) hm
  have f := congrArg (fun x : ℕ => (x : ZMod p)) he
  push_cast [Nat.cast_sub ge] at e f
  rw [zm, zero_add] at e
  rw [zf, zero_add] at f
  have neg : (q : ZMod p) = -3 := by
    apply eq_neg_of_add_eq_zero_left
    rw [show b = (b-1)+1 by omega, pow_succ] at e
    linear_combination (1-(q : ZMod p))*e + 2*(q : ZMod p)*f
  have ev : Even b := Nat.even_iff.mpr (by omega)
  rw [neg, ev.neg_pow] at e
  apply obstruction hb hc hp
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  push_cast
  exact e.symm

end Conflict

namespace Sieve
open OMA.R_oeis_a067843_R1_H2_R2
-- Credit: @para1lel, extending the Euler argument of @ordinarybob.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268401
-- Use an integer cost c(p) per prime. The comparison threshold for p
-- is now ((D-1)/D)^c(p), on both sides of the initial segment.
theorem weighted {number slack : ℕ} (D : ℕ) (hD : 1 < D) (initial : Finset ℕ) (positive : 0 < number)
    (c : ℕ → ℕ)
    (small : ∀ p ∈ initial, 1 < p ∧ 1 - (p:ℚ)⁻¹ ≤ (1-(D:ℚ)⁻¹)^c p)
    (outside : ∀ p ∈ number.primeFactors, p ∉ initial → (1-(D:ℚ)⁻¹)^c p ≤ 1 - (p:ℚ)⁻¹)
    (size : (∑ p ∈ number.primeFactors, c p) ≤ (∑ p ∈ initial, c p) + slack)
    (certificate : (∏ divisor ∈ initial, divisor) * D ^ slack <
      2 * (∏ divisor ∈ initial, (divisor - 1)) * (D-1:ℕ) ^ slack) : number < 2 * number.totient := by
  let weight := fun divisor : ℕ => 1 - (divisor : ℚ)⁻¹
  let cutoff : ℚ := weight D
  have hD' : (1:ℚ) < D := by exact_mod_cast hD
  have cutpos : 0 ≤ cutoff := by
    dsimp [cutoff,weight]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hD'.le)
  have cutle : cutoff ≤ 1 := sub_le_self _ (by positivity)
  have cross : (∏ divisor ∈ initial, weight divisor) * (∏ divisor ∈ initial, (divisor : ℚ)) =
      ∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro divisor belongs
    have h := (small divisor belongs).1
    dsimp [weight]; rw [Nat.cast_sub h.le, Nat.cast_one, sub_mul, one_mul,
      inv_mul_cancel₀ (by exact_mod_cast (show divisor ≠ 0 by omega) : (divisor : ℚ) ≠ 0)]
  have converted : (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack <
      2 * (∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ)) * (D-1:ℕ) ^ slack := by
    simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr certificate
  have exactLower : 1 / 2 < (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack := by
    have positiveProd : (0 : ℚ) < ∏ divisor ∈ initial, (divisor : ℚ) := prod_pos fun divisor belongs => by
      exact_mod_cast Nat.zero_lt_of_lt (small divisor belongs).1
    apply (mul_lt_mul_iff_left₀ (show (0 : ℚ) < (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack by positivity)).mp
    have regroup : ((∏ divisor ∈ initial, weight divisor) * cutoff ^ slack) * ((∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack) =
        ((∏ divisor ∈ initial, weight divisor) * ∏ divisor ∈ initial, (divisor : ℚ)) * (cutoff ^ slack * D ^ slack) := by ring
    have hmul : cutoff * D = ((D-1:ℕ):ℚ) := by
      dsimp [cutoff,weight]
      rw [Nat.cast_sub hD.le,Nat.cast_one,sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
    rw [regroup, cross, ← mul_pow, hmul]
    linarith only [converted]
  have mono {first second : ℕ} (above : 0 < first) (ordered : first ≤ second) : weight first ≤ weight second := by
    dsimp [weight]; apply sub_le_sub_left
    simpa [one_div] using one_div_le_one_div_of_le (by exact_mod_cast above : 0 < (first : ℚ))
      (by exact_mod_cast ordered : (first : ℚ) ≤ second)
  have nonneg {divisor : ℕ} (pos : 0 < divisor) : 0 ≤ weight divisor := by
    simpa [weight] using mono (by decide : 0 < 1) pos
  have extraSize : (∑ p ∈ number.primeFactors \ initial, c p) ≤
      (∑ p ∈ initial \ number.primeFactors, c p) + slack := by
    have left := sum_inter_add_sum_sdiff initial number.primeFactors c
    have right := sum_inter_add_sum_sdiff number.primeFactors initial c
    rw [inter_comm] at right
    omega
  have missingBound : (∏ p ∈ initial \ number.primeFactors, weight p) ≤
      cutoff ^ (∑ p ∈ initial \ number.primeFactors, c p) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod
      (fun p h => nonneg (Nat.zero_lt_of_lt (small p (mem_sdiff.mp h).1).1))
      (fun p h => (small p (mem_sdiff.mp h).1).2)
  have lowerDiff : (∏ p ∈ initial \ number.primeFactors, weight p) * cutoff ^ slack ≤
      ∏ p ∈ number.primeFactors \ initial, weight p := calc
    _ ≤ cutoff ^ (∑ p ∈ initial \ number.primeFactors, c p) * cutoff ^ slack :=
      mul_le_mul_of_nonneg_right missingBound (pow_nonneg cutpos slack)
    _ = cutoff ^ ((∑ p ∈ initial \ number.primeFactors, c p) + slack) := by rw [pow_add]
    _ ≤ cutoff ^ (∑ p ∈ number.primeFactors \ initial, c p) :=
      pow_le_pow_of_le_one cutpos cutle extraSize
    _ = ∏ p ∈ number.primeFactors \ initial, cutoff ^ c p := by rw [prod_pow_eq_pow_sum]
    _ ≤ _ := prod_le_prod (fun p _ => pow_nonneg cutpos (c p)) fun p h =>
      outside p (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have lower : (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack ≤ ∏ divisor ∈ number.primeFactors, weight divisor := by
    rw [← prod_inter_mul_prod_sdiff initial number.primeFactors, ← prod_inter_mul_prod_sdiff number.primeFactors initial,
      inter_comm number.primeFactors initial, mul_assoc]
    exact mul_le_mul_of_nonneg_left lowerDiff (prod_nonneg fun divisor mem =>
      nonneg (Nat.pos_of_mem_primeFactors (mem_inter.mp mem).2))
  have product := exactLower.trans_le lower
  have formula := Nat.totient_eq_mul_prod_factors number
  change (number.totient : ℚ) = number * ∏ divisor ∈ number.primeFactors, weight divisor at formula
  have multiplied := mul_lt_mul_of_pos_left product (by exact_mod_cast positive : (0 : ℚ) < number)
  exact_mod_cast (show (number : ℚ) < 2 * number.totient by linarith only [formula, multiplied])

-- Adapted from controlled, @para1lel, with the smaller progression modulo 24.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268401
theorem ladder (p a m L N D C : ℕ) (hp : 7 ≤ p) (ha : 2 ≤ a)
    (hm : m = 2*p^a-3) (he : (p-1)*p^(a-1) = m.totient+2)
    (allowed : ℕ → Bool)
    (hres : ∀ q ∈ m.primeFactors, q ≠ 2 → allowed q = true)
    (hL : 0 < L) (hN : 1 ≤ N) (hD : 1 < D) (B : ℕ)
    (rem : D%24=0) (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (hc : let l := ((List.range (D/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && allowed p)
      let W := 2*(l.map (fun q => q-1)).prod*(D-1)^L
      l.length + L = N ∧ l.prod*D^L < W ∧ W ≤ B)
    (hy : N < m.primeFactors.card → B ≤ p^C) :
    N < m.primeFactors.card ∧ a ≤ 2+(C+1)*2^(m.primeFactors.card-N) := by
  let l := ((List.range (D/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && allowed p)
  obtain ⟨nd,small,complete⟩ := Wheel.correct rem
  have hl : l.Nodup := nd.filter _
  let u := l.toFinset
  let Y := 2*p*(∏ q ∈ u, (q-1))*(D-1)^L
  have hpa := Nat.le_self_pow (show a ≠ 0 by omega) p
  have hcard : u.card + L = N := by dsimp only [u]; rw [List.toFinset_card_of_nodup hl]; exact hc.1
  have hcert : (∏ q ∈ u, q)*D^L < 2*(∏ q ∈ u, (q-1))*(D-1)^L := by
    dsimp only [u]
    rw [List.prod_toFinset _ hl, List.prod_toFinset _ hl,
      show l.map (fun q => q) = l from List.map_id l]
    exact hc.2.1
  have hu (q : ℕ) (hq : q ∈ u) : 1 < q ∧ q ≤ D := by
    obtain ⟨mem,ok⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1,(small q mem).le⟩
  have hout (q : ℕ) (hq : q ∈ m.primeFactors) (ho : q ∉ u) : D ≤ q := by
    by_contra! h
    have hq2 : q ≠ 2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hq; omega
    refine ho (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨complete q h (res q hq), ?_⟩))
    simp [(Nat.prime_of_mem_primeFactors hq).one_lt,hres q hq hq2]
  have hsize : N < m.primeFactors.card := by
    by_contra! h
    rw [← hcard] at h
    have := half_certificate (slack := L) D hD u (show 0 < m by omega) hu hout h hcert
    have hmul := Nat.mul_le_mul_right (p^(a-1)) (Nat.sub_le p 1)
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ a by omega)] at hmul
    omega
  have hY : Y = p * (2*(∏ q ∈ u, (q-1))*(D-1)^L) := by dsimp only [Y]; ring
  have hY1 : 1 < Y := by
    rw [hY]
    have hpos : 0 < 2*(∏ q ∈ u, (q-1))*(D-1)^L := Nat.zero_lt_of_lt hcert
    exact lt_of_lt_of_le (show 1 < p by omega) (Nat.le_mul_of_pos_right p hpos)
  have hY2 : Y ≤ p^(C+1) := by
    rw [hY,pow_succ' p C]
    apply Nat.mul_le_mul_left
    dsimp only [u]
    rw [List.prod_toFinset _ hl]
    exact hc.2.2.trans (hy hsize)
  refine ⟨hsize, exponent_bound p a m N Y (C+1) hp ha hm he hN hY1 hY2 hsize ?_⟩
  intro t ht htN z hz
  exact initial_tangent p z L D t u hp hL hD
    (fun q hq => ⟨(Nat.prime_of_mem_primeFactors (ht hq)).one_lt, hz q hq⟩)
    hu
    (fun q hq => hout q (ht hq)) (htN.trans hcard.symm) hcert



theorem heavy {q b m : ℕ} (hq : q%4=3) (ha : 2 ≤ b) (hb : Even b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (D L : ℕ) (hD : 1 < D) (rem : D%24=0)
    (allowed : ℕ → Bool) (ok : ∀ p ∈ m.primeFactors, allowed p = true)
    (hc : let c := (fun p : ℕ => if p%32=1 then 5 else if p%16=1 then 4 else if p%8=1 then 3 else if p%4=1 then 2 else 1)
          let l := ((List.range (D/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p =>
            decide (1 < p) && allowed p && decide ((p-1)*D^(c p) ≤ p*(D-1)^(c p)))
          (l.map c).sum + L = 303 ∧
            l.prod*D^L < 2*(l.map (fun p => p-1)).prod*(D-1)^L) :
    2^304 ∣ q+1 := by
  let c := (fun p : ℕ => if p%32=1 then 5 else if p%16=1 then 4 else if p%8=1 then 3 else if p%4=1 then 2 else 1)
  let l := ((List.range (D/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p =>
    decide (1 < p) && allowed p && decide ((p-1)*D^(c p) ≤ p*(D-1)^(c p)))
  obtain ⟨nd,_,complete⟩ := Wheel.correct rem
  have hl : l.Nodup := nd.filter _
  have small (p : ℕ) (hp : p ∈ l.toFinset) :
      1 < p ∧ 1 - (p:ℚ)⁻¹ ≤ (1-(D:ℚ)⁻¹)^c p := by
    obtain ⟨_,h⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1,(Compare.relative h.1.1 hD).mp h.2⟩
  have outside (p : ℕ) (hp : p ∈ m.primeFactors) (notmem : p ∉ l.toFinset) :
      (1-(D:ℚ)⁻¹)^c p ≤ 1 - (p:ℚ)⁻¹ := by
    by_cases h : D ≤ p
    · exact Compare.large h hD (by unfold c; split_ifs <;> decide)
    have gt := (Nat.prime_of_mem_primeFactors hp).one_lt
    by_contra! less
    have test := (Compare.relative gt hD).mpr less.le
    apply notmem
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨complete p (by omega) (res p hp), ?_⟩)
    simp [ok p hp,gt,test]
  have cert : (∏ p ∈ l.toFinset, p)*D^L < 2*(∏ p ∈ l.toFinset, (p-1))*(D-1)^L := by
    rw [List.prod_toFinset _ hl, List.prod_toFinset _ hl, List.map_id']
    exact hc.2
  have mp : 0 < m := by omega
  have many : 304 ≤ ∑ p ∈ m.primeFactors, c p := by
    by_contra! few
    have size : (∑ p ∈ m.primeFactors, c p) ≤ (∑ p ∈ l.toFinset, c p) + L := by
      have n : (l.map c).sum + L = 303 := hc.1
      rw [List.sum_toFinset _ hl,n]
      exact Nat.le_of_lt_succ few
    have low := weighted D hD l.toFinset mp c small outside size cert
    have hmul := Nat.mul_le_mul_right (q^(b-1)) (Nat.sub_le q 1)
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ b by omega)] at hmul
    omega
  exact Lift.transfer hq ha hb he ((pow_dvd_pow 2 many).trans (Cost.power mp c (Cost.capped res)))

theorem screen {p : ℕ} (a : ℕ) (pr : p.Prime) :
    (if p ≤ a then p.minFac == p else Nat.gcd p (Nat.factorial a) == 1) = true := by
  by_cases h : p ≤ a
  · simp [h,pr.minFac_eq]
  · simp [h,(pr.coprime_factorial_of_lt (lt_of_not_ge h)).gcd_eq_one]

theorem limit {q b m : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1)
    (D L N : ℕ) (hD : 1 < D) (rem : D%24=0) (hL : 0 < L) (hN : 184 ≤ N)
    (allowed : ℕ → Bool) (ok : ∀ p ∈ m.primeFactors, allowed p = true)
    (hc : ∀ l : List ℕ, l = ((List.range (D/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && allowed p) →
          let W := 2*(l.map (fun p => p-1)).prod*(D-1)^L
          l.length + L = N ∧ l.prod*D^L < W ∧ W ≤ 2^(18*N)) :
    N < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-(N-5)) ∧ 2^(N-5)*b ≤ q+1 := by
  have eq : m = 2*q^b-3 := by rw [←hm, Nat.add_sub_cancel]
  obtain ⟨sz,upper⟩ := ladder q b m L N D 18 hq ha eq he.symm allowed
    (fun p hp _ => ok p hp) hL (by omega) hD (2^(18*N)) rem res (hc _ rfl) (fun h => Budget.base h v)
  exact ⟨sz,Budget.tighten hN sz v upper⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem card_one :
    ∀ l : List ℕ, l = ((List.range (132000/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && (fun p : ℕ => (p%24 == 5 || p%24 == 23) && (if p ≤ 364 then p.minFac == p else Nat.gcd p (Nat.factorial 364) == 1)) p) →
    let W := 2*(l.map (fun q => q-1)).prod*(132000-1)^13296
    l.length + 13296 = 16383 ∧ l.prod*132000^13296 < W ∧ W ≤ 2^(18*16383) := by
  intro l eq
  subst l
  decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem card_miss :
    ∀ l : List ℕ, l = ((List.range (120000/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && (fun p : ℕ => p != 5 && (if p ≤ 347 then p.minFac == p else Nat.gcd p (Nat.factorial 347) == 1)) p) →
    let W := 2*(l.map (fun q => q-1)).prod*(120000-1)^199
    l.length + 199 = 5829 ∧ l.prod*120000^199 < W ∧ W ≤ 2^(18*5829) := by
  intro l eq
  subst l
  decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem card_avoid :
    ∀ l : List ℕ, l = ((List.range (7992/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && (fun p : ℕ => p%5 != 1 && (if p ≤ 90 then p.minFac == p else Nat.gcd p (Nat.factorial 90) == 1)) p) →
    let W := 2*(l.map (fun q => q-1)).prod*(7992-1)^17
    l.length + 17 = 395 ∧ l.prod*7992^17 < W ∧ W ≤ 2^(18*395) := by
  intro l eq
  subst l
  decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem card_cube :
    ∀ l : List ℕ, l = ((List.range (4800/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && (fun p : ℕ => p != 43 && p != 67 && p != 73 && p != 139 && p != 163 && (if p ≤ 70 then p.minFac == p else Nat.gcd p (Nat.factorial 70) == 1)) p) →
    let W := 2*(l.map (fun q => q-1)).prod*(4800-1)^18
    l.length + 18 = 330 ∧ l.prod*4800^18 < W ∧ W ≤ 2^(18*330) := by
  intro l eq
  subst l
  decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem card_edge0 :
    ∀ l : List ℕ, l = ((List.range (1320/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && (fun p : ℕ => p != 19 && (if p ≤ 37 then p.minFac == p else Nat.gcd p (Nat.factorial 37) == 1)) p) →
    let W := 2*(l.map (fun q => q-1)).prod*(1320-1)^82
    l.length + 82 = 184 ∧ l.prod*1320^82 < W ∧ W ≤ 2^(18*184) := by
  intro l eq
  subst l
  decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem card_edge1 :
    ∀ l : List ℕ, l = ((List.range (1512/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && (fun p : ℕ => p%19 != 1 && p != 29 && (if p ≤ 39 then p.minFac == p else Nat.gcd p (Nat.factorial 39) == 1)) p) →
    let W := 2*(l.map (fun q => q-1)).prod*(1512-1)^78
    l.length + 78 = 184 ∧ l.prod*1512^78 < W ∧ W ≤ 2^(18*184) := by
  intro l eq
  subst l
  decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem card_edge2 :
    ∀ l : List ℕ, l = ((List.range (1992/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && (fun p : ℕ => p%19 != 1 && p%29 != 1 && p != 53 && (if p ≤ 45 then p.minFac == p else Nat.gcd p (Nat.factorial 45) == 1)) p) →
    let W := 2*(l.map (fun q => q-1)).prod*(1992-1)^55
    l.length + 55 = 184 ∧ l.prod*1992^55 < W ∧ W ≤ 2^(18*184) := by
  intro l eq
  subst l
  decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem card_edge3 :
    ∀ l : List ℕ, l = ((List.range (2088/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p != 67 && (if p ≤ 46 then p.minFac == p else Nat.gcd p (Nat.factorial 46) == 1)) p) →
    let W := 2*(l.map (fun q => q-1)).prod*(2088-1)^48
    l.length + 48 = 184 ∧ l.prod*2088^48 < W ∧ W ≤ 2^(18*184) := by
  intro l eq
  subst l
  decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem card_edge4 :
    ∀ l : List ℕ, l = ((List.range (1992/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p != 73 && (if p ≤ 45 then p.minFac == p else Nat.gcd p (Nat.factorial 45) == 1)) p) →
    let W := 2*(l.map (fun q => q-1)).prod*(1992-1)^60
    l.length + 60 = 184 ∧ l.prod*1992^60 < W ∧ W ≤ 2^(18*184) := by
  intro l eq
  subst l
  decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem card_edge5 :
    ∀ l : List ℕ, l = ((List.range (1992/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p%73 != 1 && p != 97 && (if p ≤ 45 then p.minFac == p else Nat.gcd p (Nat.factorial 45) == 1)) p) →
    let W := 2*(l.map (fun q => q-1)).prod*(1992-1)^63
    l.length + 63 = 184 ∧ l.prod*1992^63 < W ∧ W ≤ 2^(18*184) := by
  intro l eq
  subst l
  decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem card_edge6 :
    ∀ l : List ℕ, l = ((List.range (2808/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p => decide (1 < p) && (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p%73 != 1 && p%97 != 1 && (if p ≤ 53 then p.minFac == p else Nat.gcd p (Nat.factorial 53) == 1)) p) →
    let W := 2*(l.map (fun q => q-1)).prod*(2808-1)^11
    l.length + 11 = 184 ∧ l.prod*2808^11 < W ∧ W ≤ 2^(18*184) := by
  intro l eq
  subst l
  decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem power_edge0 :
    let c := (fun p : ℕ => if p%32=1 then 5 else if p%16=1 then 4 else if p%8=1 then 3 else if p%4=1 then 2 else 1)
    let l := ((List.range (2208/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p =>
      decide (1 < p) && (fun p : ℕ => p != 19 && (if p ≤ 47 then p.minFac == p else Nat.gcd p (Nat.factorial 47) == 1)) p && decide ((p-1)*2208^(c p) ≤ p*(2208-1)^(c p)))
    (l.map c).sum + 137 = 303 ∧
      l.prod*2208^137 < 2*(l.map (fun q => q-1)).prod*(2208-1)^137 := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem power_edge1 :
    let c := (fun p : ℕ => if p%32=1 then 5 else if p%16=1 then 4 else if p%8=1 then 3 else if p%4=1 then 2 else 1)
    let l := ((List.range (2400/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p =>
      decide (1 < p) && (fun p : ℕ => p%19 != 1 && p != 29 && (if p ≤ 49 then p.minFac == p else Nat.gcd p (Nat.factorial 49) == 1)) p && decide ((p-1)*2400^(c p) ≤ p*(2400-1)^(c p)))
    (l.map c).sum + 138 = 303 ∧
      l.prod*2400^138 < 2*(l.map (fun q => q-1)).prod*(2400-1)^138 := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem power_edge2 :
    let c := (fun p : ℕ => if p%32=1 then 5 else if p%16=1 then 4 else if p%8=1 then 3 else if p%4=1 then 2 else 1)
    let l := ((List.range (3216/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p =>
      decide (1 < p) && (fun p : ℕ => p%19 != 1 && p%29 != 1 && p != 53 && (if p ≤ 57 then p.minFac == p else Nat.gcd p (Nat.factorial 57) == 1)) p && decide ((p-1)*3216^(c p) ≤ p*(3216-1)^(c p)))
    (l.map c).sum + 95 = 303 ∧
      l.prod*3216^95 < 2*(l.map (fun q => q-1)).prod*(3216-1)^95 := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem power_edge3 :
    let c := (fun p : ℕ => if p%32=1 then 5 else if p%16=1 then 4 else if p%8=1 then 3 else if p%4=1 then 2 else 1)
    let l := ((List.range (3504/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p =>
      decide (1 < p) && (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p != 67 && (if p ≤ 60 then p.minFac == p else Nat.gcd p (Nat.factorial 60) == 1)) p && decide ((p-1)*3504^(c p) ≤ p*(3504-1)^(c p)))
    (l.map c).sum + 77 = 303 ∧
      l.prod*3504^77 < 2*(l.map (fun q => q-1)).prod*(3504-1)^77 := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem power_edge4 :
    let c := (fun p : ℕ => if p%32=1 then 5 else if p%16=1 then 4 else if p%8=1 then 3 else if p%4=1 then 2 else 1)
    let l := ((List.range (3312/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p =>
      decide (1 < p) && (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p != 73 && (if p ≤ 58 then p.minFac == p else Nat.gcd p (Nat.factorial 58) == 1)) p && decide ((p-1)*3312^(c p) ≤ p*(3312-1)^(c p)))
    (l.map c).sum + 97 = 303 ∧
      l.prod*3312^97 < 2*(l.map (fun q => q-1)).prod*(3312-1)^97 := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem power_edge5 :
    let c := (fun p : ℕ => if p%32=1 then 5 else if p%16=1 then 4 else if p%8=1 then 3 else if p%4=1 then 2 else 1)
    let l := ((List.range (3408/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p =>
      decide (1 < p) && (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p%73 != 1 && p != 97 && (if p ≤ 59 then p.minFac == p else Nat.gcd p (Nat.factorial 59) == 1)) p && decide ((p-1)*3408^(c p) ≤ p*(3408-1)^(c p)))
    (l.map c).sum + 93 = 303 ∧
      l.prod*3408^93 < 2*(l.map (fun q => q-1)).prod*(3408-1)^93 := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem power_edge6 :
    let c := (fun p : ℕ => if p%32=1 then 5 else if p%16=1 then 4 else if p%8=1 then 3 else if p%4=1 then 2 else 1)
    let l := ((List.range (5016/6)).map (fun i => 24*(i/4) + (if i%4=0 then 1 else if i%4=1 then 5 else if i%4=2 then 19 else 23))).filter (fun p =>
      decide (1 < p) && (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p%73 != 1 && p%97 != 1 && (if p ≤ 71 then p.minFac == p else Nat.gcd p (Nat.factorial 71) == 1)) p && decide ((p-1)*5016^(c p) ≤ p*(5016-1)^(c p)))
    (l.map c).sum + 11 = 303 ∧
      l.prod*5016^11 < 2*(l.map (fun q => q-1)).prod*(5016-1)^11 := by decide +kernel


set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem apply_one {q b m : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1)
    (h : q%3=1) :
    16383 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-(16383-5)) ∧ 2^(16383-5)*b ≤ q+1 := by
  have ok (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => (p%24 == 5 || p%24 == 23) && (if p ≤ 364 then p.minFac == p else Nat.gcd p (Nat.factorial 364) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    rcases Cube.narrow h he res p hp with h5|h5 <;> simp [h5,screen 364 pr]
  exact limit hq ha hm he res v 132000 13296 16383 (by decide) (by decide) (by decide) (by decide)
    (fun p : ℕ => (p%24 == 5 || p%24 == 23) && (if p ≤ 364 then p.minFac == p else Nat.gcd p (Nat.factorial 364) == 1)) ok card_one

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem apply_miss {q b m : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1)
    (h : 5 ∉ m.primeFactors) :
    5829 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-(5829-5)) ∧ 2^(5829-5)*b ≤ q+1 := by
  have ok (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p != 5 && (if p ≤ 347 then p.minFac == p else Nat.gcd p (Nat.factorial 347) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 5 := by rintro rfl; contradiction
    simp [ne,screen 347 pr]
  exact limit hq ha hm he res v 120000 199 5829 (by decide) (by decide) (by decide) (by decide)
    (fun p : ℕ => p != 5 && (if p ≤ 347 then p.minFac == p else Nat.gcd p (Nat.factorial 347) == 1)) ok card_miss

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem apply_avoid {q b m : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1)
    (h : ∀ p ∈ m.primeFactors, p%5 ≠ 1) :
    395 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-(395-5)) ∧ 2^(395-5)*b ≤ q+1 := by
  have ok (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p%5 != 1 && (if p ≤ 90 then p.minFac == p else Nat.gcd p (Nat.factorial 90) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    simp [h p hp,screen 90 pr]
  exact limit hq ha hm he res v 7992 17 395 (by decide) (by decide) (by decide) (by decide)
    (fun p : ℕ => p%5 != 1 && (if p ≤ 90 then p.minFac == p else Nat.gcd p (Nat.factorial 90) == 1)) ok card_avoid

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem apply_cube {q b m : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1)
    (h : 3 ∣ b) :
    330 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-(330-5)) ∧ 2^(330-5)*b ≤ q+1 := by
  have ok (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p != 43 && p != 67 && p != 73 && p != 139 && p != 163 && (if p ≤ 70 then p.minFac == p else Nat.gcd p (Nat.factorial 70) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨a,c,d,e,g⟩ := Cube.absent h hm hp
    simp [a,c,d,e,g,screen 70 pr]
  exact limit hq ha hm he res v 4800 18 330 (by decide) (by decide) (by decide) (by decide)
    (fun p : ℕ => p != 43 && p != 67 && p != 73 && p != 139 && p != 163 && (if p ≤ 70 then p.minFac == p else Nat.gcd p (Nat.factorial 70) == 1)) ok card_cube

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem apply_edge0 {q b m : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1)
    (h4 : q%4=3) (even : Even b)
    (h : 19 ∉ m.primeFactors) :
    184 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-179) ∧ 2^179*b ≤ q+1 ∧ 2^304 ∣ q+1 := by
  have ok (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p != 19 && (if p ≤ 37 then p.minFac == p else Nat.gcd p (Nat.factorial 37) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 19 := by rintro rfl; contradiction
    simp [screen 37 pr, ne]
  obtain ⟨sz,exp,lo⟩ := limit hq ha hm he res v 1320 82 184 (by decide) (by decide) (by decide) (by decide)
    (fun p : ℕ => p != 19 && (if p ≤ 37 then p.minFac == p else Nat.gcd p (Nat.factorial 37) == 1)) ok card_edge0
  have more (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p != 19 && (if p ≤ 47 then p.minFac == p else Nat.gcd p (Nat.factorial 47) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 19 := by rintro rfl; contradiction
    simp [screen 47 pr, ne]
  exact ⟨sz,exp,lo,heavy h4 ha even hm he res 2208 137 (by decide) (by decide)
    (fun p : ℕ => p != 19 && (if p ≤ 47 then p.minFac == p else Nat.gcd p (Nat.factorial 47) == 1)) more power_edge0⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem apply_edge1 {q b m : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1)
    (h4 : q%4=3) (even : Even b)
    (h19 : ∀ p ∈ m.primeFactors, p%19 ≠ 1)
    (h : 29 ∉ m.primeFactors) :
    184 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-179) ∧ 2^179*b ≤ q+1 ∧ 2^304 ∣ q+1 := by
  have ok (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p%19 != 1 && p != 29 && (if p ≤ 39 then p.minFac == p else Nat.gcd p (Nat.factorial 39) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 29 := by rintro rfl; contradiction
    simp [screen 39 pr, h19 p hp, ne]
  obtain ⟨sz,exp,lo⟩ := limit hq ha hm he res v 1512 78 184 (by decide) (by decide) (by decide) (by decide)
    (fun p : ℕ => p%19 != 1 && p != 29 && (if p ≤ 39 then p.minFac == p else Nat.gcd p (Nat.factorial 39) == 1)) ok card_edge1
  have more (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p%19 != 1 && p != 29 && (if p ≤ 49 then p.minFac == p else Nat.gcd p (Nat.factorial 49) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 29 := by rintro rfl; contradiction
    simp [screen 49 pr, h19 p hp, ne]
  exact ⟨sz,exp,lo,heavy h4 ha even hm he res 2400 138 (by decide) (by decide)
    (fun p : ℕ => p%19 != 1 && p != 29 && (if p ≤ 49 then p.minFac == p else Nat.gcd p (Nat.factorial 49) == 1)) more power_edge1⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem apply_edge2 {q b m : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1)
    (h4 : q%4=3) (even : Even b)
    (h19 : ∀ p ∈ m.primeFactors, p%19 ≠ 1)
    (h29 : ∀ p ∈ m.primeFactors, p%29 ≠ 1)
    (h : 53 ∉ m.primeFactors) :
    184 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-179) ∧ 2^179*b ≤ q+1 ∧ 2^304 ∣ q+1 := by
  have ok (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p%19 != 1 && p%29 != 1 && p != 53 && (if p ≤ 45 then p.minFac == p else Nat.gcd p (Nat.factorial 45) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 53 := by rintro rfl; contradiction
    simp [screen 45 pr, h19 p hp, h29 p hp, ne]
  obtain ⟨sz,exp,lo⟩ := limit hq ha hm he res v 1992 55 184 (by decide) (by decide) (by decide) (by decide)
    (fun p : ℕ => p%19 != 1 && p%29 != 1 && p != 53 && (if p ≤ 45 then p.minFac == p else Nat.gcd p (Nat.factorial 45) == 1)) ok card_edge2
  have more (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p%19 != 1 && p%29 != 1 && p != 53 && (if p ≤ 57 then p.minFac == p else Nat.gcd p (Nat.factorial 57) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 53 := by rintro rfl; contradiction
    simp [screen 57 pr, h19 p hp, h29 p hp, ne]
  exact ⟨sz,exp,lo,heavy h4 ha even hm he res 3216 95 (by decide) (by decide)
    (fun p : ℕ => p%19 != 1 && p%29 != 1 && p != 53 && (if p ≤ 57 then p.minFac == p else Nat.gcd p (Nat.factorial 57) == 1)) more power_edge2⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem apply_edge3 {q b m : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1)
    (h4 : q%4=3) (even : Even b)
    (h19 : ∀ p ∈ m.primeFactors, p%19 ≠ 1)
    (h29 : ∀ p ∈ m.primeFactors, p%29 ≠ 1)
    (h53 : ∀ p ∈ m.primeFactors, p%53 ≠ 1)
    (h : 67 ∉ m.primeFactors) :
    184 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-179) ∧ 2^179*b ≤ q+1 ∧ 2^304 ∣ q+1 := by
  have ok (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p != 67 && (if p ≤ 46 then p.minFac == p else Nat.gcd p (Nat.factorial 46) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 67 := by rintro rfl; contradiction
    simp [screen 46 pr, h19 p hp, h29 p hp, h53 p hp, ne]
  obtain ⟨sz,exp,lo⟩ := limit hq ha hm he res v 2088 48 184 (by decide) (by decide) (by decide) (by decide)
    (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p != 67 && (if p ≤ 46 then p.minFac == p else Nat.gcd p (Nat.factorial 46) == 1)) ok card_edge3
  have more (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p != 67 && (if p ≤ 60 then p.minFac == p else Nat.gcd p (Nat.factorial 60) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 67 := by rintro rfl; contradiction
    simp [screen 60 pr, h19 p hp, h29 p hp, h53 p hp, ne]
  exact ⟨sz,exp,lo,heavy h4 ha even hm he res 3504 77 (by decide) (by decide)
    (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p != 67 && (if p ≤ 60 then p.minFac == p else Nat.gcd p (Nat.factorial 60) == 1)) more power_edge3⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem apply_edge4 {q b m : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1)
    (h4 : q%4=3) (even : Even b)
    (h19 : ∀ p ∈ m.primeFactors, p%19 ≠ 1)
    (h29 : ∀ p ∈ m.primeFactors, p%29 ≠ 1)
    (h53 : ∀ p ∈ m.primeFactors, p%53 ≠ 1)
    (h67 : ∀ p ∈ m.primeFactors, p%67 ≠ 1)
    (h : 73 ∉ m.primeFactors) :
    184 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-179) ∧ 2^179*b ≤ q+1 ∧ 2^304 ∣ q+1 := by
  have ok (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p != 73 && (if p ≤ 45 then p.minFac == p else Nat.gcd p (Nat.factorial 45) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 73 := by rintro rfl; contradiction
    simp [screen 45 pr, h19 p hp, h29 p hp, h53 p hp, h67 p hp, ne]
  obtain ⟨sz,exp,lo⟩ := limit hq ha hm he res v 1992 60 184 (by decide) (by decide) (by decide) (by decide)
    (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p != 73 && (if p ≤ 45 then p.minFac == p else Nat.gcd p (Nat.factorial 45) == 1)) ok card_edge4
  have more (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p != 73 && (if p ≤ 58 then p.minFac == p else Nat.gcd p (Nat.factorial 58) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 73 := by rintro rfl; contradiction
    simp [screen 58 pr, h19 p hp, h29 p hp, h53 p hp, h67 p hp, ne]
  exact ⟨sz,exp,lo,heavy h4 ha even hm he res 3312 97 (by decide) (by decide)
    (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p != 73 && (if p ≤ 58 then p.minFac == p else Nat.gcd p (Nat.factorial 58) == 1)) more power_edge4⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem apply_edge5 {q b m : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1)
    (h4 : q%4=3) (even : Even b)
    (h19 : ∀ p ∈ m.primeFactors, p%19 ≠ 1)
    (h29 : ∀ p ∈ m.primeFactors, p%29 ≠ 1)
    (h53 : ∀ p ∈ m.primeFactors, p%53 ≠ 1)
    (h67 : ∀ p ∈ m.primeFactors, p%67 ≠ 1)
    (h73 : ∀ p ∈ m.primeFactors, p%73 ≠ 1)
    (h : 97 ∉ m.primeFactors) :
    184 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-179) ∧ 2^179*b ≤ q+1 ∧ 2^304 ∣ q+1 := by
  have ok (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p%73 != 1 && p != 97 && (if p ≤ 45 then p.minFac == p else Nat.gcd p (Nat.factorial 45) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 97 := by rintro rfl; contradiction
    simp [screen 45 pr, h19 p hp, h29 p hp, h53 p hp, h67 p hp, h73 p hp, ne]
  obtain ⟨sz,exp,lo⟩ := limit hq ha hm he res v 1992 63 184 (by decide) (by decide) (by decide) (by decide)
    (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p%73 != 1 && p != 97 && (if p ≤ 45 then p.minFac == p else Nat.gcd p (Nat.factorial 45) == 1)) ok card_edge5
  have more (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p%73 != 1 && p != 97 && (if p ≤ 59 then p.minFac == p else Nat.gcd p (Nat.factorial 59) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 97 := by rintro rfl; contradiction
    simp [screen 59 pr, h19 p hp, h29 p hp, h53 p hp, h67 p hp, h73 p hp, ne]
  exact ⟨sz,exp,lo,heavy h4 ha even hm he res 3408 93 (by decide) (by decide)
    (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p%73 != 1 && p != 97 && (if p ≤ 59 then p.minFac == p else Nat.gcd p (Nat.factorial 59) == 1)) more power_edge5⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem apply_edge6 {q b m : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1)
    (h4 : q%4=3) (even : Even b)
    (h19 : ∀ p ∈ m.primeFactors, p%19 ≠ 1)
    (h29 : ∀ p ∈ m.primeFactors, p%29 ≠ 1)
    (h53 : ∀ p ∈ m.primeFactors, p%53 ≠ 1)
    (h67 : ∀ p ∈ m.primeFactors, p%67 ≠ 1)
    (h73 : ∀ p ∈ m.primeFactors, p%73 ≠ 1)
    (h97 : ∀ p ∈ m.primeFactors, p%97 ≠ 1) :
    184 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-179) ∧ 2^179*b ≤ q+1 ∧ 2^304 ∣ q+1 := by
  have ok (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p%73 != 1 && p%97 != 1 && (if p ≤ 53 then p.minFac == p else Nat.gcd p (Nat.factorial 53) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    simp [screen 53 pr, h19 p hp, h29 p hp, h53 p hp, h67 p hp, h73 p hp, h97 p hp]
  obtain ⟨sz,exp,lo⟩ := limit hq ha hm he res v 2808 11 184 (by decide) (by decide) (by decide) (by decide)
    (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p%73 != 1 && p%97 != 1 && (if p ≤ 53 then p.minFac == p else Nat.gcd p (Nat.factorial 53) == 1)) ok card_edge6
  have more (p : ℕ) (hp : p ∈ m.primeFactors) : (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p%73 != 1 && p%97 != 1 && (if p ≤ 71 then p.minFac == p else Nat.gcd p (Nat.factorial 71) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    simp [screen 71 pr, h19 p hp, h29 p hp, h53 p hp, h67 p hp, h73 p hp, h97 p hp]
  exact ⟨sz,exp,lo,heavy h4 ha even hm he res 5016 11 (by decide) (by decide)
    (fun p : ℕ => p%19 != 1 && p%29 != 1 && p%53 != 1 && p%67 != 1 && p%73 != 1 && p%97 != 1 && (if p ≤ 71 then p.minFac == p else Nat.gcd p (Nat.factorial 71) == 1)) more power_edge6⟩

theorem edges {q b m : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1)
    (h4 : q%4=3) (even : Even b) (hb : b%4=2) (hc : ¬ 3 ∣ b) :
    184 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-179) ∧
      2^179*b ≤ q+1 ∧ 2^304 ∣ q+1 := by
  by_cases i19 : 19 ∈ m.primeFactors
  case neg => exact apply_edge0 hq ha hm he res v h4 even i19
  have h19 := Conflict.forbid ha hb hc hm he (by decide : 19 ∈ ({19,29,53,67,73,97} : Finset ℕ)) i19
  by_cases i29 : 29 ∈ m.primeFactors
  case neg => exact apply_edge1 hq ha hm he res v h4 even h19 i29
  have h29 := Conflict.forbid ha hb hc hm he (by decide : 29 ∈ ({19,29,53,67,73,97} : Finset ℕ)) i29
  by_cases i53 : 53 ∈ m.primeFactors
  case neg => exact apply_edge2 hq ha hm he res v h4 even h19 h29 i53
  have h53 := Conflict.forbid ha hb hc hm he (by decide : 53 ∈ ({19,29,53,67,73,97} : Finset ℕ)) i53
  by_cases i67 : 67 ∈ m.primeFactors
  case neg => exact apply_edge3 hq ha hm he res v h4 even h19 h29 h53 i67
  have h67 := Conflict.forbid ha hb hc hm he (by decide : 67 ∈ ({19,29,53,67,73,97} : Finset ℕ)) i67
  by_cases i73 : 73 ∈ m.primeFactors
  case neg => exact apply_edge4 hq ha hm he res v h4 even h19 h29 h53 h67 i73
  have h73 := Conflict.forbid ha hb hc hm he (by decide : 73 ∈ ({19,29,53,67,73,97} : Finset ℕ)) i73
  by_cases i97 : 97 ∈ m.primeFactors
  case neg => exact apply_edge5 hq ha hm he res v h4 even h19 h29 h53 h67 h73 i97
  have h97 := Conflict.forbid ha hb hc hm he (by decide : 97 ∈ ({19,29,53,67,73,97} : Finset ℕ)) i97
  exact apply_edge6 hq ha hm he res v h4 even h19 h29 h53 h67 h73 h97

end Sieve
namespace Residue

private theorem expand {R : Type*} [CommRing R] (x : R) (nil : (x+1)^2=0) (n : ℕ) :
    (x-1)*x^(2*n+1)+(4*(n:R)+3)*(x+1)=2 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_one]
    linear_combination nil
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega, pow_add, Nat.cast_succ]
    linear_combination x^2*ih + (2-(4*(n:R)+3)*(x-1))*nil

theorem extract {q b m : ℕ} (ha : 2 ≤ b) (hb : Even b) (small : 2*b ≤ q+1)
    (he : m.totient+2=(q-1)*q^(b-1)) (div : q+1 ∣ m.totient) :
    (m.totient/(q+1))%(q+1) + 2*b = q+2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = 2*n+2 := by
    obtain ⟨k, hk⟩ := hb
    exact ⟨k-1, by omega⟩
  let R := ZMod ((q+1)^2)
  have nil : ((q : R)+1)^2 = 0 := by
    have e := (ZMod.natCast_eq_zero_iff ((q+1)^2) ((q+1)^2)).mpr (dvd_refl _)
    push_cast at e
    exact e
  have bal := congrArg (fun y : ℕ => (y : R)) he
  rw [show b-1 = 2*n+1 by omega] at bal
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ q by omega)] at bal
  push_cast at bal
  have eq : (q+1)*(m.totient/(q+1) + 2*b) ≡ (q+1)*(q+2) [MOD (q+1)^2] := by
    rw [mul_add, Nat.mul_div_cancel' div, hn]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    linear_combination bal + expand (q : R) nil n - nil
  rw [pow_two] at eq
  have c := Nat.ModEq.mul_left_cancel' (Nat.succ_ne_zero q) eq
  have d : m.totient/(q+1) ≡ (q+2-2*b) [MOD q+1] := by
    apply Nat.ModEq.add_right_cancel' (2*b)
    rwa [Nat.sub_add_cancel (by omega : 2*b ≤ q+2)]
  rw [show m.totient/(q+1)%(q+1) = (q+2-2*b)%(q+1) from d,
    Nat.mod_eq_of_lt (by omega : q+2-2*b < q+1)]
  omega

end Residue

theorem relax {q b k N : ℕ} (big : 303 ≤ N) (v : 2^k ∣ q+1)
    (bounds : N < k ∧ b ≤ 2^(k-(N-5)) ∧ 2^(N-5)*b ≤ q+1) :
    184 < k ∧ b ≤ 2^(k-179) ∧ 2^179*b ≤ q+1 ∧ 2^304 ∣ q+1 := by
  obtain ⟨len,exp,lo⟩ := bounds
  refine ⟨by omega, exp.trans ?_, le_trans ?_ lo, (pow_dvd_pow 2 (by omega : 304 ≤ k)).trans v⟩
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem threshold {q b m : ℕ} (hq : 7 ≤ q) (h4 : q%4=3) (ha : 2 ≤ b) (even : Even b)
    (hm : m+3=2*q^b) (he : m.totient+2=(q-1)*q^(b-1))
    (res : ∀ p ∈ m.primeFactors, p%24 ∈ ({1,5,19,23} : Finset ℕ))
    (v : 2^m.primeFactors.card ∣ q+1) :
    184 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-179) ∧
      2^179*b ≤ q+1 ∧ 2^304 ∣ q+1 := by
  by_cases f : 5 ∈ m.primeFactors
  · by_cases c : 3 ∣ b
    · exact relax (N := 330) (by decide) v (Sieve.apply_cube hq ha hm he res v c)
    · exact Sieve.edges hq ha hm he res v h4 even (Five.force ha even hm f).1 c
  · exact relax (N := 5829) (by decide) v (Sieve.apply_miss hq ha hm he res v f)

theorem low_digit {q b m : ℕ} (ha : 2 ≤ b) (hb : Even b) (small : 2^179*b ≤ q+1)
    (he : m.totient+2=(q-1)*q^(b-1)) (div : q+1 ∣ m.totient) :
    (m.totient/(q+1))%(q+1) + 2*b = q+2 := by
  have two : 2*b ≤ q+1 := le_trans (Nat.mul_le_mul_right b (by decide : 2 ≤ 2^179)) small
  exact Residue.extract ha hb two he div

theorem shift {q b : ℕ} (hq : 7 ≤ q) (ha : 2 ≤ b) :
    2*q^b-3+3=2*q^b := by
  have := Nat.le_self_pow (by omega : b ≠ 0) q
  exact Nat.sub_add_cancel (by omega)

theorem base_class {q : ℕ} (pr : q.Prime) (hq : 7 ≤ q) (tr : q%3 ≠ 1) : q%3=2 := by
  have no : ¬ 3 ∣ q := fun h =>
    (by omega : 3 ≠ q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp h)
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a067843_R1_H2_R2.H2 := by
  intro one miss avoid last q b pr h4 hq even ha m k _ v _ _ res eq
  have hm : m+3 = 2*q^b := shift hq ha
  have he : m.totient+2 = (q-1)*q^(b-1) := by
    have e := Nat.totient_prime_pow pr (lt_of_lt_of_le (by decide : 0 < 2) ha)
    rw [mul_comm, ← e]
    exact eq
  obtain ⟨len,exp,lo,power⟩ := threshold hq h4 ha even hm he res v
  obtain ⟨val,div⟩ := Lift.exact_power h4 ha even he
  have digit := low_digit ha even lo he div
  have high : m.totient / (q+1)^2 = ((q-1)*q^(b-1)-2) / (q+1)^2 := by
    rw [← he,Nat.add_sub_cancel]
  by_cases tr : q%3=1
  · obtain ⟨s,t,u⟩ := Sieve.apply_one hq ha hm he res v tr
    rw [show 16383-5 = (16378 : ℕ) by decide] at t u
    exact one q b pr h4 hq tr even ha s v power t u (Cube.narrow tr he res) div val digit high
  have qr := base_class pr hq tr
  by_cases f : 5 ∈ m.primeFactors
  · obtain ⟨hb,r⟩ := Five.force ha even hm f
    rcases r with r|r
    · have cubic : 3 ∣ b → 330 < m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-325) := by
        intro c
        obtain ⟨s,t,_⟩ := Sieve.apply_cube hq ha hm he res v c
        exact ⟨s,t⟩
      exact last q b pr h4 hq qr even ha f r hb cubic len v power exp lo res div val digit high
    · obtain ⟨sq,notone⟩ := Five.avoid ha hm he f r
      obtain ⟨s,t,u⟩ := Sieve.apply_avoid hq ha hm he res v notone
      rw [show 395-5 = (390 : ℕ) by decide] at t u
      exact avoid q b pr h4 hq qr even ha f r hb sq notone s v power t u res div val digit high
  · obtain ⟨s,t,u⟩ := Sieve.apply_miss hq ha hm he res v f
    rw [show 5829-5 = (5824 : ℕ) by decide] at t u
    exact miss q b pr h4 hq qr even ha f s v power t u res div val digit high

end OMA.R_oeis_a067843_R1_H2_R2_H2_R1

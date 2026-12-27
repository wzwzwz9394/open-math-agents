import OMAStatements.S_oeis_a174681

-- Reduction oeis-a174681.R2 of A174681: Half-sums (averages) of two primes with prime subscripts.
-- Credit: @teamwong111

/-!
# A finite Fourier reduction of PIP-Goldbach

For an even m, let A consist of the prime-indexed primes below m. If S is its
unnormalized Fourier transform on ℤ/mℤ, the sum of Re(S(k)²) over all k is
m times the number of ordered representations. There is no wraparound error
because the summands lie strictly between 0 and m. The diagonal is included.

Oddness supplies two terms of size |A|², at 0 and m/2. Split the remaining
terms according to whether k/m is within B/(qm) of some a/q with q ≤ B,
where B = ⌊log₂ m⌋². Each frequency is counted only once, even for overlapping
arcs. The two open estimates bound the losses on these disjoint sets. Both
concern signed squares, so cancellation within each set is allowed.
-/

namespace OMA.R_oeis_a174681_R2

open Finset OMA.S_oeis_a174681
open scoped Classical

/-- Bound the loss on the major arcs after extracting zero and parity. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ (m : ℕ) [NeZero m], N ≤ m → Even m →
    let A := (range m).filter IsPIP
    let T := ((univ : Finset (ZMod m)).erase 0).erase (↑(m / 2 : ℕ))
    let B := (Nat.log 2 m) ^ 2
    let major := fun k : ZMod m =>
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ B ∧ ∃ a : ℕ, a ≤ q ∧ Nat.dist (q * k.val) (a * m) ≤ B;
    -((A.card : ℝ) ^ 2) ≤
      ∑ k ∈ T.filter major, ((∑ p ∈ A, ZMod.stdAddChar (k * (p : ZMod m))) ^ 2).re

/-- One-sided cancellation on the minor arcs. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ (m : ℕ) [NeZero m], N ≤ m → Even m →
    let A := (range m).filter IsPIP
    let T := ((univ : Finset (ZMod m)).erase 0).erase (↑(m / 2 : ℕ))
    let B := (Nat.log 2 m) ^ 2
    let major := fun k : ZMod m =>
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ B ∧ ∃ a : ℕ, a ≤ q ∧ Nat.dist (q * k.val) (a * m) ≤ B;
    -((A.card : ℝ) ^ 2) <
      ∑ k ∈ T.filter (fun k => ¬ major k), ((∑ p ∈ A, ZMod.stdAddChar (k * (p : ZMod m))) ^ 2).re

/-- Orthogonality detects an exact integer sum on this interval. -/
lemma fourier_count {m : ℕ} [NeZero m] (A : Finset ℕ)
    (hA : ∀ p ∈ A, 0 < p ∧ p < m) :
    (∑ k : ZMod m, ((∑ p ∈ A, ZMod.stdAddChar (k * (p : ZMod m))) ^ 2).re) =
      (m : ℝ) * ((A ×ˢ A).filter (fun x => x.1 + x.2 = m)).card := by
  have expand (k : ZMod m) :
      (∑ p ∈ A, ZMod.stdAddChar (k * (p : ZMod m))) ^ 2 =
        ∑ x ∈ A ×ˢ A, ZMod.stdAddChar (k * (↑(x.1 + x.2) : ZMod m)) := by
    rw [sq, sum_mul_sum, sum_product]
    simp only [Nat.cast_add, mul_add, AddChar.map_add_eq_mul]
  rw [← Complex.re_sum]
  simp_rw [expand]
  rw [sum_comm, Complex.re_sum]
  calc
    _ = ∑ x ∈ A ×ˢ A, if x.1 + x.2 = m then (m : ℝ) else 0 := by
      refine sum_congr rfl ?_
      intro x hx
      obtain ⟨hp, hq⟩ := mem_product.mp hx
      obtain ⟨hp₀, hp₁⟩ := hA x.1 hp
      obtain ⟨hq₀, hq₁⟩ := hA x.2 hq
      have hd : m ∣ x.1 + x.2 ↔ x.1 + x.2 = m :=
        ⟨fun h => Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega),
         fun h => h.symm ▸ dvd_refl m⟩
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), ZMod.card]
      simp only [ZMod.natCast_eq_zero_iff, hd]
      split <;> simp
    _ = _ := by rw [← sum_filter]; simp [mul_comm]

lemma pip_pos_odd {p : ℕ} (hp : IsPIP p) : 0 < p ∧ Odd p := by
  obtain ⟨i, hi, rfl⟩ := hp
  have h := Nat.prime_nth_prime (i - 1)
  refine ⟨h.pos, h.odd_of_ne_two ?_⟩
  have := Nat.add_two_le_nth_prime (i - 1)
  have := hi.two_le
  omega

/-- For odd inputs the character is constant on the support at either
frequency of order dividing two. Its square is one. -/
lemma principal_square {m : ℕ} [NeZero m] (A : Finset ℕ)
    (ho : ∀ p ∈ A, Odd p) (k : ZMod m) (hk : k + k = 0) :
    ((∑ p ∈ A, ZMod.stdAddChar (k * (p : ZMod m))) ^ 2).re = (A.card : ℝ) ^ 2 := by
  have hs : (∑ p ∈ A, ZMod.stdAddChar (k * (p : ZMod m))) = ∑ _p ∈ A, ZMod.stdAddChar k := by
    refine sum_congr rfl ?_
    intro p hp
    obtain ⟨t, rfl⟩ := ho p hp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_add, ← mul_assoc,
      mul_two, hk, zero_mul, zero_add, mul_one]
  have hχ : ZMod.stdAddChar k ^ 2 = 1 := by
    rw [sq, ← AddChar.map_add_eq_mul, hk, AddChar.map_zero_eq_one]
  rw [hs, sum_const, nsmul_eq_mul, mul_pow, hχ, mul_one]
  simp [sq]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174681.main := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
  refine ⟨max 2 (max N₁ N₂), ?_⟩
  intro m hm he
  have hm₂ : 2 ≤ m := by omega
  let : NeZero m := ⟨by omega⟩
  let A := (range m).filter IsPIP
  let F := fun k : ZMod m => ((∑ p ∈ A, ZMod.stdAddChar (k * (p : ZMod m))) ^ 2).re
  let d : ZMod m := ↑(m / 2 : ℕ)
  let U := (univ : Finset (ZMod m)).erase 0
  let T := U.erase d
  let B := (Nat.log 2 m) ^ 2
  let major := fun k : ZMod m =>
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ B ∧ ∃ a : ℕ, a ≤ q ∧ Nat.dist (q * k.val) (a * m) ≤ B
  have hd : d ∈ U := by
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro h
    have := Nat.le_of_dvd (by omega : 0 < m / 2) ((ZMod.natCast_eq_zero_iff _ m).mp h)
    omega
  have hd₂ : d + d = 0 := by
    have hh : m / 2 + m / 2 = m := by obtain ⟨r, hr⟩ := he; omega
    unfold d
    rw [← Nat.cast_add, hh, ZMod.natCast_self]
  have ho : ∀ p ∈ A, Odd p :=
    fun _ hp => (pip_pos_odd (mem_filter.mp hp).2).2
  have h₀ : F 0 = (A.card : ℝ) ^ 2 := principal_square A ho 0 (add_zero _)
  have hhalf : F d = (A.card : ℝ) ^ 2 := principal_square A ho d hd₂
  have hmajor : -((A.card : ℝ) ^ 2) ≤ ∑ k ∈ T.filter major, F k :=
    h₁ m (by omega) he
  have hminor : -((A.card : ℝ) ^ 2) < ∑ k ∈ T.filter (fun k => ¬ major k), F k :=
    h₂ m (by omega) he
  have hpos : 0 < ∑ k, F k := by
    rw [← sum_erase_add univ F (mem_univ 0), ← sum_erase_add U F hd,
      ← sum_filter_add_sum_filter_not T major F, h₀, hhalf]
    linarith only [hmajor, hminor]
  have hA : ∀ p ∈ A, 0 < p ∧ p < m :=
    fun _ hp => ⟨(pip_pos_odd (mem_filter.mp hp).2).1, mem_range.mp (mem_filter.mp hp).1⟩
  change 0 < ∑ k : ZMod m, ((∑ p ∈ A, ZMod.stdAddChar (k * (p : ZMod m))) ^ 2).re at hpos
  rw [fourier_count A hA] at hpos
  have hcard : 0 < ((A ×ˢ A).filter (fun x => x.1 + x.2 = m)).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx⟩ := card_pos.mp hcard
  obtain ⟨hxA, hxsum⟩ := mem_filter.mp hx
  obtain ⟨hp, hq⟩ := mem_product.mp hxA
  exact ⟨x.1, x.2, (mem_filter.mp hp).2, (mem_filter.mp hq).2, hxsum.symm⟩

end OMA.R_oeis_a174681_R2

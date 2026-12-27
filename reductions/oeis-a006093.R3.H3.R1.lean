import OMAReductions.R_oeis_a006093_R3

/-!
# Tests for the longer-tail shifted-prime case

Clear both sums using the least common multiple of the shifted denominators.
The resulting integer sums must agree modulo each of 2, 3, 5, and 7.

For shifts of magnitude greater than one, clearing with the product instead
also gives a test modulo the shift in terms of the unshifted prime cofactors.
A prime from either interval cannot divide the shift, because it would then
divide exactly one shifted denominator.
-/

namespace OMA.R_oeis_a006093_R3_H3_R1

open Finset OMA.S_oeis_a006093

private theorem scaled_power_sums_eq {A B : Finset ℕ} {b c : ℕ → ℕ} {L m : ℕ}
    (hb : ∀ k ∈ A ∪ B, 0 < b k)
    (hc : ∀ k ∈ A ∪ B, b k * c k = L)
    (heq : (∑ k ∈ A, 1 / (b k : ℚ)^m) = ∑ k ∈ B, 1 / (b k : ℚ)^m) :
    (∑ k ∈ A, c k ^ m) = ∑ k ∈ B, c k ^ m := by
  have hterm (k : ℕ) (hk : k ∈ A ∪ B) :
      (L : ℚ)^m * (1 / (b k : ℚ)^m) = (c k : ℚ)^m := by
    have he : (b k : ℚ) * (c k : ℚ) = L := by exact_mod_cast hc k hk
    have hne : (b k : ℚ)^m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (hb k hk).ne')
    rw [← he, mul_pow]
    field_simp
  have hscaled (S : Finset ℕ) (hS : S ⊆ A ∪ B) :
      (L : ℚ)^m * (∑ k ∈ S, 1 / (b k : ℚ)^m) = ∑ k ∈ S, (c k : ℚ)^m := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun k hk => hterm k (hS hk)
  have h := (hscaled A subset_union_left).symm.trans
    ((congrArg (fun x : ℚ => (L : ℚ)^m * x) heq).trans (hscaled B subset_union_right))
  exact_mod_cast h

private theorem no_eq_of_unique_prime_dvd {A B : Finset ℕ} {b : ℕ → ℕ} {k q m : ℕ}
    (hAB : Disjoint A B) (hk : k ∈ A ∪ B) (hq : q.Prime) (hm : 0 < m)
    (hb : ∀ a ∈ A ∪ B, 0 < b a) (hd : q ∣ b k)
    (hothers : ∀ a ∈ (A ∪ B).erase k, ¬ q ∣ b a) :
    (∑ a ∈ A, 1 / (b a : ℚ)^m) ≠ ∑ a ∈ B, 1 / (b a : ℚ)^m := by
  intro h
  let U := A ∪ B
  let c (a : ℕ) := ∏ l ∈ U.erase a, b l
  have hmul (a : ℕ) (ha : a ∈ U) : b a * c a = ∏ l ∈ U, b l := by
    rw [mul_comm]
    exact U.prod_erase_mul b ha
  have heq := scaled_power_sums_eq hb hmul h
  have hc (a : ℕ) (ha : a ≠ k) : q ∣ c a :=
    hd.trans (Finset.dvd_prod_of_mem b (mem_erase.mpr ⟨ha.symm, hk⟩))
  have hnonzero : ¬ q ∣ c k := hq.prime.not_dvd_finsetProd hothers
  let : Fact q.Prime := ⟨hq⟩
  let f (a : ℕ) : ZMod q := (c a : ZMod q)^m
  have hzero (a : ℕ) (ha : a ≠ k) : f a = 0 := by
    dsimp [f]
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hc a ha), zero_pow hm.ne']
  have hfk : f k ≠ 0 := pow_ne_zero _ (fun h => hnonzero ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hZ : (∑ a ∈ A, f a) = ∑ a ∈ B, f a := by
    simpa only [f, Nat.cast_sum, Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod q)) heq
  have hyes (S : Finset ℕ) (hs : k ∈ S) : ∑ a ∈ S, f a = f k :=
    Finset.sum_eq_single_of_mem k hs fun a _ hne => hzero a hne
  have hno (S : Finset ℕ) (hs : k ∉ S) : ∑ a ∈ S, f a = 0 :=
    Finset.sum_eq_zero fun a ha => hzero a (fun h => hs (h ▸ ha))
  rcases mem_union.mp hk with ha | hb'
  · rw [hyes A ha, hno B (Finset.disjoint_left.mp hAB ha)] at hZ
    exact hfk hZ
  · rw [hno A (Finset.disjoint_left.mp hAB.symm hb'), hyes B hb'] at hZ
    exact hfk hZ.symm

private theorem shift_coprime_prime_factors {A B : Finset ℕ} {p : ℕ → ℕ} {d m : ℕ}
    (hAB : Disjoint A B) (hm : 0 < m)
    (hprime : ∀ k ∈ A ∪ B, (p k).Prime) (hinj : Set.InjOn p (↑(A ∪ B) : Set ℕ))
    (heq : (∑ k ∈ A, 1 / ((p k + d : ℕ) : ℚ)^m) =
      ∑ k ∈ B, 1 / ((p k + d : ℕ) : ℚ)^m) :
    ∀ k ∈ A ∪ B, ¬ p k ∣ d := by
  intro k hk hd
  have hn (a : ℕ) (ha : a ∈ A ∪ B) : 0 < p a + d := by
    have := (hprime a ha).pos
    omega
  have hother (a : ℕ) (ha : a ∈ (A ∪ B).erase k) : ¬ p k ∣ p a + d := by
    obtain ⟨hne, ha⟩ := mem_erase.mp ha
    intro h
    have hpa : p k ∣ p a := (Nat.dvd_add_iff_left hd).mpr h
    have he : p k = p a := (Nat.dvd_prime_two_le (hprime a ha) (hprime k hk).two_le).mp hpa
    exact hne (hinj ha hk he.symm)
  exact no_eq_of_unique_prime_dvd hAB hk (hprime k hk) hm hn
    (dvd_add (dvd_refl (p k)) hd) hother heq

private theorem shift_modEq_unshifted_cofactors {A B : Finset ℕ} {p : ℕ → ℕ} {d m : ℕ}
    (hp : ∀ k ∈ A ∪ B, 0 < p k)
    (heq : (∑ k ∈ A, 1 / ((p k + d : ℕ) : ℚ)^m) =
      ∑ k ∈ B, 1 / ((p k + d : ℕ) : ℚ)^m) :
    (∑ k ∈ A, (∏ l ∈ (A ∪ B).erase k, p l)^m) ≡
      (∑ k ∈ B, (∏ l ∈ (A ∪ B).erase k, p l)^m) [MOD d] := by
  let U := A ∪ B
  let b (k : ℕ) := p k + d
  let c (k : ℕ) := ∏ l ∈ U.erase k, b l
  have hb (k : ℕ) (hk : k ∈ U) : 0 < b k := by
    have := hp k hk
    dsimp [b]
    omega
  have hc (k : ℕ) (hk : k ∈ U) : b k * c k = ∏ l ∈ U, b l := by
    rw [mul_comm]
    exact U.prod_erase_mul b hk
  have h := scaled_power_sums_eq hb hc heq
  have hz (k : ℕ) : (c k : ZMod d) = ∏ l ∈ U.erase k, (p l : ZMod d) := by
    simp [c, b, Nat.cast_prod, Nat.cast_add]
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_prod, hz] using
    congrArg (fun n : ℕ => (n : ZMod d)) h

/-- Shift minus one, with congruences for the cleared sums. -/
def H1 : Prop :=
  ∀ (m i j s t : ℕ), 0 < m → 0 < i → i ≤ j →
    j < s → s + 2 ≤ t → j - i < t - s → (1 < m ∨ i < j) →
    let p (k : ℕ) := Nat.nth Nat.Prime (k - 1)
    let b (k : ℕ) := ((p k : ℤ) + (-1 : ℤ)).toNat
    let A := Icc i j
    let B := Icc s t
    let U := A ∪ B
    let L := U.lcm b
    (∏ k ∈ B, b k) ∣ (∏ k ∈ A, b k) * ∏ k ∈ B, ∏ l ∈ B.erase k, Nat.gcd (b k) (b l) →
    b t * (b s)^(B.card - 1 - A.card) < ∏ k ∈ B, ∏ l ∈ B.erase k, (p k - p l + (p l - p k)) →
    (∀ q ≤ 7, q.Prime →
      (∑ k ∈ A, (L / b k)^m) ≡ (∑ k ∈ B, (L / b k)^m) [MOD q]) →
    intervalSum (-1) m i j ≠ intervalSum (-1) m s t

/-- Shift one, with congruences for the cleared sums. -/
def H2 : Prop :=
  ∀ (m i j s t : ℕ), 0 < m → 0 < i → i ≤ j →
    j < s → s + 2 ≤ t → j - i < t - s → (1 < m ∨ i < j) →
    let p (k : ℕ) := Nat.nth Nat.Prime (k - 1)
    let b (k : ℕ) := ((p k : ℤ) + (1 : ℤ)).toNat
    let A := Icc i j
    let B := Icc s t
    let U := A ∪ B
    let L := U.lcm b
    (∏ k ∈ B, b k) ∣ (∏ k ∈ A, b k) * ∏ k ∈ B, ∏ l ∈ B.erase k, Nat.gcd (b k) (b l) →
    b t * (b s)^(B.card - 1 - A.card) < ∏ k ∈ B, ∏ l ∈ B.erase k, (p k - p l + (p l - p k)) →
    (∀ q ≤ 7, q.Prime →
      (∑ k ∈ A, (L / b k)^m) ≡ (∑ k ∈ B, (L / b k)^m) [MOD q]) →
    intervalSum (1) m i j ≠ intervalSum (1) m s t

/-- Larger positive shifts, restricted by the unshifted cofactors and prime divisors. -/
def H3 : Prop :=
  ∀ (d : ℤ) (m i j s t : ℕ), 1 < d → 0 < m → 0 < i → i ≤ j →
    j < s → s + 2 ≤ t → j - i < t - s → (1 < m ∨ i < j) →
    let p (k : ℕ) := Nat.nth Nat.Prime (k - 1)
    let b (k : ℕ) := ((p k : ℤ) + (d : ℤ)).toNat
    let A := Icc i j
    let B := Icc s t
    let U := A ∪ B
    let L := U.lcm b
    (∏ k ∈ B, b k) ∣ (∏ k ∈ A, b k) * ∏ k ∈ B, ∏ l ∈ B.erase k, Nat.gcd (b k) (b l) →
    b t * (b s)^(B.card - 1 - A.card) < ∏ k ∈ B, ∏ l ∈ B.erase k, (p k - p l + (p l - p k)) →
    (∀ q ≤ 7, q.Prime →
      (∑ k ∈ A, (L / b k)^m) ≡ (∑ k ∈ B, (L / b k)^m) [MOD q]) →
    (∀ k ∈ U, ¬ p k ∣ d.toNat) →
    ((∑ k ∈ A, (∏ l ∈ U.erase k, p l)^m) ≡
      (∑ k ∈ B, (∏ l ∈ U.erase k, p l)^m) [MOD d.toNat]) →
    intervalSum (d) m i j ≠ intervalSum (d) m s t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006093_R3.H3 := by
  intro hneg hunit hlarge d m i j s t hd hne hm hi hij hjs hst hlen hnonlinear
  dsimp only
  let p (k : ℕ) := Nat.nth Nat.Prime (k - 1)
  let b (k : ℕ) := ((p k : ℤ) + d).toNat
  let A := Icc i j
  let B := Icc s t
  let U := A ∪ B
  let L := U.lcm b
  intro hdiv hgap heq
  have hprime (k : ℕ) : (p k).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hcast (k : ℕ) : (b k : ℤ) = p k + d := by
    have := (hprime k).two_le
    exact Int.toNat_of_nonneg (by omega)
  have hb (k : ℕ) : 0 < b k := by
    have := (hprime k).two_le
    have := hcast k
    omega
  have hrat (k : ℕ) : (b k : ℚ) = (p k : ℚ) + (d : ℚ) := by exact_mod_cast hcast k
  have hsums : (∑ k ∈ A, 1 / (b k : ℚ)^m) = ∑ k ∈ B, 1 / (b k : ℚ)^m := by
    simpa only [A, B, hrat, p, intervalSum] using heq
  have hscaled : (∑ k ∈ A, (L / b k)^m) = ∑ k ∈ B, (L / b k)^m := by
    refine scaled_power_sums_eq (L := L) (fun k _ => hb k) (fun k hk => ?_) hsums
    exact Nat.mul_div_cancel' (Finset.dvd_lcm hk)
  have hsmallMod (q : ℕ) : (∑ k ∈ A, (L / b k)^m) ≡ (∑ k ∈ B, (L / b k)^m) [MOD q] :=
    hscaled ▸ Nat.ModEq.refl _
  by_cases hdneg : d = -1
  · subst d
    exact hneg m i j s t hm hi hij hjs hst hlen hnonlinear hdiv hgap
      (fun q _ _ => hsmallMod q) heq
  by_cases hdunit : d = 1
  · subst d
    exact hunit m i j s t hm hi hij hjs hst hlen hnonlinear hdiv hgap
      (fun q _ _ => hsmallMod q) heq
  have hdlarge : 1 < d := by omega
  have hdcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hbadd (k : ℕ) : b k = p k + d.toNat := by
    have := hcast k
    omega
  have hsums' : (∑ k ∈ A, 1 / ((p k + d.toNat : ℕ) : ℚ)^m) =
      ∑ k ∈ B, 1 / ((p k + d.toNat : ℕ) : ℚ)^m := by
    simpa only [hbadd] using hsums
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    have hj := (mem_Icc.mp hk).2
    have hs := (mem_Icc.mp hk').1
    omega
  have hinj : Set.InjOn p (↑U : Set ℕ) := by
    have hpos {k : ℕ} (hk : k ∈ U) : 0 < k := by
      rcases mem_union.mp hk with hk' | hk'
      · exact hi.trans_le (mem_Icc.mp hk').1
      · exact (show 0 < s by omega).trans_le (mem_Icc.mp hk').1
    intro k hk l hl he
    have hk' := @hpos k hk
    have hl' := @hpos l hl
    have h := Nat.nth_injective Nat.infinite_setOfPred_prime he
    omega
  have havoid := shift_coprime_prime_factors hdisj hm (fun k _ => hprime k) hinj hsums'
  have hroot := shift_modEq_unshifted_cofactors (fun k _ => (hprime k).pos) hsums'
  exact hlarge d m i j s t hdlarge hm hi hij hjs hst hlen hnonlinear hdiv hgap
    (fun q _ _ => hsmallMod q) havoid hroot heq

end OMA.R_oeis_a006093_R3_H3_R1

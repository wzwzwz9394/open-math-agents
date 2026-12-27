import OMAReductions.R_Taxicab_taxicab_for_5_2_n_R1

-- Reduction Taxicab.taxicab_for_5_2_n.R1.H1.R1 of step Taxicab.taxicab_for_5_2_n.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Taxicab_taxicab_for_5_2_n_R1_H1_R1


/-- The smaller half-sum controls the other spread strictly, even at
the closed endpoint. Completing the square also recovers the fifth powers. -/
private lemma recover (t x y : ℚ) (ht : 0 < t) (hu : t < 1)
    (hx : 0 ≤ x) (hxt : x ≤ t)
    (he : 5 * t * (t ^ 2 + x ^ 2) ^ 2 - 5 * (1 + y ^ 2) ^ 2 = 4 * (t ^ 5 - 1)) :
    0 < t + x ∧ 0 ≤ t - x ∧ 0 < 1 + y ∧ 0 < 1 - y ∧
    (t + x) + (t - x) < (1 + y) + (1 - y) ∧
    (t + x) ^ 5 + (t - x) ^ 5 = (1 + y) ^ 5 + (1 - y) ^ 5 := by
  have hxx : x ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx hxt 2
  have hs : (t ^ 2 + x ^ 2) ^ 2 ≤ (2 * t ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 5 * t by positivity)
  have h5 : t ^ 5 < 1 := pow_lt_one₀ ht.le hu (by decide)
  have hy : (1 + y ^ 2) ^ 2 < 4 := by linarith only [he, hm, h5]
  have hyy : y ^ 2 < 1 := by nlinarith only [hy, sq_nonneg (y ^ 2 - 1)]
  refine ⟨by positivity, sub_nonneg.mpr hxt, ?_, ?_, by linarith, ?_⟩
  · nlinarith only [hyy, sq_nonneg (y + 1)]
  · nlinarith only [hyy, sq_nonneg (y - 1)]
  · linear_combination 2 * he

private lemma clearOne (a : ℚ) (ha : 0 ≤ a) :
    ∃ d p : ℕ, 0 < d ∧ (p : ℚ) = d * a := by
  refine ⟨a.den, a.num.toNat, a.den_pos, ?_⟩
  rw [Rat.den_mul_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr ha)]

private lemma clearFour (a b c d : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∃ L A B C D : ℕ, 0 < L ∧ (A : ℚ) = L * a ∧ (B : ℚ) = L * b ∧
      (C : ℚ) = L * c ∧ (D : ℚ) = L * d := by
  obtain ⟨r, p, hr, hp⟩ := clearOne a ha
  obtain ⟨s, q, hs, hq⟩ := clearOne b hb
  obtain ⟨t, u, ht, hu⟩ := clearOne c hc
  obtain ⟨v, w, hv, hw⟩ := clearOne d hd
  refine ⟨r*s*t*v, p*s*t*v, r*q*t*v, r*s*u*v, r*s*t*w, by positivity, ?_, ?_, ?_, ?_⟩
  all_goals push_cast
  · rw [hp]; ring
  · rw [hq]; ring
  · rw [hu]; ring
  · rw [hw]; ring

/-- One common dilation respects both the strict pair-sum comparison
and the homogeneous relation. Fermat eliminates the only possible zero. -/
private lemma toNaturals (flt : FermatLastTheoremFor 5) (a b c d : ℚ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (hlt : a + b < c + d) (he : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    ∃ A B C D : ℕ, A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧ A + B < C + D ∧
      A ^ 5 + B ^ 5 = C ^ 5 + D ^ 5 := by
  obtain ⟨L, A, B, C, D, hL, eA, eB, eC, eD⟩ :=
    clearFour a b c d ha.le hb hc.le hd.le
  have hL' : 0 < (L : ℚ) := by exact_mod_cast hL
  have hA : A ≠ 0 := by
    have : 0 < (A : ℚ) := eA.symm ▸ mul_pos hL' ha
    exact Nat.ne_of_gt (by exact_mod_cast this)
  have hC : C ≠ 0 := by
    have : 0 < (C : ℚ) := eC.symm ▸ mul_pos hL' hc
    exact Nat.ne_of_gt (by exact_mod_cast this)
  have hD : D ≠ 0 := by
    have : 0 < (D : ℚ) := eD.symm ▸ mul_pos hL' hd
    exact Nat.ne_of_gt (by exact_mod_cast this)
  have cmp : (A : ℚ) + B < C + D := by
    rw [eA, eB, eC, eD, ← mul_add, ← mul_add]
    exact mul_lt_mul_of_pos_left hlt hL'
  have col : (A : ℚ) ^ 5 + B ^ 5 = C ^ 5 + D ^ 5 := by
    rw [eA, eB, eC, eD, mul_pow, mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add, he]
  have eq : A ^ 5 + B ^ 5 = C ^ 5 + D ^ 5 := by exact_mod_cast col
  refine ⟨A, B, C, D, hA, ?_, hC, hD, by exact_mod_cast cmp, eq⟩
  rintro rfl
  apply flt C D A hC hD hA
  simpa using eq.symm

private lemma distinctPairs (A B C D : ℕ) (hlt : A + B < C + D) :
    ({A, B} : Multiset ℕ) ≠ {C, D} := by
  intro h
  have eq := congrArg Multiset.sum h
  simp only [Multiset.sum_pair] at eq
  exact hlt.ne eq

private lemma twoWays (A B C D : ℕ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hlt : A + B < C + D) (he : A ^ 5 + B ^ 5 = C ^ 5 + D ^ 5) :
    ∃ S : Finset (Multiset ℕ), 2 ≤ S.card ∧
      ∀ L ∈ S, Multiset.card L = 2 ∧ 0 ∉ L ∧ (L.map (· ^ 5)).sum = A ^ 5 + B ^ 5 := by
  refine ⟨{{A, B}, {C, D}}, (Finset.card_pair (distinctPairs A B C D hlt)).ge, ?_⟩
  intro L hL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with rfl | rfl
  · simp [Ne.symm hA, Ne.symm hB]
  · simp [Ne.symm hC, Ne.symm hD, he]

open Taxicab

/-- On a rational fibre t the equation is a plane quartic, quadratic in
the two squares. Only the x-coordinate is constrained, in a closed
interval. No sign, size, integrality or parity condition on y is needed. -/
def H1 : Prop :=
  ∃ t x y : ℚ, 0 < t ∧ t < 1 ∧ 0 ≤ x ∧ x ≤ t ∧
    5 * t * (t ^ 2 + x ^ 2) ^ 2 - 5 * (1 + y ^ 2) ^ 2 = 4 * (t ^ 5 - 1)

/-- Exclude the endpoint x = t after clearing denominators. -/
def H2 : Prop := FermatLastTheoremFor 5

theorem main : H1 → H2 → OMA.R_Taxicab_taxicab_for_5_2_n_R1.H1 := by
  classical
  rintro ⟨t, x, y, ht, hu, hx, hxt, he⟩ flt
  obtain ⟨ha, hb, hc, hd, hlt, hpow⟩ := recover t x y ht hu hx hxt he
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hsum, eq⟩ :=
    toNaturals flt _ _ _ _ ha hb hc hd hlt hpow
  have hex : ∃ z : ℕ, IsTaxicabFor' 5 2 2 z :=
    ⟨A ^ 5 + B ^ 5, twoWays A B C D hA hB hC hD hsum eq⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hz => Nat.find_min' hex hz⟩

end OMA.R_Taxicab_taxicab_for_5_2_n_R1_H1_R1

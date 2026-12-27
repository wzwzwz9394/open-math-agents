import OMAStatements.S_mo_513367

open OMA.S_mo_513367 Polynomial UniqueFactorizationMonoid FreeAbelianGroup

variable {K : Type} [Field K]

open Classical in
theorem i (p : K[X]) : (finiteFactors p).map Subtype.val = normalizedFactors p := by
  simp [finiteFactors, Multiset.map_pmap, Multiset.pmap_eq_map]

theorem j (v : Point K) : divisorDegree (of v) = pointDegree v := lift_apply_of ..

theorem k {p : K[X]} (h : p ≠ 0) : divisorDegree (finiteZeros p) = p.natDegree := by
  classical
  rw [← natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (prod_normalizedFactors h)), natDegree_multiset_prod _ (zero_notMem_normalizedFactors _), ← i p]
  simp [finiteZeros, j, map_multiset_sum, pointDegree, Function.comp_def]

-- A principal divisor has degree 0; conversely the divisor of a monic irreducible p is [p] - deg p [infinity], which
-- forces a p = (a infinity)^(deg p), and F is then determined on all divisors by translation.
theorem OMA.solution : type_of% @OMA.S_mo_513367.main := by
  intro K _ _ a F
  refine ⟨fun ⟨z, r, t⟩ => ?_, fun ⟨c, e, f⟩ => ⟨by simp [f], fun D g h => ?_, fun D v => by simp [f, zpow_add₀ c, e v, j]⟩⟩
  · have n (n : ℕ) : F (n • of none) = a none ^ n := by induction n <;> simp_all [succ_nsmul, pow_succ]
    have c : a none ≠ 0 := fun h => by simpa [z, h] using t (-of none) none
    have e v : a v = a none ^ pointDegree v := by
      cases v with
      | none => simp [pointDegree]
      | some p =>
        classical
        have u := Multiset.map_injective (Subtype.val_injective (p := fun p : K[X] => Irreducible p ∧ p.Monic))
        have b : finiteFactors p.1 = {p} := u (by simp [i, normalizedFactors_irreducible p.2.1, p.2.2.normalize_eq_self])
        have d : finiteFactors (1 : K[X]) = 0 := u (by simp [i])
        have x := r (p.1.natDegree • of none) _ (RatFunc.algebraMap_ne_zero p.2.1.ne_zero)
        have y := t 0 (some p)
        simp_all [principalDivisor, finiteZeros, pointDegree]
    have m E : ∀ D, F (D + E) = F D * a none ^ divisorDegree E := by
      induction E using FreeAbelianGroup.induction_on with
      | zero => simp
      | of v => simp [t, e v, j]
      | neg v h => exact fun D => by rw [map_neg, zpow_neg, eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ c), ← h, neg_add_cancel_right]
      | add x y i j => exact fun D => by rw [← add_assoc, j, i, map_add, zpow_add₀ c, mul_assoc]
    exact ⟨c, e, fun D => by simpa [z] using m D 0⟩
  · simp [f, principalDivisor, k, RatFunc.num_ne_zero h, g.denom_ne_zero, RatFunc.intDegree, j, pointDegree]

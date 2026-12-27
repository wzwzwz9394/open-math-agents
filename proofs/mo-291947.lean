import OMAStatements.S_mo_291947
import Mathlib

section
open OMA.S_mo_291947 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_291947.main := by
  refine ⟨fun n => ⟨by simp [Kfilt], fun k => Ideal.span_singleton_le_span_singleton.2 ⟨_, pow_succ _ _⟩,
    by simp [Kfilt, ← map_pow]⟩, fun n k hk => ?_, fun n a b => ?_, fun n l => by omega⟩
  · have hmem : ∀ m ≤ n + 1, ∀ p, (∀ j < m, p.coeff j = 0) ↔ Ideal.Quotient.mk _ p ∈ Kfilt n m :=
      fun m hm p => by
        rw [← X_pow_dvd_iff, ← Ideal.mem_span_singleton, ← Ideal.mem_quotient_iff_mem
          (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hm)), Ideal.map_span, Set.image_singleton,
          map_pow]
        rfl
    refine ⟨(Submodule.quotEquivOfEq _ _ ?_).trans
      (((((Ideal.span {(X : ℤ[X]) ^ (n + 1)}).restrictScalars ℤ).liftQ (lcoeff ℤ k)
        fun p hp => X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 hp) k (by omega)).comp
          ((Kfilt n k).restrictScalars ℤ).subtype).quotKerEquivOfSurjective fun c =>
        ⟨⟨_, (hmem k (by omega) (.monomial k c)).1 fun j hj => coeff_monomial_of_ne c hj.ne⟩,
          coeff_monomial_same k c⟩)⟩
    ext ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ p ∈ Kfilt n (k + 1) ↔ p.coeff k = 0
    rw [← hmem _ (by omega), Nat.forall_lt_succ_right]
    exact and_iff_right ((hmem k (by omega) p).2 hx)
  · have h : ∀ c, ∀ m ≤ n, (chPoly n c).coeff m =
        PowerSeries.coeff m (PowerSeries.rescale c (PowerSeries.exp ℚ)) := fun c m hm => by
      simp [chPoly, hm, ← div_eq_mul_inv]
    rw [Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro j hj
    rw [coeff_sub, coeff_mul, h _ j (by omega), ← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.coeff_mul,
      sub_eq_zero]
    exact Finset.sum_congr rfl fun x hx => by
      simp at hx
      rw [h a, h b] <;> omega

end

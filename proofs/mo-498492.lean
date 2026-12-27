import OMAStatements.S_mo_498492

-- S: the fibers are {e, -e}; K: omegaParams is an open surjective homomorphism with finite kernel, so a covering.
-- Lifts are then determined by their value at 1; for the parity obstruction pull the curve back along z ↦ z²
-- and compare the two lifts at -1.
open OMA.S_mo_498492 in
theorem OMA.solution : type_of% @OMA.S_mo_498492.main := by
  have S (x e : ℂˣ × ℂˣ) : omegaParams x = omegaParams e ↔ x = e ∨ x = (-e.1, -e.2) := by
    simp [omegaParams, Prod.ext_iff, Units.ext_iff, div_eq_div_iff]
    grind [Units.ne_zero]
  have O : Function.Surjective omegaParams := fun (k, l) =>
    let ⟨b, h⟩ := (Complex.isQuotientCoveringMap_npow 2).surjective (l / k)
    ⟨(k * b, b), by simp_all [omegaParams, mul_assoc, ← sq]⟩
  have K : IsCoveringMap omegaParams := by
    let q := (divMonoidHom (α := ℂˣ)).prod mulMonoidHom
    have : SecondCountableTopology ℂˣ := Units.isEmbedding_val₀.secondCountableTopology
    have c : Continuous q := continuous_div'.prodMk continuous_mul
    exact (((q.isOpenMap_of_sigmaCompact O c).isQuotientMap c O).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
     ((Set.toFinite {1, (-1, -1)}).subset fun e h => (S e 1).1 (h.trans (map_one q).symm)).isDiscrete).isCoveringMap
  have P (e : ℂˣ × ℂˣ) (z : ℂˣ) (r t : ℤ) : omegaParams (e.1 * z ^ r, e.2 * z ^ t) =
      ((omegaParams e).1 * z ^ (r - t), (omegaParams e).2 * z ^ (r + t)) := by
    simp [omegaParams, mul_mul_mul_comm, zpow_sub, zpow_add, div_eq_mul_inv, mul_comm]
  have : ContinuousNeg ℂˣ := ⟨by simpa using continuous_const_mul (-1 : ℂˣ)⟩
  refine ⟨K, fun p => ?_, fun F c => ⟨fun h => ?_, ?_⟩, fun k l m n => ⟨fun ⟨s, c, h⟩ => ?_, fun ⟨r, h⟩ => ?_⟩⟩
  · obtain ⟨e, rfl⟩ := O p
    exact ⟨e, by simp [Prod.ext_iff, Units.ext_iff, self_eq_neg], (S · e)⟩
  · have h : omegaParams ∘ F = omegaParams ∘ .swap := funext fun e => (h e).trans (by simp [omegaParams, mul_comm])
    exact ((S _ _).1 (congrFun h 1)).imp (K.eq_of_comp_eq c (by fun_prop) h 1) (K.eq_of_comp_eq c (by fun_prop) (h.trans (by ext <;> simp [omegaParams])) 1)
  · rintro (rfl | rfl) e <;> simp [omegaParams, mul_comm]
  · have := K.eq_of_comp_eq (g₁ := fun z => s (z ^ 2)) (g₂ := fun z => ((s 1).1 * z ^ (m + n), (s 1).2 * z ^ (n - m))) (by fun_prop) (by fun_prop) (funext fun z => by simp [h, P]; constructor <;> group) 1 (by simp)
    have := congr(($this (-1)).1)
    by_contra o
    simp [neg_one_zpow_eq_ite, o, Units.ext_iff, self_eq_neg] at this
  · obtain rfl : n = r + r - m := by omega
    obtain ⟨e, i⟩ := O (k, l)
    exact ⟨fun z => (e.1 * z ^ r, e.2 * z ^ (r - m)), by fun_prop, by simp [P, i, add_sub_assoc]⟩

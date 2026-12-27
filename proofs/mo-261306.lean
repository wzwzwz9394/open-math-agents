import OMAStatements.S_mo_261306
open OMA.S_mo_261306 TensorProduct MonoidAlgebra

-- Slicing the comultiplication by the coordinate functional at g shows that x in B forces (coefficient of g in x) * g in B.
theorem OMA.solution : type_of% @OMA.S_mo_261306.main := by
  classical
  have C {k G : Type} [Field k] [Group G] {B : Subalgebra k (MonoidAlgebra k G)} {S : Submonoid G} (h : ∀ x, x ∈ B ↔ (↑x.coeff.support : Set G) ⊆ (S : Set G)) : IsLeftCoideal k G B := by
    intro b i
    rw [← sum_coeff_single b, Finsupp.sum, map_sum]
    exact Submodule.sum_mem _ fun g j => ⟨(⟨single g 1, (h _).2 (by simpa using (h b).1 i j)⟩ : B.toSubmodule) ⊗ₜ single g (b.coeff g), by simp [comul_single]⟩
  refine ⟨fun k G _ _ B => ⟨fun h => ⟨B.toSubmonoid.comap (of k G), fun x => ⟨fun i g j => ?_, fun i => ?_⟩⟩, fun ⟨S, h⟩ => C h⟩, ?E, ?T, fun G _ _ S g h => S.powers_le.2 h (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers g))), fun k _ => let ⟨B, h, i⟩ := ?E k _ (AddSubmonoid.nonneg ℤ).toSubmonoid; ⟨B, h, fun ⟨H, j⟩ => absurd (?T k _ _ H.toSubmonoid fun x => (i x).symm.trans (j x)) ?_⟩⟩
  · obtain ⟨t, h⟩ := h x i
    let e : MonoidAlgebra k G →ₗ[k] k := Finsupp.lapply g ∘ₗ (coeffLinearEquiv k).toLinearMap
    let q : _ →ₗ[k] MonoidAlgebra k G := TensorProduct.lift (LinearMap.smulRightₗ e)
    have a : q ∘ₗ Coalgebra.comul = e.smulRight (single g (1 : k)) := by
      ext m
      by_cases m = g <;> simp_all [q, e]
    have b t : q (TensorProduct.map B.toSubmodule.subtype .id t) ∈ B := by
      induction t with
      | zero => simp
      | tmul x => exact B.smul_mem x.2 _
      | add _ _ a b => simpa using B.add_mem a b
    have := B.smul_mem (b t) (x.coeff g)⁻¹
    rw [h, show q _ = _ from congr($a x)] at this
    simpa [e, smul_smul, Finsupp.mem_support_iff.1 j] using this
  · rw [← sum_coeff_single x]
    exact sum_mem fun g j => by simpa using B.smul_mem (i j) (x.coeff g)
  · refine fun k G _ _ S => ⟨(supported k k (S : Set G)).toSubalgebra (by simp [mem_supported, one_def]) fun x y i j g l => ?_, C fun _ => .rfl, fun _ => .rfl⟩
    obtain ⟨a, u, b, v, rfl⟩ := Finset.mem_mul.1 (support_coeff_mul_subset x y l)
    exact S.mul_mem (i u) (j v)
  · intro k G _ _ S T h
    ext g
    simpa using h (single g 1)
  · intro e
    have b := H.toSubmonoid.mem_carrier.2 (H.inv_mem (e ▸ (by decide : (0 : ℤ) ≤ 1) : Multiplicative.ofAdd (1 : ℤ) ∈ H.toSubmonoid))
    rw [← e] at b
    exact absurd b (by decide : ¬(0 : ℤ) ≤ -1)

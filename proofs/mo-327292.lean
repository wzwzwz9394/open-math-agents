import OMAStatements.S_mo_327292
import Mathlib

open OMA.S_mo_327292 in
theorem OMA.solution : type_of% @OMA.S_mo_327292.main := by
  constructor
  · intro k _ A₁ A₀ B₁ B₀ _ _ _ _ _ _ _ _ dA dB
    refine ⟨by ext; simp,
      ⟨TensorProduct.quotientTensorQuotientEquiv _ _ ≪≫ₗ Submodule.quotEquivOfEq _ _ ?_⟩,
      ⟨LinearEquiv.ofInjective _ (TensorProduct.map_injective_of_flat_flat _ _
          (LinearMap.ker dA).injective_subtype (LinearMap.ker dB).injective_subtype) ≪≫ₗ
        LinearEquiv.ofEq _ _ (le_antisymm (LinearMap.range_le_ker_iff.2 (by ext <;> simp))
          fun x hx => ?_)⟩⟩
    · rw [LinearMap.range_coprod, LinearMap.rTensor_range, LinearMap.lTensor_range]; rfl
    · simp at hx
      obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact A₁ (LinearMap.exact_subtype_ker_map dB) x).1 hx.1
      obtain ⟨w, rfl⟩ := (Module.Flat.rTensor_exact _ (LinearMap.exact_subtype_ker_map dA) y).1
        (Module.Flat.lTensor_preserves_injective_linearMap (M := A₀) _
          (LinearMap.ker dB).injective_subtype (by simpa [← LinearMap.comp_apply] using hx.2))
      exact ⟨w, by simp [← LinearMap.comp_apply]⟩
  · have hc : kD1.comp kD2 = 0 := LinearMap.ext_ring rfl
    have hl := LinearMap.range_le_ker_iff.2 hc
    let f : LinearMap.ker kD1 →ₗ[ℤ] ZMod 2 := ⟨⟨fun p => (p.1.1 : ZMod 2), by simp⟩, by simp⟩
    have e := Function.Exact.linearEquivOfSurjective (f := kD2.codRestrict _ fun n => hl ⟨n, rfl⟩)
      (g := f) ?_ fun c => let ⟨n, hn⟩ := ZMod.intCast_surjective c
        ⟨⟨(n, -n), show 2 * n + 2 * -n = 0 by ring⟩, hn⟩
    · exact ⟨hc, hl, ⟨e⟩, @not_subsingleton _ e.symm.injective.nontrivial, fun _ _ => by simp⟩
    rintro ⟨⟨a, b⟩, h : 2 * a + 2 * b = 0⟩
    refine ⟨fun h0 => ?_, fun ⟨n, hn⟩ => hn ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨n, rfl⟩⟩
    obtain ⟨n, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).1 h0
    exact ⟨n, Subtype.ext (Prod.ext rfl (show -2 * n = b by omega))⟩

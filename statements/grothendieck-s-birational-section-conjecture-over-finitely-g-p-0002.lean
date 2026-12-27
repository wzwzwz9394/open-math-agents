import Mathlib

namespace OMA.S_grothendieck_s_birational_section_conjecture_over_finitely_g_p_0002

open IsLocalRing

/-- 原题 (a) 的必要条件。E 是嵌入 Ω 的 K 的代数闭包，V 上的标量塔表示
K ⊆ V ⊆ L。若截面落在 W 的分解群且 V 的剩余域在 K 上代数，则截面的像
正规化惯性群且与它交平凡。剩余域嵌入 Γ 的不动域，次数整除 Γ 的指数。
当 Γ 为整个绝对 Galois 群时，剩余域就是 K。 -/
theorem main :
    ∀ (K L E Ω : Type) [Field K] [CharZero K] [Field L] [Field E] [Field Ω]
      [Algebra K L] [Algebra K E] [IsAlgClosure K E]
      [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
      (i : E →ₐ[K] Ω) (Γ : OpenSubgroup (E ≃ₐ[K] E)) (s : Γ →* (Ω ≃ₐ[L] Ω))
      (V : ValuationSubring L) [Algebra K V] [IsScalarTower K V L]
      [Algebra.IsAlgebraic K (ResidueField V)] (W : ValuationSubring Ω),
      W.comap (algebraMap L Ω) = V →
      (∀ (γ : Γ) (x : E), s γ (i x) = i (γ.val x)) →
      s.range ≤ W.decompositionSubgroup L →
      let I := (W.inertiaSubgroup L).map (W.decompositionSubgroup L).subtype
      s.range ≤ Subgroup.normalizer I ∧ Disjoint s.range I ∧
      Nonempty (ResidueField V →ₐ[K] ↥(IntermediateField.fixedField Γ.toSubgroup)) ∧
      FiniteDimensional K (ResidueField V) ∧
      Module.finrank K (ResidueField V) ∣ Γ.toSubgroup.index ∧
      (Γ = ⊤ → Function.Bijective (algebraMap K (ResidueField V))) := by sorry

end OMA.S_grothendieck_s_birational_section_conjecture_over_finitely_g_p_0002

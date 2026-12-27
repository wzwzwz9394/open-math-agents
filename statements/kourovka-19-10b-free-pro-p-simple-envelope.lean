import Mathlib

namespace OMA.S_kourovka_19_10b_free_pro_p_simple_envelope

/-- Kourovka 19.10(b) 的必要条件。对任意拓扑有限生成的非平凡真紧开 pro-p 子群 F，
若包络拓扑单且紧生成，则 F 的有限多个开子群上存在连续自同构，其某个共同的
p 幂次迭代都是内自同构，且所有定义域内的共同向前不变集至多包含单位元。 -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [T2Space G] (F : Subgroup G),
      F ≠ ⊥ → F ≠ ⊤ → IsOpen (F : Set G) → IsCompact (F : Set G) →
      (∀ V : OpenNormalSubgroup F, ∃ d : ℕ, Nat.card (F ⧸ V.toSubgroup) = p ^ d) →
      (∃ B : Set G, B.Finite ∧ B ⊆ (F : Set G) ∧ F ≤ (Subgroup.closure B).topologicalClosure) →
      (∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → N = ⊥ ∨ N = ⊤) →
      (∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤) →
      ∃ (n k : ℕ) (U : Fin n → OpenSubgroup F) (φ : ∀ i, U i ≃ₜ* U i),
        (∀ i, ∃ u : U i, ∀ x : U i, (φ i)^[p ^ k] x = u * x * u⁻¹) ∧
        ∀ X : Set F, (∀ i, X ⊆ (U i : Set F) ∧
          ∀ x : U i, x.val ∈ X → (φ i x).val ∈ X) → X ⊆ {1} := by sorry

end OMA.S_kourovka_19_10b_free_pro_p_simple_envelope

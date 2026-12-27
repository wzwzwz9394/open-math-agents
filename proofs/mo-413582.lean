import OMAStatements.S_mo_413582

open OMA.S_mo_413582 Submodule

-- k: a nonzero vector lies on exactly one line. So a homogeneous h on the tautological bundle has one value F h H v at v
-- (0 at v = 0), which gives the equivalence. The characteristic polynomial is the minimal polynomial of the root, hence divisible by f.
theorem OMA.solution : type_of% @OMA.S_mo_413582.main := by
  have k K V [Field K] [AddCommGroup V] [Module K V] (v : V) (h : v ≠ 0) : ∃! L : Projectivization K V, v ∈ L.submodule := by
    refine ⟨.mk K v h, mem_span_singleton_self v, fun L m => ?_⟩
    induction L with | h w j =>
    exact ((Projectivization.mk_eq_mk_iff' K v w h j).2 (mem_span_singleton.1 m)).symm
  refine ⟨k, fun K V _ _ _ g => ⟨⟨fun h => g.exists_eq_smul_id_of_forall_notLinearIndependent fun v => ?_, fun ⟨a, e⟩ p => by simp [e, p.1.1.submodule.smul_mem a p.2]⟩, fun h => ?_, by simp +contextual⟩, fun V _ _ => ?_, fun A _ _ f h => ?_⟩
  · by_cases j : v = 0
    · simp [j, linearIndependent_fin2]
    · simpa [LinearIndependent.pair_iff' j, mem_span_singleton] using h ⟨(.mk K v j, v), mem_span_singleton_self v⟩
  · ext v
    by_cases j : v = 0
    · simp [j]
    · have ⟨L, m, _⟩ := k K V v j
      exact h ⟨(L, v), m⟩
  · have f (h : Taut ℂ V → ℝ) (H : ∀ p q, ∀ c : ℂ, q.1.1 = p.1.1 → q.1.2 = c • p.1.2 → h q = ‖c‖ ^ 2 * h p) v : ∃ r, (v = 0 → r = 0) ∧ ∀ p, p.1.2 = v → h p = r := by
      by_cases j : v = 0
      · exact ⟨0, fun _ => rfl, fun p e => by simpa using H p p 0 rfl (by simp [e, j])⟩
      · have ⟨L, m, u⟩ := k ℂ V v j
        exact ⟨h ⟨(L, v), m⟩, (absurd · j), fun p e => by simpa using H ⟨(L, v), m⟩ p 1 (u _ (e ▸ p.2)) (by simp [e])⟩
    choose F a b using f
    refine ⟨⟨fun h => ⟨F h.1 h.2, fun c v => ?_⟩, fun F => ⟨fun p => F.1 p.1.2, fun _ _ _ _ e => by simp [e, F.2]⟩, fun h => Subtype.ext (funext fun p => (b _ h.2 _ p rfl).symm), fun E => Subtype.ext (funext fun v => ?_)⟩, fun h p => (b _ h.2 _ p rfl).symm⟩ <;>
    by_cases j : v = 0
    · simp [a, j]
    · have ⟨L, m, _⟩ := k ℂ V v j
      rw [← b _ h.2 v ⟨(L, v), m⟩ rfl, ← b _ h.2 (c • v) ⟨(L, c • v), L.submodule.smul_mem c m⟩ rfl]
      exact h.2 _ _ c rfl rfl
    · simpa [a, j] using (E.2 0 0).symm
    · have ⟨L, m, _⟩ := k ℂ V v j
      exact (b _ _ v ⟨(L, v), m⟩ rfl).symm
  · let b := AdjoinRoot.powerBasis' h
    refine ⟨b.basis, b.basis_eq_pow, Polynomial.eq_of_monic_of_dvd_of_natDegree_le h (Matrix.charpoly_monic _) (AdjoinRoot.mk_eq_zero.1 ?_) (by simp)⟩
    rw [← AdjoinRoot.aeval_eq]
    erw [charpoly_leftMulMatrix b]
    exact minpoly.aeval _ _

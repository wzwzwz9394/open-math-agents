import OMAStatements.S_mo_287437
open Metric Submodule
-- x ↦ (projection of x to ker L, L x) is a closed embedding, so f is proper on balls and f(S) is closed;
-- a finite net of c(S) then controls all projections by convexity of the ball around 0 missed by f(S).
theorem OMA.solution : type_of% @OMA.S_mo_287437.main := fun E F _ _ _ _ _ _ L c n l i j => by
  have f : Continuous fun x => L x + c x := by fun_prop
  let G := (LinearMap.ker (L : E →ₗ[ℝ] F)).orthogonalProjectionOnto.prod L
  have ⟨C, g⟩ := G.antilipschitz_of_injective_of_isClosed_range ((injective_iff_map_eq_zero G).2 fun x h => by
      simp [G] at h
      exact inner_self_eq_zero.1 (h.1 x h.2)) (by
      rw [show Set.range G = Prod.snd ⁻¹' Set.range L from Set.ext fun ⟨m, y⟩ => ⟨fun ⟨x, h⟩ => ⟨x, congr($h.2)⟩, fun ⟨x, h⟩ => ⟨x + m - (G x).1, by
        have (v : LinearMap.ker (L : E →ₗ[ℝ] F)) : L v = 0 := v.2
        simp [G, this, h, -coe_orthogonalProjectionOnto_apply]⟩⟩]
      exact l.preimage continuous_snd)
  have P : ∀ r K, IsCompact K → IsCompact (closedBall 0 r ∩ {x | L x + c x ∈ K}) := fun r K k =>
    ((g.isClosedEmbedding G.uniformContinuous).isCompact_preimage ((isCompact_closedBall 0 r).prod ((k.prod (j r)).image continuous_sub))).of_isClosed_subset
      (isClosed_closedBall.inter (k.isClosed.preimage f)) fun x h => ⟨mem_closedBall_zero_iff.2 ((norm_orthogonalProjectionOnto_apply_le _ x).trans (mem_closedBall_zero_iff.1 h.1)), (_, c x), ⟨h.2, subset_closure ⟨x, h.1, rfl⟩⟩, by simp [G]⟩
  have Q : IsCompact {x | L x + c x = 0} ↔ Bornology.IsBounded {x | L x + c x = 0} := ⟨fun h => h.isBounded, fun h => by
    have ⟨r, h⟩ := h.subset_closedBall 0
    simpa [Set.inter_eq_right.2 h] using P r {0} isCompact_singleton⟩
  refine ⟨P, Q, fun S a b d => ?_, fun h => ?_⟩
  · have ⟨r, o⟩ := b.subset_closedBall 0
    have z : IsClosed ((fun x => L x + c x) '' S) := (CompactlyGeneratedSpace.isClosed_iff_of_t2 _).2 fun K k => by
      rw [← Set.image_inter_preimage]
      exact (((P r K k).of_isClosed_subset (a.inter (k.isClosed.preimage f)) fun x h => ⟨o h.1, h.2⟩).image f).isClosed
    have ⟨δ, p, q⟩ := isOpen_iff.1 z.isOpen_compl 0 (by simpa using d)
    have ⟨T, t, u⟩ := totallyBounded_iff.1 (j r).totallyBounded δ p
    refine ⟨span ℝ T, .span_of_finite ℝ t, fun W V _ _ w v s m x h e => q ?_ ⟨x, h, rfl⟩⟩
    have ⟨y, hy, k⟩ := Set.mem_iUnion₂.1 (u (subset_closure ⟨x, o h, rfl⟩))
    have k (W : Submodule ℝ F) [FiniteDimensional ℝ W] (w : span ℝ T ≤ W) : c x - W.starProjection (c x) ∈ ball 0 δ :=
      mem_ball_zero_iff.2 ((starProjection_minimal _).trans_lt ((ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩ ⟨y, w (subset_span hy)⟩).trans_lt (by simpa [dist_eq_norm] using k)))
    convert convex_ball 0 δ (k W w) (k V v) (sub_nonneg.2 m.2) m.1 (by ring) using 1
    linear_combination (norm := module) e
  · rw [Q] at h
    exact ⟨by simpa [isBounded_iff_forall_norm_le] using h, fun t => h (t.eventually_ne_cobounded 0)⟩

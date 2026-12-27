import OMAReductions.R_mo_196319_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

theorem OMA.solution : OMA.R_mo_196319_R1_H4_R1_H3_R1.H1 := by
  classical
  rintro F hF ⟨K, -, hK8, hK, hFK⟩
  have hO : ∀ p ∈ F \ K, ∀ k : K, dist k.1 p = 1 := fun p hp k => (dist_comm _ _).trans (hFK p hp k k.2)
  have key : ∀ a ∈ F \ K, ∀ b ∈ F \ K, ∀ c ∈ F \ K, dist a b = 1 → dist a c = 1 → b = c := by
    intro a ha b hb c hc hab hac
    by_contra hne
    have I : ∀ x y, dist x a = 1 → dist y a = 1 → inner ℝ (x - a) (y - a) = 1 - dist x y ^ 2 / 2 :=
      fun x y hx hy => by
        rw [dist_eq_norm] at hx hy ⊢
        rw [← sub_sub_sub_cancel_right x y a, norm_sub_sq_real, hx, hy]
        ring
    have hba := (dist_comm b a).trans hab
    have hca := (dist_comm c a).trans hac
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1
      fun h : LinearIndependent ℝ (Sum.elim (fun k : K => k.1 - a) ![b - a, c - a]) => by
        simpa [hK8] using h.fintype_card_le_finrank
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have T : ∀ y, dist y a = 1 → ∑ k : K, g (.inl k) * (1 - dist k.1 y ^ 2 / 2) +
        (g (.inr 0) * (1 - dist b y ^ 2 / 2) + g (.inr 1) * (1 - dist c y ^ 2 / 2)) = 0 :=
      fun y hy => by
        simpa only [inner_add_left, sum_inner, real_inner_smul_left, inner_zero_left,
          I _ y (hO a ha _) hy, I b y hba hy, I c y hca hy] using
          congrArg (fun v => inner ℝ v (y - a)) hg
    have hk : ∀ k' : K, g (.inl k') = -(∑ k : K, g (.inl k) + g (.inr 0) + g (.inr 1)) :=
      fun k' => by
        have h2 : ∀ k : K, g (.inl k) * (1 - dist k.1 k' ^ 2 / 2) =
            g (.inl k) / 2 + if k' = k then g (.inl k) / 2 else 0 := fun k => by
          split_ifs with h
          · subst h; rw [dist_self]; ring
          · rw [hK _ k.2 _ k'.2 fun e => h (Subtype.ext e.symm)]; ring
        have := T k' (hO a ha k')
        simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          ← Finset.sum_div, hFK b hb _ k'.2, hFK c hc _ k'.2] at this
        linarith
    have hG := Fintype.sum_congr _ _ hk
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hK8, nsmul_eq_mul,
      Nat.cast_ofNat] at hG
    have Tb := T b hba
    have Tc := T c hca
    simp only [hO b hb, hO c hc, dist_self, ← Finset.sum_mul] at Tb Tc
    rw [dist_comm c b] at Tb
    have hd := hF b (Finset.mem_sdiff.1 hb).1 c (Finset.mem_sdiff.1 hc).1
    have h2 : g (.inr 0) = g (.inr 1) := by nlinarith [pow_pos (dist_pos.2 hne) 2]
    have h3 : g (.inr 0) = 0 := by nlinarith [pow_le_one₀ (n := 2) dist_nonneg hd]
    rcases i with k | j
    · exact hi (by linarith [hk k])
    · exact hi (by fin_cases j <;> simp [h3, ← h2])
  have e : K ⊕ Bool ≃ Fin 10 := Fintype.equivOfCardEq (by simp [hK8])
  refine ⟨fun x => e (if h : x ∈ K then .inl ⟨x, h⟩ else
    .inr (decide (∃ y ∈ F \ K, dist x y = 1 ∧ WellOrderingRel y x))), fun x hx y hy hxy => ?_⟩
  simp only [Ne, e.apply_eq_iff_eq]
  split_ifs with h h' h' <;> try rintro ⟨⟩
  · simp at hxy
  have hx' := Finset.mem_sdiff.2 ⟨hx, h⟩
  have hy' := Finset.mem_sdiff.2 ⟨hy, h'⟩
  simp only [Sum.inr.injEq, decide_eq_decide]
  rcases trichotomous_of WellOrderingRel x y with r | rfl | r
  · exact fun t => (t.2 ⟨x, hx', by rwa [dist_comm], r⟩).elim fun w ⟨hw, hxw, hr⟩ =>
      asymm_of _ r (key x hx' y hy' w hw hxy hxw ▸ hr)
  · simp at hxy
  · exact fun t => (t.1 ⟨y, hy', hxy, r⟩).elim fun w ⟨hw, hyw, hr⟩ =>
      asymm_of _ r (key y hy' x hx' w hw (by rwa [dist_comm]) hyw ▸ hr)

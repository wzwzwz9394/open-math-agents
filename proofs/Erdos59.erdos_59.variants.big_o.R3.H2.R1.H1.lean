import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R3_H2_R1

/-! A projection bound by splitting a family at a varying edge. -/

open Finset Real SimpleGraph

namespace CutProjection

private lemma mix {a b x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hz : x + y ≤ z) :
    a * (log x - log a) + b * (log y - log b) ≤
      (a + b) * (log z - log (a + b)) := by
  have ht := add_pos ha hb
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show x / a ∈ Set.Ioi (0 : ℝ) from div_pos hx ha)
    (show y / b ∈ Set.Ioi (0 : ℝ) from div_pos hy hb)
    (div_pos ha ht).le (div_pos hb ht).le (by rw [← add_div, div_self ht.ne'])
  simp only [smul_eq_mul] at h
  rw [show a / (a + b) * (x / a) + b / (a + b) * (y / b) =
    (x + y) / (a + b) by field_simp] at h
  have k := h.trans (Real.log_le_log (div_pos (add_pos hx hy) ht)
    (div_le_div_of_nonneg_right hz ht.le))
  rw [log_div hx.ne' ha.ne', log_div hy.ne' hb.ne',
    log_div ((add_pos hx hy).trans_le hz).ne' ht.ne'] at k
  field_simp at k
  linarith

variable {n : ℕ}

private def cut (c : Fin n → Bool) : SimpleGraph (Fin n) where
  Adj u v := c u ≠ c v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

noncomputable section
open scoped Classical

private def size (s : Finset (SimpleGraph (Fin n))) (c : Fin n → Bool) : ℝ :=
  (s.image fun G => G ⊓ cut c).card

private def score (s : Finset (SimpleGraph (Fin n))) (c : Fin n → Bool) : ℝ :=
  s.card * (2 * log (size s c) - log s.card)

private lemma pos {s : Finset (SimpleGraph (Fin n))} (hs : s.Nonempty)
    (c : Fin n → Bool) : 0 < size s c := by
  unfold size
  exact_mod_cast card_pos.mpr (hs.image _)

private lemma bound (s : Finset (SimpleGraph (Fin n))) :
    0 ≤ ∑ c, score s c := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : 1 < s.card
    · obtain ⟨G, hG, J, hJ, hne⟩ := one_lt_card.mp h
      obtain ⟨u, v, hu, hv⟩ : ∃ u v, (∃ K ∈ s, K.Adj u v) ∧ (∃ K ∈ s, ¬ K.Adj u v) := by
        by_contra! hn
        apply hne
        ext u v
        exact ⟨fun e => hn u v ⟨G, hG, e⟩ J hJ, fun e => hn u v ⟨J, hJ, e⟩ G hG⟩
      obtain ⟨K, hk, e⟩ := hu
      obtain ⟨L, hl, f⟩ := hv
      let p := fun M : SimpleGraph (Fin n) => M.Adj u v
      let A := s.filter p
      let B := s.filter (fun M => ¬ p M)
      have hA : A.Nonempty := ⟨K, mem_filter.mpr ⟨hk, e⟩⟩
      have hB : B.Nonempty := ⟨L, mem_filter.mpr ⟨hl, f⟩⟩
      have ia := ih A (filter_ssubset.mpr ⟨L, hl, f⟩)
      have ib := ih B (filter_ssubset.mpr ⟨K, hk, not_not.mpr e⟩)
      have ha : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
      have hb : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
      have hs : (s.card : ℝ) = A.card + (B.card : ℝ) := by
        exact_mod_cast (card_filter_add_card_filter_not (s := s) p).symm
      let E := (s.card : ℝ) * log s.card - A.card * log A.card - B.card * log B.card
      let d := fun c : Fin n → Bool => if c u ≠ c v then E else -E
      have step (c : Fin n → Bool) : score A c + score B c + d c ≤ score s c := by
        let g := fun M : SimpleGraph (Fin n) => M ⊓ cut c
        unfold score d E
        rw [hs]
        split
        · rename_i hc
          have dis : Disjoint (A.image g) (B.image g) := by
            rw [Finset.disjoint_left]
            intro M hm hn
            obtain ⟨X, hx, rfl⟩ := mem_image.mp hm
            obtain ⟨Y, hy, eq⟩ := mem_image.mp hn
            have adj : (g Y).Adj u v := eq.symm ▸ (show (g X).Adj u v from
              (inf_adj _ _ _ _).mpr ⟨(mem_filter.mp hx).2, hc⟩)
            exact (mem_filter.mp hy).2 ((inf_adj _ _ _ _).mp adj).1
          have hz : size A c + size B c ≤ size s c := by
            unfold size
            norm_cast
            change (A.image g).card + (B.image g).card ≤ (s.image g).card
            rw [← card_union_of_disjoint dis, ← image_union, filter_union_filter_not_eq]
          linarith only [mix ha hb (pos hA c) (pos hB c) hz]
        · have mono (T : Finset (SimpleGraph (Fin n))) (ht : T ⊆ s) (ht' : T.Nonempty) :
              log (size T c) ≤ log (size s c) := by
            apply Real.log_le_log (pos ht' c)
            unfold size
            exact_mod_cast card_le_card (image_mono _ ht)
          linarith only [mul_le_mul_of_nonneg_left (mono A (filter_subset _ _) hA) ha.le,
            mul_le_mul_of_nonneg_left (mono B (filter_subset _ _) hB) hb.le]
      let flip := fun (c : Fin n → Bool) (i : Fin n) => if i = u then !(c i) else c i
      have inv : Function.Involutive flip := by
        intro c
        funext i
        by_cases hi : i = u <;> simp [flip, hi]
      have hd : ∑ c, d c = 0 := by
        have hh : ∑ c, d (flip c) = ∑ c, -d c := by
          apply sum_congr rfl
          intro c _
          simp only [d, flip, if_pos rfl, if_neg e.ne.symm]
          cases c u <;> cases c v <;> simp
        have perm : ∑ c, d (flip c) = ∑ c, d c :=
          Equiv.sum_comp (show (Fin n → Bool) ≃ (Fin n → Bool) from ⟨flip, flip, inv, inv⟩) d
        rw [perm, sum_neg_distrib] at hh
        linarith
      have total := sum_le_sum (s := univ) (fun c _ => step c)
      rw [sum_add_distrib, sum_add_distrib, hd] at total
      exact le_trans (add_nonneg (add_nonneg ia ib) le_rfl) total
    · by_cases hs : s = ∅
      · simp [hs, score]
      obtain ⟨G, rfl⟩ := card_eq_one.mp (show s.card = 1 by
        have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
        omega)
      simp [score, size]

end
end CutProjection

open CutProjection in
theorem OMA.solution : OMA.R_Erdos59_erdos_59_variants_big_o_R3_H2_R1.H1 := by
  classical
  intro n F hF
  rw [Set.ncard_eq_toFinset_card F]
  let s := F.toFinite.toFinset
  obtain ⟨c, _, hc⟩ := exists_max_image univ (score s) univ_nonempty
  refine ⟨c, ?_⟩
  by_cases hs : s.Nonempty
  · have h : 0 ≤ score s c := by
      by_contra! hn
      exact (bound s).not_gt (sum_neg (fun i hi => (hc i hi).trans_lt hn) univ_nonempty)
    have hp : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
    have hlog := nonneg_of_mul_nonneg_right h hp
    have cutle : (s.card : ℝ) ≤ size s c ^ 2 := by
      apply (Real.log_le_log_iff hp (pow_pos (pos hs c) 2)).mp
      rw [Real.log_pow]
      push_cast
      exact sub_nonneg.mp hlog
    refine cutle.trans (pow_le_pow_left₀ (pos hs c).le ?_ 2)
    rw [Set.ncard_eq_toFinset_card]
    unfold size
    apply Nat.cast_le.mpr
    apply card_le_card
    intro M hm
    obtain ⟨G, hg, rfl⟩ := mem_image.mp hm
    rw [Set.Finite.mem_toFinset]
    have hgF : G ∈ F := by simpa [s] using hg
    exact ⟨hF inf_le_left hgF,
      fun u v he => ((inf_adj _ _ _ _).mp he).2⟩
  · change (s.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
    exact sq_nonneg _

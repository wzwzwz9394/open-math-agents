import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/

section
namespace GNW.CMap.CylDisc
open Equiv Function
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
variable {CA : CylArc S} (CD : CylDisc CA)

private theorem _proof_6 (hS : S.IsSimple) : CD.Kk = n + 1 + (Finset.univ.filter fun k : Fin (CA.m + 1) =>
      ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).card := by

  classical
  have hKle : CD.Kk ≤ CD.m' + 1 := by have := CD.hn; omega
  let g : Fin CD.Kk → M.Vertex := fun i =>
    M.vert (CD.c (-(⟨i.val, lt_of_lt_of_le i.isLt hKle⟩ : Fin (CD.m' + 1))))
  have hginj : Injective g := by
    intro i i' h
    have h1 := CD.high_all ⟨i.val, lt_of_lt_of_le i.isLt hKle⟩ i.isLt
      (CD.c (-(⟨i'.val, lt_of_lt_of_le i'.isLt hKle⟩ : Fin (CD.m' + 1)))) h.symm
      (CD.high ⟨i'.val, lt_of_lt_of_le i'.isLt hKle⟩ i'.isLt _ rfl)
    have h2 := neg_injective (CD.hcv h1)
    exact Fin.ext (congrArg Fin.val h2).symm
  set U := Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i
    with hUdef
  have hU : (U.image fun k => M.vert (CA.arc.inC k)).card = U.card := by
    apply Finset.card_image_of_injOn
    intro k hk k' hk' h
    have hk1 : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i :=
      (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2
    have hc : S.cut.vert (CA.arc.inC k) = S.cut.vert (CA.arc.inC k') :=
      (VFCurve.cut_vert_eq_iff_of_not hk1 _).2 h
    exact CA.simple.1 hc
  have hdisj : Disjoint (Finset.univ.image S.vertex) (U.image fun k => M.vert (CA.arc.inC k)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨k, hk, hki⟩ := Finset.mem_image.1 hv'
    exact (Finset.mem_filter.1 hk).2 i hki
  have heq : Finset.univ.image g =
      Finset.univ.image S.vertex ∪ U.image fun k => M.vert (CA.arc.inC k) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rcases CD.term_split (-(⟨i.val, lt_of_lt_of_le i.isLt hKle⟩ : Fin (CD.m' + 1))) with
        ⟨i0, hi0⟩ | ⟨k, hk⟩
      · exact Or.inl ⟨i0, hi0.symm⟩
      · have hv : M.vert (CD.c (-(⟨i.val, lt_of_lt_of_le i.isLt hKle⟩ : Fin (CD.m' + 1)))) =
            M.vert (CA.arc.inC k) :=
          VFCurve.vert_eq_of_cut_vert_eq (S := S)
            (show S.cut.vert _ = S.cut.vert (CA.arc.inC k) from hk)
        by_cases hkS : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i
        · exact Or.inr ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkS⟩, hv.symm⟩
        · push_neg at hkS
          obtain ⟨i0, hi0⟩ := hkS
          exact Or.inl ⟨i0, (hv.trans hi0).symm⟩
    · rintro (⟨i, rfl⟩ | ⟨k, -, rfl⟩)
      · obtain ⟨j, hj, hjv⟩ := CD.ha_exists_high (S.inC i) (Or.inl ⟨i, rfl⟩)
        exact ⟨⟨j.val, hj⟩, hjv⟩
      · obtain ⟨j, hj, hjv⟩ := CD.ha_exists_high (CA.arc.inC k) (Or.inr ⟨k, rfl⟩)
        exact ⟨⟨j.val, hj⟩, hjv⟩
  have h1 := congrArg Finset.card heq
  rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hS.1, Finset.card_univ,
    Fintype.card_fin, hU] at h1
  exact h1

end GNW.CMap.CylDisc
end

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact @GNW.CMap.CylDisc._proof_6

import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-! Replace powers of selected periods by all powers of words up to that rank. -/
-- Credit: @bigdegenenergy

open FreeGroup

theorem OMA.solution : OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro p F per special rel hP h0 hR short history J
  let K := rel J
  let S := history J
  have hmono : Monotone K := monotone_nat_of_le_succ (OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1.rel_le_succ hR J)
  have hnormal (i : ℕ) : (K i).Normal := OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1.rel_normal h0 hR J i
  have short_mem (i : ℕ) (A : F) (hA : A.norm ≤ i) : A ^ p ∈ K i := by
    rcases OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1.to_period hP h0 hR J A i hA with ha | ⟨j, hj, B, hB, k, g, hg⟩
    · exact pow_mem ha p
    · have hb : B ^ p ∈ K j.succ := by
        change B ^ p ∈ rel J (j + 1)
        rw [hR]
        exact Subgroup.subset_normalClosure (Or.inl (Or.inr ⟨B, hB, rfl⟩))
      have hb' := hmono (Nat.succ_le_of_lt hj) hb
      have hpow : (B ^ k) ^ p ∈ K i := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast]
        exact zpow_mem hb' k
      exact OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1.pow_mem_of_conjMod (hnormal i) le_rfl ⟨g, hg⟩ hpow
  intro i
  change K i = Subgroup.normalClosure (short i ∪ S i)
  induction i with
  | zero =>
    change rel J 0 = Subgroup.normalClosure (short 0 ∪ ∅)
    rw [h0, Set.union_empty, eq_comm, Subgroup.normalClosure_eq_bot_iff]
    rintro w ⟨A, hA, rfl⟩
    simp [FreeGroup.norm_eq_zero.mp (Nat.le_zero.mp hA)]
  | succ i ih =>
    let T : Set F := {w | i + 1 ∈ J ∧ w ∈ special (K i) (i + 1)}
    have hs : S (i + 1) = S i ∪ T := by
      change S i ∪ {w | i + 1 ∈ J ∧ w ∈
        special (Subgroup.normalClosure (short i ∪ S i)) (i + 1)} = _
      rw [← ih]
    rw [hs]
    let L := Subgroup.normalClosure (short (i + 1) ∪ (S i ∪ T))
    apply le_antisymm
    · have hKL : K i ≤ L := by
        rw [ih]
        exact Subgroup.normalClosure_mono (fun w hw => by
          rcases hw with ⟨A, hA, rfl⟩ | hw
          · exact Or.inl ⟨A, hA.trans (Nat.le_succ i), rfl⟩
          · exact Or.inr (Or.inl hw))
      change rel J (i + 1) ≤ L
      rw [hR]
      haveI : L.Normal := Subgroup.normalClosure_normal
      refine Subgroup.normalClosure_le_normal (N := L) ?_
      rintro w ((hw | ⟨A, hA, rfl⟩) | hw)
      · exact hKL hw
      · exact Subgroup.subset_normalClosure (Or.inl ⟨A, ((hP _ _ _).mp hA).1.le, rfl⟩)
      · exact Subgroup.subset_normalClosure (Or.inr (Or.inr hw))
    · haveI : (K (i + 1)).Normal := hnormal (i + 1)
      refine Subgroup.normalClosure_le_normal ?_
      rintro w (⟨A, hA, rfl⟩ | hw | hw)
      · exact short_mem (i + 1) A hA
      · apply hmono (Nat.le_succ i)
        rw [ih]
        exact Subgroup.subset_normalClosure (Or.inr hw)
      · change w ∈ rel J (i + 1)
        rw [hR]
        exact Subgroup.subset_normalClosure (Or.inr hw)

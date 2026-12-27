import OMAStatements.S_mo_307570

open OMA.S_mo_307570 Finset

-- Expand everything into double sums and split the slot j of h at i and i + n: slots inside g give f{g{h}}, slots to
-- the right give f{g, h}, slots to the left give f{h, g} after the reindexing (i, x) -> (x, i + q).
theorem T {V : Type} [AddCommGroup V] (S : PreLieSystem V) (m n q : ℕ) (f g h : V)
    (a : f ∈ S.hom m) (b : g ∈ S.hom n) (c : h ∈ S.hom q) :
    gcomp S (m + n) q (gcomp S m n f g) h =
        gcomp S m (n + q) f (gcomp S n q g h) + brace S m n q f g h +
          ((-1 : ℤ) ^ (n * q)) • brace S m q n f h g := by
  have B (F : ℕ → V) i (x : i ∈ range (m + 1)) : ∑ j ∈ range (m + n + 1), F j = ∑ j ∈ range i, F j + ∑ y ∈ range (n + 1), F (i + y) + ∑ j ∈ Ico (i + n + 1) (m + n + 1), F j := by
    rw [← sum_range_add, ← add_assoc, sum_range_add_sum_Ico]
    simp at x
    omega
  simp only [gcomp, brace, map_sum, AddMonoidHom.finsetSum_apply, map_zsmul, AddMonoidHom.smul_apply, smul_sum, smul_smul]
  rw [sum_comm, sum_congr rfl fun i => B _ i, sum_add_distrib, sum_add_distrib, add_comm (∑ i ∈ _, ∑ j ∈ range i, _), add_right_comm]
  refine congr_arg₂ _ (congr_arg₂ _ (sum_congr rfl fun i x => sum_congr rfl fun y z => ?_) (sum_congr rfl fun i x => sum_congr rfl fun y z => ?_)) ?_
  · simp at x z
    rw [S.sequential m n q i (i + y) f g h a b c (by omega) (by omega) (by omega), Nat.add_sub_cancel_left]
    ring_nf
  · ring_nf
  · rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun x => ⟨x.2, x.1 + q⟩) (fun x => ⟨x.2 - q, x.1⟩) ?_ ?_ ?_ ?_ ?_
    · simp; omega
    · simp; omega
    · simp
    · rintro ⟨i, x⟩
      simp
      omega
    · rintro ⟨i, x⟩ y
      simp at y
      simp only
      rw [S.parallel m n q i x f g h a b c (by omega) (by omega)]
      congr 1
      rw [← pow_add, ← pow_add]
      exact neg_one_pow_congr (by grind)

theorem OMA.solution : type_of% @OMA.S_mo_307570.main := by
  intro V _ S m n q f g h a b c
  refine ⟨T S m n q f g h a b c, ?_⟩
  rw [T S m n q f g h a b c, T S m q n f h g a c b, mul_comm q]
  rcases neg_one_pow_eq_or ℤ (n * q) with e | e <;> simp [e] <;> abel

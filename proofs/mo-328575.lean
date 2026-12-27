import OMAStatements.S_mo_328575

open OMA.S_mo_328575 Matrix Complex

lemma q {H : G} (h : (H : Mat) = 1 ∨ (H : Mat) = -1) : H ^ (2 : ℤ) = 1 :=
  Subtype.ext (by rcases h with h | h <;> simp [h])

lemma o {g : ℕ} {p : ℤ} {A B : Fin g → G} {H : G} :
    Rep p A B H ∧ IrrS A B H ↔ ((H : Mat) = 1 ∨ (H : Mat) = -1) ∧ rel A B = H ^ p ∧ Irr A B := by
  have c (h : (H : Mat) = 1 ∨ (H : Mat) = -1) (M : Mat) : Commute M H := by
    rcases h with h | h <;> simp [h]
  refine ⟨fun ⟨⟨a, r⟩, i⟩ => ?_, fun ⟨h, r, i⟩ => ⟨⟨fun i => ⟨Subtype.ext (c h _).symm, Subtype.ext (c h _).symm⟩, r⟩, fun M m _ => i M m⟩⟩
  have h : (H : Mat) = 1 ∨ (H : Mat) = -1 := by
    obtain ⟨c, m⟩ := i H (fun i => ⟨congrArg Subtype.val (a i).1, congrArg Subtype.val (a i).2⟩) (.refl _)
    have d := (mem_specialUnitaryGroup_iff.1 H.2).2
    simp [m] at d
    rcases d with h | h <;> simp [m, h]
  exact ⟨h, r, fun M m => i M m (c h M)⟩

theorem OMA.solution : type_of% @OMA.S_mo_328575.main := by
  refine ⟨fun _ _ _ _ _ => o, fun g p k A B H => ?_, ?_, ?_⟩
  · rw [o, o]
    exact and_congr_right fun h => by simp [_root_.zpow_add, _root_.zpow_mul, q h]
  · rintro _ ⟨k, rfl⟩ ⟨A, B, H, h⟩
    obtain ⟨h, r, i⟩ := o.1 h
    have c : Commute (A 0 : Mat) (B 0) := congrArg Subtype.val (commutatorElement_eq_one_iff_mul_comm.1 (by simpa [rel, commutatorElement_def, ← two_mul, _root_.zpow_mul, q h] using r) : A 0 * B 0 = _)
    obtain ⟨a, s⟩ := i (A 0) (Fin.forall_fin_one.2 ⟨.refl _, c⟩)
    obtain ⟨b, t⟩ := i (B 0) (Fin.forall_fin_one.2 ⟨c.symm, .refl _⟩)
    obtain ⟨x, h⟩ := i !![0, 1; 0, 0] (Fin.forall_fin_one.2 (by simp [s, t, Commute, SemiconjBy]))
    simpa using congr($h 0 1)
  · rintro _ ⟨k, rfl⟩
    refine ⟨fun _ => ⟨!![I, 0; 0, -I], ?_⟩, fun _ => ⟨!![0, 1; -1, 0], ?_⟩, ⟨-1, ?_⟩, and_assoc.1 ⟨o.2 ⟨.inr rfl, ?_, fun M h => ⟨M 0 0, ?_⟩⟩, rfl⟩⟩
    iterate 3 · simp [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, ← Matrix.ext_iff, vecMul, dotProduct, det_fin_two]
    · rw [_root_.zpow_add, _root_.zpow_mul, q (.inr rfl)]
      simp [rel, mul_inv_eq_iff_eq_mul]
    · obtain ⟨u, v⟩ := h 0
      have e := congr($u 0 1)
      have f := congr($u 1 0)
      have g := congr($v 0 1)
      simp [mul_apply, mul_comm I, neg_eq_self, self_eq_neg] at e f g
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e, f, g]

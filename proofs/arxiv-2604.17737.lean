import OMAStatements.S_arxiv_2604_17737
-- Conjugation by x*y takes x to y and commutes with x^m = y^n. Nontriviality: send both generators to 1 in ZMod |n - m|.
open OMA.S_arxiv_2604_17737
theorem p {G : Type} [Group G] (x y : G) {m n : ℕ} (h : x * y * x = y * x * y) (e : x ^ m = y ^ n) : x ^ m = x ^ n ∧ y ^ m = y ^ n := by
  have s : SemiconjBy (x * y) x y := h.trans (mul_assoc ..)
  have c : Commute (x * y) (x ^ m) := .mul_left (.pow_right rfl _) (e ▸ .pow_right rfl _)
  exact ⟨e.trans (mul_left_cancel ((s.pow_right n).trans (e ▸ c).symm)).symm, (mul_right_cancel ((s.pow_right m).symm.trans c)).trans e⟩
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_17737.main := by
  refine fun m n => ⟨⟨fun s => ?_, fun h => ?_⟩, fun G _ x y => p x y⟩
  · have z : (m : ZMod ((n:ℤ)-m).natAbs) = n := by
      simp [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd]
    have h : ∀ r ∈ rels m n, FreeGroup.lift (fun _ => Multiplicative.ofAdd (1:ZMod ((n:ℤ)-m).natAbs)) r = 1 := by
      rintro r (rfl | rfl) <;> simp [← ofAdd_nsmul, z]
    have := congrArg (PresentedGroup.toGroup h) (Subsingleton.elim (.of 0) 1)
    simp [ZMod.one_eq_zero_iff] at this
    omega
  · have k {x : PresentedGroup (rels m n)} (e : x^m = x^n) : x = 1 := by
      obtain rfl|rfl := h <;> simpa [pow_succ] using e
    have ⟨a, b⟩ := p (G := PresentedGroup (rels m n)) (.of 0) (.of 1) (mul_inv_eq_one.1 (PresentedGroup.one_of_mem (Or.inl rfl))) (mul_inv_eq_one.1 (PresentedGroup.one_of_mem (Or.inr rfl)))
    have : MonoidHom.id (PresentedGroup (rels m n)) = 1 := by
      ext i
      fin_cases i
      exacts [k a, k b]
    exact subsingleton_of_forall_eq 1 (DFunLike.congr_fun this)

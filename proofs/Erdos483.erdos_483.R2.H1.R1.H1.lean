import OMAReductions.R_Erdos483_erdos_483_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos483_erdos_483_R2_H1_R1.H1 := by
  intro k N hk hN hnf
  have : NeZero (3 * N + 1) := ⟨by omega⟩
  obtain ⟨χ, hχ⟩ := not_forall.1 hnf
  let f := fun n : ℕ => if h : n - 1 < N then (χ ⟨n - 1, h⟩).castSucc else Fin.last k
  have P : ∀ a b d, f a = f b → f b = f d → 0 < a → 0 < b → 0 < d → N < a ∧ N < b ∧ N < d ∨
      a ≤ N ∧ b ≤ N ∧ d ≤ N ∧ a + b ≠ d ∧ a + d ≠ b ∧ b + d ≠ a := by
    intro a b d h1 h2 ha hb hd
    simp only [f] at h1 h2
    split_ifs at h1 h2 <;> simp [(Fin.castSucc_ne_last _).symm] at h1 h2
    · exact .inr ⟨by omega, by omega, by omega, fun h => hχ ⟨_, _, _, by dsimp; omega, h1, h2⟩,
        fun h => hχ ⟨_, _, _, by dsimp; omega, h1.trans h2, h2.symm⟩,
        fun h => hχ ⟨_, _, _, by dsimp; omega, h2, (h1.trans h2).symm⟩⟩
    · omega
  refine ⟨fun x => f x.valMinAbs.natAbs, fun x => by simp, fun x y hx hy hxy h1 h2 => ?_⟩
  have := P _ _ _ h1 h2
  simp only [ZMod.valMinAbs_natAbs_eq_min] at this
  rw [← ZMod.val_pos] at hx hy hxy
  have := x.val_lt
  have := y.val_lt
  have := (x + y).val_lt
  have := (Nat.lt_or_ge (x.val + y.val) _).imp ZMod.val_add_of_lt ZMod.val_add_val_of_le
  omega

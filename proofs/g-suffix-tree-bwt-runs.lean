import OMAStatements.S_g_suffix_tree_bwt_runs

theorem OMA.solution : type_of% @OMA.S_g_suffix_tree_bwt_runs.main := by
  intro n α _ T S hS
  open OMA.S_g_suffix_tree_bwt_runs in
  have s0 : ∀ (p : Fin n) h, cyclicShift p ⟨0, h⟩ = p := fun p _ => Fin.ext (Nat.mod_eq_of_lt p.isLt)
  have sS : ∀ j (p : Fin n) (h : j + 1 < n),
      cyclicShift (cyclicPred p) ⟨j + 1, h⟩ = cyclicShift p ⟨j, by omega⟩ := fun j p h => Fin.ext <| by
    simp only [cyclicShift, cyclicPred, Nat.mod_add_mod]
    rw [show p.1 + n - 1 + (j + 1) = p.1 + j + n by omega, Nat.add_mod_right]
  have sL : ∀ {p k : Fin n}, k.1 + 1 = n → cyclicShift p k = cyclicPred p :=
    fun h => Fin.ext (congrArg (· % n) (by omega))
  have pO : ∀ {x y : Fin n}, x.1 = y.1 + 1 → cyclicPred x = y := fun {x y} h => Fin.ext <| by
    simp only [cyclicPred, h]
    rw [show y.1 + 1 + n - 1 = y.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
  have lE : ∀ {p q k : Fin n}, (∀ j < k, T (cyclicShift p j) = T (cyclicShift q j)) →
      T (cyclicShift p k) < T (cyclicShift q k) → lcp T p q = k := by
    intro p q k h1 h2
    rw [lcp, ← Fin.card_Iio k]
    congr
    ext x
    simp
    exact ⟨fun h => not_le.1 fun hx => h2.ne (h k hx), fun hx j hj => h1 j (hj.trans_lt hx)⟩
  have st : ∀ {p q k : Fin n}, T (cyclicPred p) = T (cyclicPred q) →
      (∀ j < k, T (cyclicShift p j) = T (cyclicShift q j)) →
      T (cyclicShift p k) < T (cyclicShift q k) → ∃ k' : Fin n, k'.1 = k.1 + 1 ∧
      (∀ j < k', T (cyclicShift (cyclicPred p) j) = T (cyclicShift (cyclicPred q) j)) ∧
      T (cyclicShift (cyclicPred p) k') < T (cyclicShift (cyclicPred q) k') := by
    intro p q k he h1 h2
    have hk : k.1 + 1 < n := by
      by_contra
      simp [sL (by omega : k.1 + 1 = n), he] at h2
    refine ⟨⟨_, hk⟩, rfl, ?_, by rwa [sS, sS]⟩
    rintro ⟨_ | j, hj⟩ hjk
    · rwa [s0, s0]
    · rw [sS, sS]
      exact h1 _ (Nat.lt_of_succ_lt_succ hjk)
  have core : ∀ {i j : Fin n}, lf S i ≤ lf S j →
      bwt T S i ≤ bwt T S j ∧ (bwt T S i = bwt T S j → i ≤ j) := by
    intro i j h
    by_contra! H
    have : rotLt T (S (lf S j)) (S (lf S i)) := by
      simp only [lf, Equiv.apply_symm_apply]
      rcases lt_or_ge (bwt T S j) (bwt T S i) with H' | H'
      · exact ⟨⟨0, i.pos⟩, fun x hx => (Nat.not_lt_zero _ hx).elim, by rwa [s0, s0]⟩
      · obtain ⟨H, H'⟩ := H H'
        obtain ⟨k, hk, hk'⟩ := hS j i H'
        obtain ⟨k', -, hh⟩ := st H.symm hk hk'
        exact ⟨k', hh⟩
    obtain ⟨x, hx, hx'⟩ := this
    rcases h.lt_or_eq with h | h
    · obtain ⟨y, hy, hy'⟩ := hS _ _ h
      rcases lt_trichotomy x y with h | rfl | h
      exacts [(hx'.trans_eq (hy x h)).false, hx'.asymm hy', (hy'.trans_eq (hx y h)).false]
    · simp [h] at hx'
  have su : ∀ k, ∃ i, lf S i = k := Finite.surjective_of_injective fun i j h => by
    obtain ⟨a, b⟩ := core h.le
    obtain ⟨c, d⟩ := core h.ge
    exact (b (a.antisymm c)).antisymm (d (c.antisymm a))
  have co : ∀ {i₁ i₂ k : Fin n}, bwt T S i₁ = bwt T S i₂ → lf S i₁ ≤ k → k ≤ lf S i₂ →
      ∃ i, i₁ ≤ i ∧ i ≤ i₂ ∧ bwt T S i = bwt T S i₁ ∧ lf S i = k := by
    intro i₁ i₂ k e f g
    obtain ⟨i, rfl⟩ := su k
    obtain ⟨x, y⟩ := core f
    obtain ⟨z, w⟩ := core g
    have := x.antisymm (e ▸ z)
    exact ⟨i, y this, w (this.symm.trans e), this.symm, rfl⟩
  have sl : ∀ (i : Fin n) (h : i.1 + 1 < n), bwt T S i = bwt T S ⟨_, h⟩ →
      (lf S ⟨_, h⟩).1 = (lf S i).1 + 1 := by
    intro i h hb
    have := not_le.1 fun h' => Nat.lt_irrefl _ ((core h').2 hb.symm)
    obtain ⟨j, h1, h2, -, h3⟩ := co (k := ⟨(lf S i).1 + 1, by omega⟩) hb (Nat.le_succ _) this
    rcases h1.lt_or_eq with h1 | rfl
    · cases le_antisymm h2 h1
      exact congrArg Fin.val h3
    · simp [Fin.ext_iff] at h3
  have ns : ∀ {i : Fin n}, isRunStart T S i = false →
      ∃ j : Fin n, j.1 + 1 = i.1 ∧ (lf S i).1 = (lf S j).1 + 1 := by
    rintro ⟨_ | j, hj⟩ hr <;> simp [isRunStart] at hr
    exact ⟨⟨j, by omega⟩, rfl, sl ⟨j, by omega⟩ hj hr⟩
  refine ⟨⟨Finset.card_image_of_injective _ fun _ _ => congrArg Prod.fst, sl, fun i => ?_⟩,
    Finset.card_le_card_of_injOn S.symm (fun p hp => ?_) S.symm.injective.injOn,
    fun i h hb => ?_, fun l u i₁ i₂ k c a _ _ b d e f g => ?_⟩
  · induction i using WellFoundedLT.induction with
    | ind i ih =>
      cases hr : isRunStart T S i
      · obtain ⟨j, hj, hl⟩ := ns hr
        obtain ⟨s, h1, h2, h3, h4⟩ := ih j (by omega)
        exact ⟨s, h1, by omega, fun t a b => if e : t = i then e ▸ hr else h3 t a (by omega), by omega⟩
      · exact ⟨i, by simp [lfRunTable, hr], le_rfl, fun t a b => absurd b a.not_ge, by simp⟩
  · by_contra hr
    simp at hp hr
    obtain ⟨j, hj, hl⟩ := ns hr
    have e := pO hl
    simp only [lf, Equiv.apply_symm_apply] at e
    exact hp (by simp only [phi, e, pO hj.symm, Equiv.apply_symm_apply])
  · obtain ⟨k, h1, h2⟩ := hS i ⟨_, h⟩ (Nat.lt_add_one _)
    obtain ⟨k', e, h3, h4⟩ := st hb h1 h2
    simp only [lf, Equiv.apply_symm_apply, lE h1 h2, lE h3 h4, e]
  · obtain ⟨i, h1, h2, h3, h4⟩ := co (d.trans e.symm) f g
    exact ⟨i, a.trans h1, h2.trans b, h3.trans d, h4⟩

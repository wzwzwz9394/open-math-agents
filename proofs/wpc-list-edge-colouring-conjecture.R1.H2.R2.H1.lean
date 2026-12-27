import OMAReductions.R_wpc_list_edge_colouring_conjecture_R1_H2_R2

-- Step wpc-list-edge-colouring-conjecture.R1.H2.R2.H1
-- Credit: @qwe75983

/-!
For a directed cycle, a color available at a vertex but not at its predecessor
lets us break the cycle there. Otherwise the last list is contained in every
list and we can alternate two of its colors.
-/

theorem OMA.solution : OMA.R_wpc_list_edge_colouring_conjecture_R1_H2_R2.H1 := by
  classical
  intro m hm he A ha
  let edge (i j : Fin m) := j.val = i.val + 1 ∨ (i.val + 1 = m ∧ j.val = 0)
  have step (i j : Fin m) (h : j.val = (i.val + 1) % m) : edge i j := by
    by_cases e : i.val + 1 = m
    · exact Or.inr ⟨e, by rw [h, e, Nat.mod_self]⟩
    · exact Or.inl (h.trans (Nat.mod_eq_of_lt (by omega)))
  have finish (d : Fin m → ℕ) (mem : ∀ i, d i ∈ A i)
      (adj : ∀ i j, edge i j → d i ≠ d j) :
      ∃ d : Fin m → ℕ, (∀ i, d i ∈ A i) ∧
        ∀ i j, (j.val = (i.val+1)%m ∨ i.val = (j.val+1)%m) → d i ≠ d j := by
    exact ⟨d, mem, fun i j h => h.elim (fun e => adj i j (step i j e))
      (fun e => (adj j i (step j i e)).symm)⟩
  have two (i : Fin m) := Finset.one_lt_card.mp (show 1 < (A i).card from ha i)
  by_cases cut : ∃ p s, edge p s ∧ ∃ c ∈ A s, c ∉ A p
  · obtain ⟨p, s, hps, c, hc, hcp⟩ := cut
    have avoid (i : Fin m) (prev : ℕ) : ∃ x ∈ A i, prev ≠ x := by
      obtain ⟨a, ha', b, hb, hab⟩ := two i
      by_cases e : prev = a
      · exact ⟨b, hb, e.symm ▸ hab⟩
      · exact ⟨a, ha', e⟩
    choose pick hp using avoid
    let vertex (k : ℕ) : Fin m := ⟨(k + s.val) % m, Nat.mod_lt _ (by omega)⟩
    let idx (i : Fin m) := if s.val ≤ i.val then i.val - s.val else i.val + m - s.val
    have inv (i : Fin m) : vertex (idx i) = i := by
      apply Fin.ext
      change (idx i + s.val) % m = i.val
      unfold idx
      split
      · rw [Nat.sub_add_cancel (by assumption), Nat.mod_eq_of_lt i.isLt]
      · rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    let f : ℕ → ℕ := Nat.rec c (fun k prev => pick (vertex (k+1)) prev)
    have good (i : Fin m) : f (idx i) ∈ A i := by
      suffices aux : f (idx i) ∈ A (vertex (idx i)) by rwa [inv] at aux
      cases idx i with
      | zero =>
        have h0 : vertex 0 = s := Fin.ext (by simp [vertex, Nat.mod_eq_of_lt s.isLt])
        rw [h0]
        exact hc
      | succ k => exact (hp (vertex (k+1)) (f k)).1
    refine finish (fun i => f (idx i)) good ?_
    intro i j hij
    by_cases hj : j = s
    · subst j
      have hip : i = p := by apply Fin.ext; unfold edge at hij hps; omega
      subst i
      have hs : idx s = 0 := by simp [idx]
      rw [hs]
      intro e
      apply hcp
      change f 0 ∈ A p
      rw [← e]
      exact good p
    · have hjs : j.val ≠ s.val := fun h => hj (Fin.ext h)
      have hnext : idx j = idx i + 1 := by
        unfold edge at hij
        unfold idx
        split_ifs <;> omega
      rw [hnext]
      exact (hp (vertex (idx i+1)) (f (idx i))).2
  · let last : Fin m := ⟨m-1, by omega⟩
    have incl (i : Fin m) (b : ℕ) (hib : i.val ≤ b) (hb : b < m) :
        A ⟨b, hb⟩ ⊆ A i := by
      induction hib with
      | refl => exact fun _ h => h
      | @step b h ih =>
        intro x hx
        apply ih (by omega)
        by_contra h'
        exact cut ⟨⟨b, by omega⟩, ⟨b+1, hb⟩, Or.inl rfl, x, hx, h'⟩
    obtain ⟨a, ha', b, hb, hab⟩ := two last
    refine finish (fun i => if i.val % 2 = 0 then a else b) ?_ ?_
    · intro i
      apply incl i (m-1) (by omega) (by omega)
      split
      · exact ha'
      · exact hb
    · intro i j hij
      obtain ⟨k, hk⟩ := he
      unfold edge at hij
      split_ifs <;> omega

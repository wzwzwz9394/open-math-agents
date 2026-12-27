import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
-- Credit: @xmx-114514

-- Credit: @xterLeVrai
-- Original proof: @xmx-114514

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n a c hn ha hc haa reach
  let b (i : ℕ) := a (c i)
  let run (g : ℕ → ℕ) (w : List Bool) :=
    w.foldr (fun bit acc => if bit then g acc else a acc) 0
  have bound (w : List Bool) : run b w < n := by
    induction w with
    | nil => exact hn
    | cons bit w ih =>
      cases bit
      · exact ha _ ih
      · exact ha _ (hc _ ih)
  -- Replace each c-step by b followed by a.
  have translate (w : List Bool) : ∃ v, run b v = run c w := by
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons bit w ih =>
      obtain ⟨v, hv⟩ := ih
      cases bit
      · exact ⟨false :: v, congrArg a hv⟩
      · refine ⟨false :: true :: v, ?_⟩
        change a (a (c (run b v))) = c (run c w)
        rw [haa _ (hc _ (bound v)), hv]
  let lengths (i : ℕ) := {k : ℕ | ∃ w : List Bool, run b w = i ∧ w.length = k}
  let depth (i : ℕ) := sInf (lengths i)
  have le (w : List Bool) : depth (run b w) ≤ w.length :=
    Nat.sInf_le (s := lengths _) ⟨w, rfl, rfl⟩
  -- Choosing a parent in Fin n takes care of all bounds, including at the root.
  letI : NeZero n := ⟨hn.ne'⟩
  have parent (i : ℕ) (hi : i < n) (h : i ≠ 0) :
      ∃ p : Fin n, depth p < depth i ∧ (a p = i ∨ b p = i) := by
    obtain ⟨w, hw⟩ := reach i hi
    obtain ⟨v, hv⟩ := translate w
    have ex : (lengths i).Nonempty := ⟨_, v, hv.trans hw, rfl⟩
    obtain ⟨l, hu, hlen⟩ := Nat.sInf_mem ex
    cases l with
    | nil => exact (h hu.symm).elim
    | cons bit u =>
      refine ⟨⟨run b u, bound u⟩, ?_, ?_⟩
      · exact (Nat.lt_succ_of_le (le u)).trans_eq hlen
      · cases bit
        · exact Or.inl hu
        · exact Or.inr hu
  choose! par step using parent
  exact ⟨depth, fun i => par i, fun i _ => (par i).isLt, Nat.eq_zero_of_le_zero (le []), step⟩

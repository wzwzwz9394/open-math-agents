-- Credit: @longvvy
import OMAReductions.R_oeis_a182580_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a182580_R1_H1_R1.H1 := by
  intro k l ok len bd
  rw [List.IsZeckendorfRep, List.isChain_iff_getElem] at ok
  -- Adding 2*i removes the mandatory spacing. The appended zero gives gap 3.
  let v (i : ℕ) := (l ++ [0])[i]?.getD 0 + 2*i
  have last : v l.length = 4*k := by
    simp only [v, List.getElem?_concat_length, Option.getD_some]
    omega
  have atIndex (i : ℕ) (hi : i < l.length) : v i = l[i] + 2*i := by
    simp only [v, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]
  have top : v 0 ≤ 4*k+3 := by
    by_cases h : 0 < l.length
    · rw [atIndex 0 h]
      simpa using bd _ (List.getElem_mem h)
    · rw [show 0 = l.length by omega, last]
      omega
  have anti : ∀ i j, i ≤ j → j ≤ l.length → v j ≤ v i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      apply le_trans _ (ih (by omega))
      have h : j + 1 < (l ++ [0]).length := by simp; omega
      have step := ok j h
      simp only [v, List.getElem?_eq_getElem h, List.getElem?_eq_getElem (Nat.lt_of_succ_lt h),
        Option.getD_some]
      omega
  -- The first index where the gap reaches t, possibly the appended index.
  have cut (t : ℕ) (ht : t ≤ 3) :
      ∃ c ≤ l.length, ∀ i ≤ l.length, c ≤ i ↔ v i + t ≤ 4*k+3 := by
    have endGap : v l.length + t ≤ 4*k+3 := by omega
    have ex : ∃ i, v i + t ≤ 4*k+3 := ⟨_, endGap⟩
    refine ⟨Nat.find ex, Nat.find_min' ex endGap, fun i hi => ⟨?_, Nat.find_min' ex⟩⟩
    intro h
    exact le_trans (Nat.add_le_add_right (anti _ _ h hi) t) (Nat.find_spec ex)
  obtain ⟨p, hp, ep⟩ := cut 1 (by decide)
  obtain ⟨q, hq, eq⟩ := cut 2 (by decide)
  obtain ⟨r, hr, er⟩ := cut 3 (by decide)
  have hpq : p ≤ q := (ep q hq).mpr (by have := (eq q hq).mp le_rfl; omega)
  have hqr : q ≤ r := (eq r hr).mpr (by have := (er r hr).mp le_rfl; omega)
  refine ⟨p+1, q+1, r+1, by omega, by omega, by omega, by omega, ?_⟩
  apply List.ext_getElem (by simp [len])
  intro i hi _
  rw [List.getElem_map, List.getElem_range]
  have upper := (anti 0 i (Nat.zero_le _) hi.le).trans top
  have lower := anti i l.length hi.le le_rfl
  have val := atIndex i hi
  simp only [Nat.succ_le_succ_iff, ep i hi.le, eq i hi.le, er i hi.le]
  split_ifs <;> omega

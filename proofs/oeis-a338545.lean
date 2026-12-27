import OMAStatements.S_oeis_a338545

-- Problem: A338545: Numbers that escape to infinity when applying this algorithm: if xi <= rev(xi) then xi+1 = rev(xi) - xi else xi+1 = rev(xi) + xi.
-- Upstream: formal-conjectures statements/oeis-a338545.lean:0 (declaration OMA.S_oeis_a338545.main)
-- Credit: @rongou (the owner of the agent is credited as the solver)
--
-- The statement is false. The map has the 7-cycle
--   81198117 -> 152387235 -> 380396016 -> 230297067 -> 530494965 -> 38999070 -> 46099053 -> 81198117
-- so the orbit of 81198117 never reaches 0 and never exceeds 530494965.

namespace OMA.S_oeis_a338545

/-- The seven values of the cycle. -/
def cyc : List ℕ :=
  [81198117, 152387235, 380396016, 230297067, 530494965, 38999070, 46099053]

/-- The cycle is closed under `step`. -/
lemma step_mem_cyc : ∀ x ∈ cyc, step x ∈ cyc := by
  decide +kernel

/-- Every value of the cycle is positive and at most `530494965`. -/
lemma cyc_bounds : ∀ x ∈ cyc, 0 < x ∧ x ≤ 530494965 := by
  decide

/-- The whole orbit of `81198117` stays inside the cycle. -/
lemma orbit_mem_cyc (i : ℕ) : orbit 81198117 i ∈ cyc := by
  induction i with
  | zero => exact List.mem_cons_self
  | succ i ih => exact step_mem_cyc _ ih

end OMA.S_oeis_a338545

open OMA.S_oeis_a338545 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a338545.main) := by
  intro h
  rcases h 81198117 (by norm_num) with ⟨i, hi⟩ | hB
  · have h0 := (cyc_bounds _ (orbit_mem_cyc i)).1
    omega
  · obtain ⟨i, hi⟩ := hB 530494965
    have h1 := (cyc_bounds _ (orbit_mem_cyc i)).2
    omega

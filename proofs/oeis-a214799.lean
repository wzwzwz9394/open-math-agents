import OMAStatements.S_oeis_a214799

/-!
Robert Israel's conjecture for OEIS A214799 was first disproved by xor2k in
PR #45414, using 52 point-line incidences. Here a direct search among smooth
integers gives a smaller witness. Lean checks all pairs of unordered
pairs directly.
-/

open OMA.S_oeis_a214799

private def S : Finset ℕ := {1760, 1800, 2400, 2673, 2772, 2800, 2835, 2970, 3402, 3696, 3780}

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214799.main) := λ h ↦
  absurd (@(h 11 (by decide)).2 3780
    ⟨S, by decide, by unfold Good; decide +kernel, by decide, by decide⟩) (by decide)

import OMAStatements.S_mo_301338
-- Compactness of Cantor space replaces the hand-made limit: each phase shrinks a cylinder set, and a point of the intersection of all cylinders is the family of reals.
open OMA.S_mo_301338
theorem OMA.solution : type_of% @OMA.S_mo_301338.main := by
  intro n D d z
  let A (s : ℕ × (Fin (n + 2) → ℕ → Bool)) : Set (Fin (n + 2) → ℕ → Bool) := {y | (fun j (k : Fin s.1) => y j k) = fun j (k : Fin s.1) => s.2 j k}
  have H p s : ∃ s', ∀ y ∈ A s', y ∈ A s ∧
      (start y p = s.1 → start y (p + 1) = s'.1 ∧ decode y p = z p) ∧
      Meets (fun j => y j.1) (D (p / (n + 2)) (.ofNat (n + 2) p)) := by
    obtain ⟨L, x⟩ := s
    obtain ⟨t, e, h⟩ := d (p / (n + 2)) (.ofNat (n + 2) p) fun j => (List.range L).map (x j)
    obtain ⟨q, l⟩ := Finite.bddAbove_range fun j => (t j).length
    have l j := l ⟨j, rfl⟩
    refine ⟨(L + q + 1, fun j k => if h : j = .ofNat (n + 2) p then if k < L then x j k else L + q ≤ k else (t ⟨j, h⟩).getD k (z p)), fun y i => ?_⟩
    have i j k (h : k < L + q + 1) : y j k = _ := congr_fun₂ i j ⟨k, h⟩
    dsimp only at i l
    have m : nextOne (y (.ofNat (n + 2) p)) L = L + q := IsLeast.csInf_eq ⟨by simp [i], fun k ⟨a, b⟩ => by grind⟩
    have o : Fin.ofNat (n + 2) (p + 1) ≠ .ofNat (n + 2) p := by
      open Fin.CommRing in simp
    refine ⟨?_, fun e => ?_, t, e, fun j k h => ?_⟩
    · ext j ⟨k, f⟩
      by_cases g : j = .ofNat (n + 2) p
      · grind
      · obtain ⟨r, h⟩ := h ⟨j, g⟩
        grind
    · simp only [start, decode, e, m]
      grind
    · grind
  choose F f using H
  let S (p : ℕ) : ℕ × _ := p.rec (0, default) F
  have c p : IsClosed (A (S p)) := isClosed_eq (by fun_prop) (by fun_prop)
  obtain ⟨x, i⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun p y h => (f p _ y h).1) (fun p => ⟨(S p).2, rfl⟩) (c 0).isCompact c
  have i p := (f p _ x (Set.mem_iInter.1 i (p + 1))).2
  refine ⟨x, fun e j => ?_, funext fun p => ((i p).1 (p.rec rfl fun p h => ((i p).1 h).1)).2⟩
  obtain ⟨p, h⟩ := (Nat.divModEquiv (n + 2)).surjective (e, j)
  cases h
  exact (i p).2

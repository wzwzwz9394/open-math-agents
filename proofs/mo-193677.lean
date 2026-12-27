import OMAStatements.S_mo_193677
open OMA.S_mo_193677

namespace GossipRouting
variable {S I O : Type} [Fintype I] (m : Model S I O) (k : ℕ)

theorem exact_policy (n : ℕ) (B : Set S) :
    win m k n B ↔ ∃ p : Plan I O n, ∀ s ∈ B, run m k n p s := by
  induction n generalizing B with
  | zero =>
    constructor
    · intro h
      exact ⟨(), h⟩
    · rintro ⟨p, h⟩
      exact h
  | succ n ih =>
    rw [win]
    constructor
    · rintro ⟨i, hi, h⟩
      have sub := fun o => (ih (cell m B i o)).mp (h o)
      choose p hp using sub
      refine ⟨(i,p), ?_⟩
      intro s hs
      exact ⟨hi s hs, hp (m.report (m.advance s i)) (m.advance s i) ⟨s,hs,rfl,rfl⟩⟩
    · rintro ⟨p, h⟩
      refine ⟨p.1, fun s hs => ?_, fun o => (ih _).mpr ⟨p.2 o, ?_⟩⟩
      · specialize h s hs
        rw [run] at h
        exact h.1
      · rintro t ⟨s,hs,rfl,rfl⟩
        specialize h s hs
        rw [run] at h
        exact h.2

theorem bound (n : ℕ) (p : Plan I O n) (s : S) (h : run m k n p s) :
    k ≤ Fintype.card I := by
  induction n generalizing s with
  | zero =>
    rw [run] at h
    classical
    exact h.trans (Finset.card_filter_le Finset.univ (happy m s))
  | succ n ih =>
    rw [run] at h
    exact ih _ _ h.2
end GossipRouting

open GossipRouting in
theorem OMA.solution : type_of% @OMA.S_mo_193677.main := by
  classical
  intro S I O _ _ _ m n B
  refine ⟨fun k => exact_policy m k n B, ?_⟩
  rintro ⟨s,hs⟩ hzero
  let good := (Finset.range (Fintype.card I + 1)).filter (fun k => win m k n B)
  have hex : good.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), hzero⟩⟩
  let k := good.max' hex
  have hk := Finset.mem_filter.mp (good.max'_mem hex)
  refine ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk.1), hk.2, ?_⟩
  intro p
  by_contra! h
  have hb := bound m (k+1) n p s (h s hs)
  have hw := (exact_policy m (k+1) n B).mpr ⟨p,h⟩
  have hmem : k+1 ∈ good := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hb), hw⟩
  exact (Nat.not_succ_le_self k) (good.le_max' _ hmem)


import OMAReductions.R_oeis_a345453_R3

-- Credit: @para1lel



namespace OptimistTransition

open OMA.S_oeis_a345453 (step)

/-- On a derangement, the first step rotates every letter by the pivot offset. -/
theorem step_add_eq {m : ℕ} [NeZero m] (p : Equiv.Perm (Fin m))
    (hp : ∀ i, p i ≠ i) {d : Fin m} (hd : p 0 = d) (i : Fin m) :
    step (fun j => p j) (i + d) = p i := by
  have hpositions : ((List.finRange m).filter fun j => p j != j) = List.finRange m := by
    exact List.filter_eq_self.mpr fun j _ => by simp [hp j]
  have hpos : 0 < (List.finRange m).length := by
    simpa only [List.length_finRange] using Nat.pos_of_ne_zero (NeZero.ne m)
  have hhead : (List.finRange m).head? = some (0 : Fin m) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, List.getElem_finRange]
    congr 1
  have hindex : ((i + d).val + m - d.val) % m = i.val := by
    calc
      ((i + d).val + m - d.val) % m = ((i + d) - d).val := by
        rw [Fin.val_sub, Nat.add_comm (m - d.val), Nat.add_sub_assoc (Nat.le_of_lt d.isLt)]
      _ = i.val := by rw [add_sub_cancel_right]
  have hi : i.val < ((List.finRange m).map p).length := by
    simpa only [List.length_map, List.length_finRange] using i.isLt
  rw [step, hpositions, hhead]
  simp only [hp (i + d), if_false, List.idxOf_finRange, List.length_finRange, hd, hindex]
  rw [List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_finRange]
  rfl


end OptimistTransition

namespace OptimistTransition

open OMA.S_oeis_a345453 (count step)
open Finset

/-- The given iterate is the first one to reach the identity. -/
def AtDepth {m : ℕ} (f : Fin m → Fin m) (k : ℕ) : Prop :=
  IsLeast {j : ℕ | (step^[j]) f = id} k

/-- If the starting function is nonidentity, taking one step reduces the exact depth by one. -/
theorem atDepth_succ_iff {m k : ℕ} {f : Fin m → Fin m} (hf : f ≠ id) :
    AtDepth f (k + 1) ↔ AtDepth (step f) k := by
  have hit (j : ℕ) : (step^[j + 1]) f = id ↔ (step^[j]) (step f) = id := by
    rw [Function.iterate_succ_apply]
  constructor
  · intro h
    refine ⟨(hit k).mp h.1, ?_⟩
    intro j hj
    have hle := h.2 ((hit j).mpr hj)
    change k + 1 ≤ j + 1 at hle
    omega
  · intro h
    refine ⟨(hit k).mpr h.1, ?_⟩
    intro j hj
    cases j with
    | zero => exact (hf hj).elim
    | succ j =>
      have hle := h.2 ((hit j).mp hj)
      change k ≤ j at hle
      omega

/-- The permutation obtained by rotating all positions by the pivot offset. -/
def derangedOutput {m : ℕ} [NeZero m] (p : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin m) :=
  (Equiv.addRight (-(p 0))).trans p

/-- On full support, the canonical step is rotation by the pivot offset. -/
theorem step_eq_derangedOutput {m : ℕ} [NeZero m] {p : Equiv.Perm (Fin m)}
    (hp : ∀ i, p i ≠ i) : step (fun i => p i) = ⇑(derangedOutput p) := by
  funext i
  have h := step_add_eq p hp rfl (i - p 0)
  simpa [derangedOutput, sub_eq_add_neg] using h

end OptimistTransition

open scoped BigOperators Classical
namespace OMA.S_oeis_a345453
open OptimistTransition (AtDepth)
open Finset
/-- Ordered pairs at the indicated depths for which every position is moved by at least one member. -/
noncomputable def pairFull (n i j : ℕ) : ℕ :=
  (univ.filter fun pq : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    AtDepth pq.1 i ∧ AtDepth pq.2 j ∧ ∀ x, pq.1 x ≠ x ∨ pq.2 x ≠ x).card


end OMA.S_oeis_a345453


namespace OMA.S_oeis_a345453

open OptimistTransition (AtDepth atDepth_succ_iff derangedOutput step_eq_derangedOutput step_add_eq)

private theorem translation_moves {m : ℕ} [NeZero m] {d : Fin m} (hd : d ≠ 0) (x : Fin m) :
    Equiv.addRight d x ≠ x := by
  intro h
  change x + d = x at h
  exact hd (add_left_cancel (h.trans (add_zero x).symm))

private theorem translation_atDepth_one {m : ℕ} [NeZero m] {d : Fin m} (hd : d ≠ 0) :
    AtDepth (Equiv.addRight d) 1 := by
  have hne : (⇑(Equiv.addRight d) : Fin m → Fin m) ≠ id :=
    fun h => translation_moves hd 0 (congrFun h 0)
  have hstep : step (Equiv.addRight d) = id := by
    funext x
    have h := step_add_eq (Equiv.addRight d) (translation_moves hd) (zero_add d) (x - d)
    simpa using h
  rw [show 1 = 0 + 1 by rfl, atDepth_succ_iff hne, hstep]
  exact ⟨rfl, fun _ _ => Nat.zero_le _⟩

private theorem translation_trans_derangedOutput {m : ℕ} [NeZero m]
    (q : Equiv.Perm (Fin m)) : (Equiv.addRight (q 0)).trans (derangedOutput q) = q := by
  apply Equiv.ext
  intro x
  change q ((x + q 0) + -(q 0)) = q x
  rw [add_assoc, add_neg_cancel, add_zero]

/-- Moving the pivot into a translation and taking one step of the second permutation
embeds the full-support pairs of depths `(0, j + 1)` into those of depths `(1, j)`. -/
theorem pairFull_zero_succ_le_one (m j : ℕ) : pairFull m 0 (j + 1) ≤ pairFull m 1 j := by
  classical
  unfold pairFull
  by_cases hm : m = 0
  · subst m
    refine Finset.card_le_card_of_injOn id ?_ Function.injective_id.injOn
    intro a ha
    have hdepth := (Finset.mem_filter.mp ha).2.2.1
    have hid : (⇑a.2 : Fin 0 → Fin 0) = id := by
      funext x
      exact Fin.elim0 x
    have hzero : j + 1 ≤ 0 := hdepth.2 (show (step^[0]) (⇑a.2) = id from hid)
    omega
  · let _ : NeZero m := ⟨hm⟩
    let f (a : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :=
      (Equiv.addRight (a.2 0), derangedOutput a.2)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro a ha
      obtain ⟨hp, hq, hfull⟩ := (Finset.mem_filter.mp ha).2
      have hqMoves (x : Fin m) : a.2 x ≠ x :=
        (hfull x).resolve_left (fun hx => hx (congrFun hp.1 x))
      have hqNe : (⇑a.2 : Fin m → Fin m) ≠ id := fun h => hqMoves 0 (congrFun h 0)
      have hqStep := (atDepth_succ_iff hqNe).mp hq
      rw [step_eq_derangedOutput hqMoves] at hqStep
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, translation_atDepth_one (hqMoves 0),
        hqStep, fun x => Or.inl (translation_moves (hqMoves 0) x)⟩
    · intro a ha b hb hab
      have haId : (⇑a.1 : Fin m → Fin m) = id := (Finset.mem_filter.mp ha).2.1.1
      have hbId : (⇑b.1 : Fin m → Fin m) = id := (Finset.mem_filter.mp hb).2.1.1
      refine Prod.ext (Equiv.ext (congrFun (haId.trans hbId.symm))) ?_
      have h := congrArg (fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) => p.1.trans p.2) hab
      simpa only [f, translation_trans_derangedOutput] using h

end OMA.S_oeis_a345453

theorem OMA.solution : OMA.R_oeis_a345453_R3.H2 := by
  intro m j
  convert OMA.S_oeis_a345453.pairFull_zero_succ_le_one m j using 1 <;>
    apply congrArg Finset.card <;> apply Finset.filter_congr <;> intros <;> rfl

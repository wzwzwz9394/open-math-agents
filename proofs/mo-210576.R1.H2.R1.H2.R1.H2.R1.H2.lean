import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_210576_R1_H2_R1_H2_R1_H2_R1_H2

open SimpleGraph

private theorem enumerateCycle {V : Type} [Finite V] {G : SimpleGraph V}
    (cyc : G.IsCycles) (hn : ∀ v, (G.neighborSet v).Nonempty)
    (c : G.ConnectedComponent) :
    ∃ n : ℕ, ∃ hn : 2 < n, ∃ f : Fin n ≃ c.supp,
      letI : NeZero n := ⟨by omega⟩
      ∀ i : Fin n, G.Adj (f i).val (f (i + 1)).val := by
  classical
  obtain ⟨v, hv⟩ := c.nonempty_supp
  obtain ⟨w, hw, hc⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv (hn v)
  have size : 2 < w.length := hw.three_le_length
  letI : NeZero w.length := ⟨by omega⟩
  have len : w.tail.support.length = w.length := by
    rw [w.tail.length_support, w.length_tail_add_one hw.not_nil]
  have mem (u : V) : u ∈ w.tail.support ↔ u ∈ c.supp := by
    rw [← hc, w.mem_verts_toSubgraph, ← w.cons_support_tail hw.not_nil, List.mem_cons]
    exact ⟨Or.inr, fun h => h.elim (fun he => by
      subst u
      simpa only [w.support_tail_of_not_nil hw.not_nil] using w.end_mem_tail_support hw.not_nil) id⟩
  let f (i : Fin w.length) : c.supp :=
    ⟨w.tail.support[i.val]'(by rw [len]; exact i.isLt), (mem _).mp (List.getElem_mem _)⟩
  have inj : Function.Injective f := by
    intro a b he
    apply Fin.ext
    have he' := congrArg Subtype.val he
    have hpath := (w.tail.isPath_iff_injective_get_support).mp hw.isPath_tail
    let a' : Fin w.tail.support.length := ⟨a.val, by rw [len]; exact a.isLt⟩
    let b' : Fin w.tail.support.length := ⟨b.val, by rw [len]; exact b.isLt⟩
    exact congrArg (fun i : Fin w.tail.support.length => i.val) (hpath (a₁ := a') (a₂ := b') he')
  have surj : Function.Surjective f := by
    intro u
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ((mem u.val).mpr u.property)
    exact ⟨⟨j, len ▸ hj⟩, Subtype.ext he⟩
  have get (i : Fin w.length) : (f i).val = w.getVert (i.val + 1) := by
    change w.tail.support[i.val]'(by rw [len]; exact i.isLt) = _
    rw [Walk.support_getElem_eq_getVert, Walk.getVert_tail]
  refine ⟨w.length, size, Equiv.ofBijective f ⟨inj, surj⟩, fun i => ?_⟩
  change G.Adj (f i).val (f (i + 1)).val
  rw [get, get]
  by_cases hi : i.val + 1 < w.length
  · rw [Fin.val_add_one_of_lt' hi]
    exact w.adj_getVert_succ hi
  · have last : i.val + 1 = w.length := by omega
    have zero : (i + 1).val = 0 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < w.length), last, Nat.mod_self]
    rw [zero, last, w.getVert_length]
    exact w.adj_snd hw.not_nil

private theorem orientCycles {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cubic : G.IsRegularOfDegree 3)
    (m : V → V) (invol : Function.Involutive m) (adj : ∀ v, G.Adj v (m v)) :
    ∃ n : Equiv.Perm V, ∀ v, G.Adj v (n v) ∧ n v ≠ m v ∧ n (n v) ≠ v := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ b ≠ m a
      symm := ⟨fun {a b} h => ⟨h.1.symm, fun he => h.2 (by rw [he, invol])⟩⟩
      loopless := ⟨fun a h => G.irrefl h.1⟩ }
  have deg (v : V) : (H.neighborFinset v).card = 2 := by
    have eq : H.neighborFinset v = (G.neighborFinset v).erase (m v) := by
      ext u
      simp only [mem_neighborFinset, Finset.mem_erase]
      change (G.Adj v u ∧ u ≠ m v) ↔ _
      exact and_comm
    rw [eq, Finset.card_erase_of_mem ((G.mem_neighborFinset v _).mpr (adj v)), G.card_neighborFinset_eq_degree, cubic v]
  have cardN (v : V) : (H.neighborSet v).ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card', ← H.neighborFinset_def]
    exact deg v
  have cyc : H.IsCycles := fun v _ => cardN v
  have hn (v : V) : (H.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [cardN]; decide +kernel)
  choose k hk f hf using enumerateCycle cyc hn
  have kpos (c : H.ConnectedComponent) : NeZero (k c) := ⟨by have := hk c; omega⟩
  let shift (c : H.ConnectedComponent) : Equiv.Perm (Fin (k c)) :=
    letI := kpos c
    Equiv.addRight 1
  let move (c : H.ConnectedComponent) : Equiv.Perm c.supp :=
    (f c).permCongr (shift c)
  have step (c : H.ConnectedComponent) (x : c.supp) : H.Adj x.val (move c x).val := by
    obtain ⟨i, rfl⟩ := (f c).surjective x
    simp only [move, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact hf c i
  have double (c : H.ConnectedComponent) (x : c.supp) : move c (move c x) ≠ x := by
    obtain ⟨i, rfl⟩ := (f c).surjective x
    letI := kpos c
    simp only [move, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    intro he
    have hi : (i + 1) + 1 = i := (f c).injective he
    have oneLt : 1 < k c := by have := hk c; omega
    have two : (1 : Fin (k c)) + 1 = 2 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt oneLt]
      rfl
    have hz : (2 : Fin (k c)) = 0 := by
      rw [add_assoc, two] at hi
      exact add_left_cancel (hi.trans (add_zero i).symm)
    have hz' := congrArg Fin.val hz
    change 2 % k c = 0 at hz'
    rw [Nat.mod_eq_of_lt (hk c)] at hz'
    omega
  let e : (Σ c : H.ConnectedComponent, c.supp) ≃ V := Equiv.sigmaFiberEquiv H.connectedComponentMk
  let p := Equiv.sigmaCongrRight move
  refine ⟨e.permCongr p, fun v => ?_⟩
  obtain ⟨⟨c, x⟩, rfl⟩ := e.surjective v
  have hx : H.Adj x.val (move c x).val := step c x
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  change G.Adj x.val (move c x).val ∧ (move c x).val ≠ m x.val ∧
    (move c (move c x)).val ≠ x.val
  exact ⟨hx.1, hx.2, fun he => double c x (Subtype.ext he)⟩

end OMA.P_mo_210576_R1_H2_R1_H2_R1_H2_R1_H2

open OMA.P_mo_210576_R1_H2_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ _ G _ cubic m invol adj
  exact orientCycles G cubic m invol adj

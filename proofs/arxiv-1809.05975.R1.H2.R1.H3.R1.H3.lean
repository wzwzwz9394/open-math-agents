import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1809_05975_R1_H2_R1_H3_R1_H3

open OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1

private theorem connected_branch_union {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W}
    {B : W → Set V} (hB : ∀ w, (G.induce (B w)).Connected)
    (hedge : ∀ u v, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)
    {U : Set W} (hU : (H.induce U).Connected) :
    (G.induce {x | ∃ u ∈ U, x ∈ B u}).Connected := by
  let S : Set V := {x | ∃ u ∈ U, x ∈ B u}
  let embed (u : U) : (G.induce (B u.val)) →g (G.induce S) :=
    { toFun := fun x => ⟨x.val, ⟨u.val, u.property, x.property⟩⟩
      map_rel' := fun h => h }
  have inside (u : U) (x y : S) (hx : x.val ∈ B u.val) (hy : y.val ∈ B u.val) :
      (G.induce S).Reachable x y :=
    ((hB u.val) ⟨x.val, hx⟩ ⟨y.val, hy⟩).map (embed u)
  have lift_walk : ∀ {a b : U}, (H.induce U).Walk a b →
      ∀ (x y : S), x.val ∈ B a.val → y.val ∈ B b.val →
        (G.induce S).Reachable x y := by
    intro a b p
    induction p with
    | nil => exact inside _
    | @cons a b c hab p ih =>
      intro x y hx hy
      obtain ⟨z, hz, w, hw, hzw⟩ := hedge a.val b.val hab
      let z' : S := ⟨z, ⟨a.val, a.property, hz⟩⟩
      let w' : S := ⟨w, ⟨b.val, b.property, hw⟩⟩
      exact (inside a x z' hx hz).trans
        ((show (G.induce S).Adj z' w' from hzw).reachable.trans (ih w' y hw hy))
  obtain ⟨u⟩ := hU.nonempty
  obtain ⟨x⟩ := (hB u.val).nonempty
  letI : Nonempty ↥S := ⟨embed u x⟩
  change (G.induce S).Connected
  refine ⟨?_⟩
  intro a b
  obtain ⟨u₁, hu₁, ha⟩ := a.property
  obtain ⟨u₂, hu₂, hb⟩ := b.property
  obtain ⟨p⟩ := hU ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  exact lift_walk p a b ha hb

end OMA.P_arxiv_1809_05975_R1_H2_R1_H3_R1_H3

open OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1
open OMA.P_arxiv_1809_05975_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1.H3 := by
  intro V W G H hminor hcomplete
  obtain ⟨B, hB, hdisjoint, hedge⟩ := hminor
  obtain ⟨C, hC, hCdisjoint, hCedge⟩ := hcomplete
  refine ⟨fun i => {x | ∃ u ∈ C i, x ∈ B u}, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨u, hu⟩ := (hC i).1
    obtain ⟨x, hx⟩ := (hB u).1
    exact ⟨⟨x, u, hu, hx⟩, connected_branch_union (fun w => (hB w).2) hedge (hC i).2⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨u, hui, hxu⟩ ⟨v, hvj, hxv⟩
    have huv : u ≠ v := fun heq => (Set.disjoint_left.mp (hCdisjoint i j hij)) (heq ▸ hui) hvj
    exact (Set.disjoint_left.mp (hdisjoint u v huv)) hxu hxv
  · intro i j hij
    obtain ⟨u, hui, v, hvj, huv⟩ := hCedge i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := hedge u v huv
    exact ⟨x, ⟨u, hui, hx⟩, y, ⟨v, hvj, hy⟩, hxy⟩

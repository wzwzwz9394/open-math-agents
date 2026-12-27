import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

open CongruenceSubgroup
open scoped Classical

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro m n l _ A γ X hA hX
  let ev : X →+ (Fin n → ZMod l) :=
    { toFun := fun x i => x.val (γ i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have span (x : X) (g : Gamma0 m) :
      x.val g = ∑ j, (A g j : ZMod l) * ev x j := by
    obtain ⟨u, hu, hred⟩ := (hX x.val).mp x.property
    have hc := hA.2.2 (fun t => (u t : ℂ)) (by
      intro a b
      rw [hu, Int.cast_add]) g
    have hi : u g = ∑ j, A g j * u (γ j) := by
      apply Int.cast_injective (α := ℂ)
      simpa only [Int.cast_sum, Int.cast_mul] using hc
    change x.val g = ∑ j, (A g j : ZMod l) * x.val (γ j)
    rw [hred g, hi, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Int.cast_mul, hred]
  have inj : Function.Injective ev := by
    intro x y h
    apply Subtype.ext
    funext g
    rw [span x g, span y g, h]
  have sur : Function.Surjective ev := by
    intro w
    let u (g : Gamma0 m) : ℤ := ∑ j, A g j * ((w j).val : ℤ)
    let x := fun g => (u g : ZMod l)
    have hx : x ∈ X := by
      refine (hX x).mpr ⟨u, ?_, fun _ => rfl⟩
      intro a b
      simp only [u, hA.1, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    refine ⟨⟨x, hx⟩, ?_⟩
    funext i
    change (u (γ i) : ZMod l) = w i
    simp [u, hA.2.1, ite_mul, ZMod.natCast_zmod_val]
  exact ⟨AddEquiv.ofBijective ev ⟨inj, sur⟩, fun _ _ => rfl, span⟩

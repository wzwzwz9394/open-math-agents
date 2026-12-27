import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3

open SimpleGraph
open OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1

private def ProperAway {V : Type} (G : SimpleGraph V) (v : V) (f : V → Fin 4) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → x ≠ v → y ≠ v → f x ≠ f y

private def UsesPair {V : Type} (f : V → Fin 4) (a b x : V) : Prop :=
  f x = f a ∨ f x = f b

private def KempeGraph {V : Type} (G : SimpleGraph V) (v : V) (f : V → Fin 4)
    (a b : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ≠ v ∧ y ≠ v ∧ UsesPair f a b x ∧ UsesPair f a b y
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩
  loopless := by
    constructor
    intro x h
    exact G.irrefl h.1

private def Unlocked {V : Type} (G : SimpleGraph V) (v : V) (f : V → Fin 4) : Prop :=
  (∃ c : Fin 4, ∀ x, G.Adj v x → f x ≠ c) ∨
  ∃ a b, G.Adj v a ∧ G.Adj v b ∧ f a ≠ f b ∧
    (∀ x, G.Adj v x → f x = f a → x = a) ∧
    (∀ x, G.Adj v x → f x = f b → x = b) ∧
    ¬ (KempeGraph G v f a b).Reachable a b

private theorem color_at_vertex {V : Type} {G : SimpleGraph V} (v : V)
    (f : V → Fin 4) (hf : ProperAway G v f)
    (c : Fin 4) (hc : ∀ x, G.Adj v x → f x ≠ c) : G.Colorable 4 := by
  classical
  refine ⟨Coloring.mk (fun x => if x = v then c else f x) ?_⟩
  intro x y hxy
  by_cases hx : x = v
  · subst x
    simpa [hxy.ne.symm] using (hc y hxy).symm
  · by_cases hy : y = v
    · subst y
      simpa [hx] using hc x hxy.symm
    · simpa [hx, hy] using hf hxy hx hy

-- Swap the two colors only in the component of the first singleton neighbor.
theorem extend_unlocked {V : Type} (G : SimpleGraph V) (v : V)
    (f : V → Fin 4) (hf : ProperAway G v f) (hu : Unlocked G v f) : G.Colorable 4 := by
  classical
  rcases hu with ⟨c, hc⟩ | ⟨a, b, ha, hb, hab, hsingleA, hsingleB, hn⟩
  · exact color_at_vertex v f hf c hc
  let K := KempeGraph G v f a b
  let inside : V → Prop := fun x => K.Reachable a x ∧ UsesPair f a b x
  let swap := Equiv.swap (f a) (f b)
  let recolor : V → Fin 4 := fun x => if inside x then swap (f x) else f x
  have on_edge {x y : V} (hxy : G.Adj x y) (hx : x ≠ v) (hy : y ≠ v)
      (hin : inside x) (hpair : UsesPair f a b y) : inside y := by
    have hK : K.Adj x y := ⟨hxy, hx, hy, hin.2, hpair⟩
    exact ⟨hin.1.trans hK.reachable, hpair⟩
  have fixed {x : V} (hx : ¬ UsesPair f a b x) : swap (f x) = f x :=
    Equiv.swap_apply_of_ne_of_ne (fun he => hx (Or.inl he)) (fun he => hx (Or.inr he))
  have hproper : ProperAway G v recolor := by
    intro x y hxy hx hy
    have hne := hf hxy hx hy
    by_cases hix : inside x <;> by_cases hiy : inside y
    · simpa only [recolor, if_pos hix, if_pos hiy] using swap.injective.ne hne
    · have hfixed := fixed (fun hp => hiy (on_edge hxy hx hy hix hp))
      simp only [recolor, if_pos hix, if_neg hiy]
      rwa [← hfixed, swap.injective.ne_iff]
    · have hfixed := fixed (fun hp => hix (on_edge hxy.symm hy hx hiy hp))
      simp only [recolor, if_neg hix, if_pos hiy]
      rwa [← hfixed, swap.injective.ne_iff]
    · simpa only [recolor, if_neg hix, if_neg hiy] using hne
  apply color_at_vertex v recolor hproper (f a)
  intro x hx
  by_cases hix : inside x
  · have hxb : f x ≠ f b := by
      intro he
      have hxeq := hsingleB x hx he
      have hre := hix.1
      rw [hxeq] at hre
      exact hn hre
    have hswap : swap (f b) = f a := Equiv.swap_apply_right _ _
    simp only [recolor, if_pos hix]
    intro he
    exact hxb (swap.injective (he.trans hswap.symm))
  · have hxa : f x ≠ f a := by
      intro he
      have hxeq := hsingleA x hx he
      subst x
      exact hix ⟨Reachable.refl _, Or.inl rfl⟩
    simpa only [recolor, if_neg hix] using hxa

end OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro V G v f hf hu
  exact OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3.extend_unlocked G v f hf hu

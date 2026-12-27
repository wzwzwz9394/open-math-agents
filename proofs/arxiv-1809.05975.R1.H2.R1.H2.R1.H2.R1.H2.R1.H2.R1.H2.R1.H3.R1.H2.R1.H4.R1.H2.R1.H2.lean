import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Project the alternating layers onto the a-layer, moving forward one
step from b. Each orbit there is determined by the two-step return map.
The c-layer contributes its own orbits independently. -/

open Equiv

private abbrev Cy {D : Type} (p : Perm D) := Quotient (Perm.SameCycle.setoid p)
private def cl {D : Type} (p : Perm D) (x : D) : Cy p := Quotient.mk _ x

private lemma step_cl {D : Type} (p : Perm D) (x : D) :
    cl p (p x) = cl p x := Quotient.sound (Perm.SameCycle.refl p x).apply_left

private def descend {D Y : Type} [Finite D] (p : Perm D) (f : D → Y)
    (hf : ∀ x, f (p x) = f x) : Cy p → Y :=
  Quotient.lift f (by
    intro x y h
    obtain ⟨m, -, rfl⟩ := (show p.SameCycle x y from h).exists_pow_eq'
    clear h
    induction m with
    | zero => rfl
    | succ i ih => rw [pow_succ', Perm.mul_apply, hf, ← ih])

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro D _ p a b c u v w hab hbc hac ha hb hc
  have cases3 (i : Fin 3) : i = a ∨ i = b ∨ i = c := by omega
  let f : Fin 3 × D → Cy (v*u) ⊕ Cy w := fun z =>
    if z.1 = a then .inl (cl (v*u) z.2) else
    if z.1 = b then .inl (cl (v*u) (v z.2)) else .inr (cl w z.2)
  have fa (x) : f (a,x) = .inl (cl (v*u) x) := by simp [f]
  have fb (x) : f (b,x) = .inl (cl (v*u) (v x)) := by simp [f, Ne.symm hab]
  have fc (x) : f (c,x) = .inr (cl w x) := by simp [f, Ne.symm hac, Ne.symm hbc]
  have hf : ∀ z, f (p z) = f z := by
    rintro ⟨i,x⟩
    rcases cases3 i with rfl | rfl | rfl
    · rw [ha, fb, fa, ← Perm.mul_apply, step_cl]
    · rw [hb, fa, fb]
    · rw [hc, fc, fc, step_cl]
  let F := descend p f hf
  have hA (x : D) : cl p (a,(v*u) x) = cl p (a,x) := by
    rw [Perm.mul_apply, ← hb, step_cl, ← ha, step_cl]
  have hC (x : D) : cl p (c,w x) = cl p (c,x) := by rw [← hc, step_cl]
  let G := Sum.elim (descend (v*u) (fun x => cl p (a,x)) hA)
    (descend w (fun x => cl p (c,x)) hC)
  have left : Function.LeftInverse G F := by
    intro z
    induction z using Quotient.inductionOn with
    | _ z =>
      obtain ⟨i,x⟩ := z
      change G (f (i,x)) = cl p (i,x)
      rcases cases3 i with rfl | rfl | rfl
      · rw [fa]; rfl
      · rw [fb]
        change cl p (_, v x) = _
        rw [← hb, step_cl]
      · rw [fc]; rfl
  have right : Function.RightInverse G F := by
    rintro (z | z)
    · induction z using Quotient.inductionOn with
      | _ x => exact fa x
    · induction z using Quotient.inductionOn with
      | _ x => exact fc x
  exact (Nat.card_congr (show Cy p ≃ Cy (v*u) ⊕ Cy w from ⟨F,G,left,right⟩)).trans
    Nat.card_sum

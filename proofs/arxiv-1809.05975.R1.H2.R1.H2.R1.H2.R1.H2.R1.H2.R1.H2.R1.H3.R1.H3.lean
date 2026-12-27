import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open SimpleGraph

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  classical
  intro V G hconn weight hnz hclosed
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨Coloring.ofIsEmpty⟩
  obtain ⟨r⟩ := hV
  let paths (v : V) : G.Walk r v := (hconn r v).some
  let value (v : V) := ((paths v).darts.map (fun d => weight d.fst d.snd)).sum
  have extend {u v : V} (e : G.Adj u v) : value u + weight u v = value v := by
    have hp := hclosed r (((paths u).concat e).append (paths v).reverse)
    have hq := hclosed r ((paths v).append (paths v).reverse)
    simp only [Walk.concat_eq_append, Walk.darts_append, List.map_append, List.sum_append] at hp
    simp only [Walk.darts_append, List.map_append, List.sum_append] at hq
    change (value u + (weight u v + 0)) +
      ((paths v).reverse.darts.map (fun d => weight d.fst d.snd)).sum = 0 at hp
    rw [add_zero] at hp
    exact add_right_cancel (hp.trans hq.symm)
  let f : (ZMod 2 × ZMod 2) ≃ Fin 4 :=
    (Fintype.equivFin (ZMod 2 × ZMod 2)).trans (finCongr (by decide +kernel))
  refine ⟨Coloring.mk (fun v => f (value v)) ?_⟩
  intro u v e he
  apply hnz u v e
  have eq := f.injective he
  have hz : value u + weight u v = value u + 0 :=
    (extend e).trans (eq.symm.trans (add_zero _).symm)
  exact add_left_cancel hz

import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Function

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1

open OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
  (next_inj pair_iff side_zero side_one vertex_eq_implies_reach)

noncomputable section

private abbrev Disk := Metric.closedBall (0 : ℂ) 1

private def point (t : ℝ) : Disk := ⟨t.fourierChar, t.fourierChar.2.le⟩

private def PairRel {n : ℕ} (p : Fin n → Fin n) (u v : Disk) : Prop :=
  ∃ (i : Fin n) (t : Icc (0 : ℝ) 1),
    u = point ((i.val + t.val) / n) ∧
    v = point (((p i).val + 1 - t.val) / n)

private abbrev Polygon {n : ℕ} (p : Fin n → Fin n) := Quot (PairRel p)

private def next {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

private def vertex {n : ℕ} (p : Fin n → Fin n) (i : Fin n) : Polygon p :=
  Quot.mk _ (point ((i.val : ℝ) / n))

private theorem vertex_step {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n) (i : Fin n) :
    vertex p i = vertex p (next hn (p i)) := by
  apply Quot.sound
  apply (pair_iff p _ _).2
  exact ⟨i, 0, by norm_num, (side_zero i).symm, by
    rw [sub_zero]
    exact (side_one hn (p i)).symm⟩

theorem cycle : H1 := by
  intro n hn p hp i
  let step : Fin n → Fin n := fun j => next hn (p j)
  have hinj : Injective step := (next_inj hn).comp hp.injective
  have hper : IsPeriodicPt step (Fintype.card (Fin n)).factorial i := by
    change step^[(Fintype.card (Fin n)).factorial] i = i
    rw [injective_iff_iterate_factorial_card_eq_id.mp hinj]
    rfl
  let k := minimalPeriod step i
  have hk : 0 < k := hper.minimalPeriod_pos (Nat.factorial_pos _)
  let v (j : Fin k) := step^[j.val] i
  refine ⟨k, hk, v, ?_, ?_, ?_⟩
  · intro a b hab
    exact Fin.ext (iterate_eq_iterate_iff_of_lt_minimalPeriod a.isLt b.isLt |>.mp hab)
  · intro j
    change step^[(j.val + 1) % k] i = step (step^[j.val] i)
    rw [iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
  · intro j
    constructor
    · intro hj
      obtain ⟨l, hl⟩ := vertex_eq_implies_reach hn p hp i j hj.symm
      refine ⟨⟨l % k, Nat.mod_lt _ hk⟩, ?_⟩
      change step^[l % k] i = j
      rw [iterate_mod_minimalPeriod_eq]
      exact hl
    · rintro ⟨l, rfl⟩
      change vertex p (step^[l.val] i) = vertex p i
      generalize l.val = m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact (vertex_step hn p ((step^[m] i))).symm.trans ih

end

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 :=
  OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1.cycle

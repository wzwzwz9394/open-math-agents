import OMAReductions.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from:
- Evan Sinclair Smith, buchi-palomar, https://github.com/evnsnclr/buchi-palomar,
  commit 32287af3914d1b86cea20df814524c116d8d915a (Apache-2.0)
- OpenAI, openai/math (Apache-2.0)
- The Formal Conjectures Authors, google-deepmind/formal-conjectures (Apache-2.0)
Statement R2 of Buchi.buchi_problem credited to @bigdegenenergy.
This closed atomic reduction tree partitions the 637-module proof of Büchi's problem
into self-contained reductions and leaf proofs (each <= 524,288 B), replacing `diag_bound`
with explicit `BoundCore` proof terms, `scl` with elementary proofs, `opaque` with
`Classical.choose`, and `local notation`/disallowed attributes with plain Lean 4.
-/

namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log)

private theorem _proof_11 (prices : ∀ K : Type, ∀ [Field K] [NumberField K],
      ∃ H : ColdPrice K, HeightPrice.Menu H ∧ Recovery H)
    (stack : BoundSpec) (jump : PriceJump) : NoTransport := by

  intro σ
  refine ⟨threshold σ, ?_⟩
  intro K _ _ d wins tall decodes
  obtain ⟨H, menu, recover⟩ := prices K
  obtain ⟨hU, _⟩ := stack d H decodes
  obtain ⟨i, ipos, step⟩ := small_step (σ := σ)
    (fun j => H.real d.layout (algebraMap _ K ∘ d.U j)) (by
      linear_combination (hU _ σ.N_pos).upper + (hU 1 zero_lt_one).lower)
  refine (jump d H menu recover i ipos (wins i) tall decodes).not_ge (step.trans ?_)
  have hm : (0 : ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos
  gcongr
  exact le_mul_of_one_le_left hm.le (by norm_num)

end OAI.NumberTheory.ABC.Cost

theorem OMA.solution : OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact @OAI.NumberTheory.ABC.Cost._proof_11

import OMAReductions.R_Buchi_buchi_problem_R2_H2_R1_H2_R1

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

namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
open NumberField
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p) [NumberField K]

private theorem _proof_2 {s : Set (GK K)} (hs : s ∈ 𝓝 1) : ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : localGal K ι),
      (g : GQp p) ∈ inertia p → resK K ι g ∈ s := by

  rw [nhds_subtype] at hs
  obtain ⟨t, ht, h⟩ := hs
  exact (eventually_resQ_mem ht).mono fun _ hu ι _ hg => h (hu ι _ hg)

end OAI.NumberTheory.Transcendence.Arith.Local

theorem OMA.solution : OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1.H1 := by
  intro _ _ K _ _ _ hs
  exact @OAI.NumberTheory.Transcendence.Arith.Local._proof_2 K _ _ hs

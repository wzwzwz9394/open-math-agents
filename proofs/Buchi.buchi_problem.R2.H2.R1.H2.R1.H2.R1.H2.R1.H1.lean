import OMAReductions.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1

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

namespace OAI.NumberTheory.Transcendence
open MvPolynomial
variable {K ι : Type 0} [Field K]

private theorem _proof_4 {k σ : Type 0} [Field k] {S : Set (ι → K)} (φ : k →+* K)
    (P : ι → MvPolynomial σ k) (s : σ → Set k) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → k, (∀ i, x i ∈ s i) → (φ ∘ eval x ∘ P) ∈ S) (y : σ → K) : (eval₂Hom φ y ∘ P) ∈ zcl S := by

  have he : eval₂Hom φ y ∘ P = eval y ∘ (map φ ∘ P) :=
    funext fun i ↦ (eval_map φ y (P i)).symm
  rw [he]
  refine mem_zcl_of_grid _ (fun i ↦ φ '' s i)
    (fun i ↦ (hs i).image φ.injective.injOn) ?_ _
  rintro z hz
  choose x hx hxz using hz
  rw [← show φ ∘ x = z from funext hxz,
    ← show φ ∘ eval x ∘ P = eval (φ ∘ x) ∘ (map φ ∘ P) from
      funext fun i ↦ map_eval φ x (P i)]
  exact h x hx

end OAI.NumberTheory.Transcendence

theorem OMA.solution : OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact @OAI.NumberTheory.Transcendence._proof_4

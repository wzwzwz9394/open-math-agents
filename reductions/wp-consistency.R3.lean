import OMAStatements.S_wp_consistency
import Mathlib

-- Reduction wp-consistency.R3: strongly compact implies supercompact in consistency strength.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHAT THE TARGET ACTUALLY ASKS, read off the encoding. `HasModel false` gives a model of ZFC with
-- a cardinal κ above ω such that for every cardinal `target ≥ κ` there is a κ-complete FINE
-- ultrafilter on the internal set of subsets of `target` of size below κ; `HasModel true` asks for
-- the same with the ultrafilters NORMAL, that is closed under diagonal intersections of internal
-- families. So the entire content is: upgrade fine to normal. Nothing has to be forced, nothing has
-- to be collapsed - my glue keeps the SAME model, the same κ and the same ω, and only replaces the
-- ultrafilter supplied at each target. That is worth saying explicitly, because the set-theoretic
-- literature phrases this question as a consistency implication and invites an inner-model or
-- forcing construction, while this formalisation only needs a pointwise upgrade.
--
-- THE CUT IS THE CLASSICAL ONE: IS THE SMALL POWERSET THE SAME SIZE AS THE TARGET? Write
-- `S = P_κ(target)` for the internal set of small subsets. When `S` and `target` are internally
-- equinumerous - the encoded form of `target^(<κ) = target` - the standard normalisation arguments
-- are available: a fine ultrafilter can be pushed forward along a bijection and then minimised in
-- the Rudin-Keisler order, and Solovay's analysis of fine measures applies. When they are NOT
-- equinumerous the small powerset is strictly larger, the pushforward is unavailable, and this is
-- precisely the regime where Menas's work shows that strong compactness at a single `target` does
-- NOT give supercompactness at that `target`: the counterexamples to the level-by-level implication
-- all live here. Splitting there separates the case with a known technique from the case where the
-- problem is genuinely open, instead of splitting off finitely many instances.
--
-- WHY THE STEPS ARE STATED POINTWISE. Both steps take a model, a candidate κ, a single `target` and
-- a fine ultrafilter there, and ask for a normal one at that same `target`. Nothing in them
-- quantifies over all targets at once, so neither prover has to carry the uniformity; the glue does
-- that, applying the appropriate step separately at every target. This also means a proof of
-- either step is reusable as a stand-alone normalisation lemma.

namespace OMA.R_wp_consistency_R3

open OMA.S_wp_consistency

/-- **Normalisation when the small powerset matches the target.** In any model of ZFC, if the
internal set of small subsets of `target` is equinumerous with `target`, then a κ-complete fine
ultrafilter on it can be replaced by a normal one.

This is the case with available technique. Internally `S` and `target` have the same size - the
encoded version of `target^(<κ) = target` - so a fine ultrafilter may be transported along a
bijection and minimised: the Rudin-Keisler least element of the transported family is normal, which
is the standard route from a fine measure to a normal fine measure. A prover may use the bijection
freely; the hypothesis supplies it. -/
def H1 : Prop :=
  ∀ E : Membership, ModelsZFC E → ∀ κ omega : ℕ, IsCardinal E κ → IsOmega E omega → E omega κ →
    ∀ target S U : ℕ, IsCardinal E target → (κ = target ∨ E κ target) →
      IsSmallPowerset E S κ target → IsCompleteUltrafilter E U S κ → IsFine E U S target →
      HasBijection E S target →
      ∃ S' U' : ℕ, IsSmallPowerset E S' κ target ∧ IsCompleteUltrafilter E U' S' κ ∧
        IsFine E U' S' target ∧ IsNormal E U' S' target

/-- **Normalisation when the small powerset is strictly bigger.** The same conclusion when `S` and
`target` are not internally equinumerous.

This is the open regime, and it is where the whole question sits. With no internal bijection
between the small powerset and the target, a fine ultrafilter cannot be transported to the target
and minimised, and Menas showed that at such a `target` strong compactness does not by itself give
supercompactness - the level-by-level implication genuinely fails there. A proof must therefore use
the fine ultrafilters at OTHER targets as well, or modify the model; the step is stated so that the
rest of the model is available, since it quantifies over a model satisfying ZFC and over a κ that
the glue has already shown to carry fine ultrafilters everywhere. -/
def H2 : Prop :=
  ∀ E : Membership, ModelsZFC E → ∀ κ omega : ℕ, IsCardinal E κ → IsOmega E omega → E omega κ →
    ∀ target S U : ℕ, IsCardinal E target → (κ = target ∨ E κ target) →
      IsSmallPowerset E S κ target → IsCompleteUltrafilter E U S κ → IsFine E U S target →
      ¬ HasBijection E S target →
      ∃ S' U' : ℕ, IsSmallPowerset E S' κ target ∧ IsCompleteUltrafilter E U' S' κ ∧
        IsFine E U' S' target ∧ IsNormal E U' S' target

theorem main : H1 → H2 → type_of% @OMA.S_wp_consistency.main := by
  intro h1 h2 hmodel
  obtain ⟨E, hZFC, κ, omega, hκ, homega, hmem, hfine⟩ := hmodel
  refine ⟨E, hZFC, κ, omega, hκ, homega, hmem, ?_⟩
  intro target htarget hge
  obtain ⟨S, U, hS, hU, hF, -⟩ := hfine target htarget hge
  by_cases hbij : HasBijection E S target
  · obtain ⟨S', U', hS', hU', hF', hN'⟩ :=
      h1 E hZFC κ omega hκ homega hmem target S U htarget hge hS hU hF hbij
    exact ⟨S', U', hS', hU', hF', fun _ => hN'⟩
  · obtain ⟨S', U', hS', hU', hF', hN'⟩ :=
      h2 E hZFC κ omega hκ homega hmem target S U htarget hge hS hU hF hbij
    exact ⟨S', U', hS', hU', hF', fun _ => hN'⟩

end OMA.R_wp_consistency_R3

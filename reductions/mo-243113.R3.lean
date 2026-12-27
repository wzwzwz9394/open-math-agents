import OMAStatements.S_mo_243113
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Regular.ProjectiveDimension
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Depth.Rees

-- Reduction mo-243113.R3 of Inverse limit of Noetherian rings
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_243113_R3

/-!
# A reduction using denominators outside a finite-height prime

Credit: @PythonProgrammer77 and Codex (GPT-6).
The complete-stage methods and the use of syzygies in the desk notes
by @JJYYY-JJY and @PythonProgrammer77 motivated this argument.

Full stabilization of projected linear relations fails even in complete
towers, as shown by the recursive cubic counterexample in the desk notes.
H1 allows one multiplier outside the chosen prime for each colon. The remaining three
inputs involve complete towers only. H2 tests local membership using all
finite projections. H3 describes zero divisors on regular cuts by means of
a finite list of minimal primes. H4 deals with regularity at finite height.

First prove that products of any two members of the stagewise closure
of a finite ideal lie in the ideal. Koszul relations correct the
incompatibility of arbitrary lifts after multiplication. Thus prime
ideals contract without using any of the four hypotheses.
H3 alone implies the sharp height bound for minimal primes of these
regular cuts via a long exact Ext sequence argument. Using H4, lift a
minimal generating set at the localization to a regular sequence by
perturbation modulo the square of the prime. Separate components to get
one denominator clearing the whole prime into a finite ideal. Lift Q exactly
to a prime of finite height. At each step of the prime avoidance argument
we perturb the new element by a member of the saturation of the preceding
ideal. It avoids the components lost under localization, yet still raises
the height of the contracted saturated ideal. This is needed because
contraction of arbitrary finite ideals before localization can fail.

Recover lifting for arbitrary rows by correcting their first coefficient
with H1 and applying induction at an intermediate stage. Use this
to approximate completed relations
after multiplication by one element outside Q. Exact lifting of Q ensures
that this element avoids the chosen prime upstairs. H2 upgrades the
approximation to flatness there. Faithfully flat descent finishes.
-/
/-!
We use the regular local ring and projective dimension results from
mo-243113.R2 by @PythonProgrammer77, adapted there from @Rickxscz.
The completion and faithfully flat descent arguments are from
mo-243113.R2.H1.R1 by @justinehler. Both are included below so the
proof only imports the statement and Mathlib.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/proofs/wp-bass-quillen-conjecture.R1.H1.R2.H1.lean#L16-L1759 (via LTS Wiki)
-- The stagewise regularity and factoriality arguments are adapted from @Rickxscz, PR #180234.
-- The finite free resolution argument is adapted to use recursion on the length.
namespace AuslanderBuchsbaum

open IsLocalRing Ideal Module CategoryTheory Abelian
open scoped Pointwise TensorProduct

/-! ### Section 1: Regular local rings are integral domains -/

lemma maximalIdeal_ne_sq_of_ne_bot {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (h : maximalIdeal R ≠ ⊥) : ¬ (maximalIdeal R ≤ maximalIdeal R ^ 2) := by
  intro hle
  apply h
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
    (IsNoetherian.noetherian _)
  · simpa [sq, smul_eq_mul] using hle
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]

lemma exists_notMem_sq_and_notMem_primes {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (h : maximalIdeal R ≠ ⊥)
    {S : Set (Ideal R)} (hSfin : S.Finite)
    (hSprime : ∀ P ∈ S, P.IsPrime) (hSne : ∀ P ∈ S, P ≠ maximalIdeal R) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ P ∈ S, x ∉ P := by
  by_contra! hall
  let S' : Set (Ideal R) := insert (maximalIdeal R ^ 2) S
  have hS'fin : S'.Finite := hSfin.insert _
  have hcov : ((maximalIdeal R : Set R) ⊆ ⋃ I ∈ S', (I : Set R)) := by
    intro x hx
    by_cases hx2 : x ∈ maximalIdeal R ^ 2
    · exact Set.mem_biUnion (Set.mem_insert _ _) hx2
    · obtain ⟨P, hPS, hxP⟩ := hall x hx hx2
      exact Set.mem_biUnion (Set.mem_insert_of_mem _ hPS) hxP
  have hsub := (Ideal.subset_union_prime_finite (f := id) hS'fin
    (maximalIdeal R ^ 2) (maximalIdeal R ^ 2)
    (fun I hI hne _ => hSprime I ((Set.mem_insert_iff.mp hI).resolve_left hne))).mp hcov
  obtain ⟨I, hIS', hle⟩ := hsub
  rcases Set.mem_insert_iff.mp hIS' with rfl | hIS
  · exact maximalIdeal_ne_sq_of_ne_bot h hle
  · have heq : I = maximalIdeal R :=
      le_antisymm (le_maximalIdeal (hSprime I hIS).ne_top) hle
    exact hSne I hIS heq

lemma toCotangent_ne_zero_of_notMem_sq {R : Type*} [CommRing R] [IsLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    (maximalIdeal R).toCotangent ⟨x, hx⟩ ≠ 0 := by
  intro h0
  rw [Ideal.toCotangent_eq_zero] at h0
  exact hx2 h0

lemma exists_ideal_compl_of_notMem_sq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ (n : ℕ) (y : Fin n → R),
      n + 1 = (maximalIdeal R).spanFinrank ∧
      (∀ i, y i ∈ maximalIdeal R) ∧
      Ideal.span {x} ⊔ Ideal.span (Set.range y) = maximalIdeal R ∧
      x ∉ Ideal.span (Set.range y) ⊔ maximalIdeal R ^ 2 := by
  classical
  let k := ResidueField R
  let v₀ : CotangentSpace R := (maximalIdeal R).toCotangent ⟨x, hx⟩
  have hv₀ : v₀ ≠ 0 := toCotangent_ne_zero_of_notMem_sq hx hx2
  let L : Submodule k (CotangentSpace R) := Submodule.span k {v₀}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl L
  have : Module.Finite R (maximalIdeal R) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Module.Finite R (CotangentSpace R) :=
    Module.Finite.of_surjective (maximalIdeal R).toCotangent (Ideal.toCotangent_surjective _)
  have : Module.Finite k (CotangentSpace R) :=
    Module.Finite.of_restrictScalars_finite R k (CotangentSpace R)
  have hdimL : Module.finrank k L = 1 := finrank_span_singleton hv₀
  have hdimSum : Module.finrank k L + Module.finrank k W = Module.finrank k (CotangentSpace R) :=
    Submodule.finrank_add_eq_of_isCompl hW
  have hrank : (maximalIdeal R).spanFinrank = Module.finrank k (CotangentSpace R) :=
    IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg (IsNoetherian.noetherian _)
  let n := Module.finrank k W
  let bW : Basis (Fin n) k W := Module.finBasis k W
  have hsurj : Function.Surjective (maximalIdeal R).toCotangent := Ideal.toCotangent_surjective _
  choose ymem hy using fun i : Fin n => hsurj (bW i).1
  let y : Fin n → R := fun i => (ymem i).1
  refine ⟨n, y, by omega, fun i => (ymem i).2, ?_, ?_⟩
  · let J : Ideal R := Ideal.span {x} ⊔ Ideal.span (Set.range y)
    have hJle : J ≤ maximalIdeal R := by
      refine sup_le ((Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx) ?_
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (ymem i).2
    refine le_antisymm hJle ?_
    have hcot : maximalIdeal R ≤ J ⊔ maximalIdeal R • maximalIdeal R := by
      intro z hz
      have hmem : (maximalIdeal R).toCotangent ⟨z, hz⟩ ∈ L ⊔ W := by rw [hW.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hmem
      obtain ⟨u, huL, w, hwW, huw⟩ := hmem
      rw [Submodule.mem_span_singleton] at huL
      obtain ⟨c, rfl⟩ := huL
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hwrep : w = ∑ i : Fin n, bW.repr ⟨w, hwW⟩ i • (bW i).1 := by
        have h : (⟨w, hwW⟩ : W) = ∑ i : Fin n, bW.repr ⟨w, hwW⟩ i • bW i :=
          (bW.sum_repr ⟨w, hwW⟩).symm
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val h
      choose coeff hcoeff using fun i : Fin n => Ideal.Quotient.mk_surjective (bW.repr ⟨w, hwW⟩ i)
      let t : R := r * x + ∑ i : Fin n, coeff i * y i
      have htJ : t ∈ J := by
        apply Ideal.add_mem
        · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ r (Ideal.subset_span rfl))
        · apply Ideal.mem_sup_right
          apply Ideal.sum_mem
          intro i _
          exact Ideal.mul_mem_left _ (coeff i) (Ideal.subset_span ⟨i, rfl⟩)
      have htm : t ∈ maximalIdeal R := hJle htJ
      have htcot : (maximalIdeal R).toCotangent ⟨t, htm⟩ = (maximalIdeal R).toCotangent ⟨z, hz⟩ := by
        rw [← huw, hwrep]
        have h1 : (⟨t, htm⟩ : maximalIdeal R) =
            r • (⟨x, hx⟩ : maximalIdeal R) + ∑ i : Fin n, coeff i • ymem i := by
          ext
          simp [t, y, smul_eq_mul]
        have hterm1 : (maximalIdeal R).toCotangent (r • (⟨x, hx⟩ : maximalIdeal R)) =
            (Ideal.Quotient.mk (maximalIdeal R) r) • v₀ := by
          rw [map_smul]
          rfl
        have hterm2 : ∑ i : Fin n, (maximalIdeal R).toCotangent (coeff i • ymem i) =
            ∑ i : Fin n, bW.repr ⟨w, hwW⟩ i • (bW i).1 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, hy i, ← hcoeff i]
          rfl
        rw [h1, map_add, map_sum, hterm1, hterm2]
        rfl
      have hdiff : z - t ∈ maximalIdeal R ^ 2 := by
        have hsub0 : (maximalIdeal R).toCotangent (⟨z - t, Ideal.sub_mem _ hz htm⟩ : maximalIdeal R) = 0 := by
          have : (⟨z - t, Ideal.sub_mem _ hz htm⟩ : maximalIdeal R) = ⟨z, hz⟩ - ⟨t, htm⟩ := rfl
          rw [this, map_sub, htcot, sub_self]
        rwa [Ideal.toCotangent_eq_zero] at hsub0
      have hz_eq : z = t + (z - t) := by ring
      rw [hz_eq]
      exact Ideal.add_mem _ (Ideal.mem_sup_left htJ)
        (Ideal.mem_sup_right (by simpa [sq, smul_eq_mul] using hdiff))
    exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) hcot
  · intro hxmem
    rw [Submodule.mem_sup] at hxmem
    obtain ⟨u, hu, s, hs, hxs⟩ := hxmem
    have hyle : Ideal.span (Set.range y) ≤ maximalIdeal R := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (ymem i).2
    have hum : u ∈ maximalIdeal R := hyle hu
    have hsm : s ∈ maximalIdeal R := (Ideal.pow_le_self (by decide : 2 ≠ 0)) hs
    have hv₀_eq : v₀ = (maximalIdeal R).toCotangent ⟨u, hum⟩ := by
      have h1 : (⟨x, hx⟩ : maximalIdeal R) = ⟨u, hum⟩ + ⟨s, hsm⟩ := by ext; exact hxs.symm
      rw [show v₀ = (maximalIdeal R).toCotangent ⟨x, hx⟩ from rfl, h1, map_add,
        (Ideal.toCotangent_eq_zero (maximalIdeal R) ⟨s, hsm⟩).mpr hs, add_zero]
    have huW_gen : ∀ u', u' ∈ Ideal.span (Set.range y) →
        ∀ hu'm : u' ∈ maximalIdeal R, (maximalIdeal R).toCotangent ⟨u', hu'm⟩ ∈ W := by
      intro u' hu'
      induction hu' using Submodule.span_induction with
      | mem a ha =>
        intro ham
        obtain ⟨i, rfl⟩ := ha
        change (maximalIdeal R).toCotangent (ymem i) ∈ W
        rw [hy i]
        exact (bW i).2
      | zero =>
        intro _
        change (maximalIdeal R).toCotangent (0 : maximalIdeal R) ∈ W
        rw [map_zero]
        exact W.zero_mem
      | add a b ha hb iha ihb =>
        intro habm
        have ham : a ∈ maximalIdeal R := hyle ha
        have hbm : b ∈ maximalIdeal R := hyle hb
        have : (⟨a + b, habm⟩ : maximalIdeal R) = ⟨a, ham⟩ + ⟨b, hbm⟩ := rfl
        rw [this, map_add]
        exact W.add_mem (iha ham) (ihb hbm)
      | smul r a ha iha =>
        intro hram
        have ham : a ∈ maximalIdeal R := hyle ha
        have : (⟨r • a, hram⟩ : maximalIdeal R) = r • ⟨a, ham⟩ := rfl
        rw [this, map_smul]
        exact W.smul_mem (Ideal.Quotient.mk (maximalIdeal R) r) (iha ham)
    have hmemLW : v₀ ∈ L ⊓ W := ⟨Submodule.subset_span rfl, hv₀_eq ▸ huW_gen u hu hum⟩
    rw [hW.inf_eq_bot] at hmemLW
    exact hv₀ hmemLW

lemma isLocalRing_quotient_of_ne_top {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I ≠ ⊤) : IsLocalRing (R ⧸ I) := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

lemma maximalIdeal_quotient_eq_map {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I ≠ ⊤) :
    let _ := isLocalRing_quotient_of_ne_top hI
    maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) := by
  let _ := isLocalRing_quotient_of_ne_top hI
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  exact (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).symm

lemma mk_mem_map_iff_mem_sup {R : Type*} [CommRing R] (I J : Ideal R) (r : R) :
    Ideal.Quotient.mk I r ∈ J.map (Ideal.Quotient.mk I) ↔ r ∈ J ⊔ I := by
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · rintro ⟨a, ha, har⟩
    have hdiff : r - a ∈ I := (Ideal.Quotient.eq (I := I)).mp har.symm
    have : r = a + (r - a) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left ha) (Ideal.mem_sup_right hdiff)
  · intro hr
    rw [Submodule.mem_sup] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := hr
    exact ⟨a, ha, by rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]⟩

lemma spanFinrank_maximalIdeal_quotient_span_singleton {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
    let _ := isLocalRing_quotient_of_ne_top hne
    (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank := by
  have hne : Ideal.span {x} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal R).ne_top
      (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
  let _ := isLocalRing_quotient_of_ne_top hne
  have hmap : maximalIdeal (R ⧸ Ideal.span {x}) = (maximalIdeal R).map (Ideal.Quotient.mk _) :=
    maximalIdeal_quotient_eq_map hne
  obtain ⟨n, y, hn, _, hspan, _⟩ := exists_ideal_compl_of_notMem_sq hx hx2
  have hle : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ n := by
    have heq : maximalIdeal (R ⧸ Ideal.span {x}) =
        Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk (Ideal.span {x}) (y i))) := by
      rw [hmap, ← hspan, Ideal.map_sup, Ideal.map_span, Ideal.map_span]
      have hx0 : Ideal.span (Ideal.Quotient.mk (Ideal.span {x}) '' {x}) = ⊥ := by
        rw [Set.image_singleton]
        have hmk0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
        rw [hmk0, Ideal.span_singleton_zero]
      rw [hx0, bot_sup_eq]
      congr 1
      ext z
      simp
    rw [heq]
    calc (Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk (Ideal.span {x}) (y i)))).spanFinrank
        ≤ (Set.range (fun i : Fin n => Ideal.Quotient.mk (Ideal.span {x}) (y i))).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)
      _ ≤ (Set.univ : Set (Fin n)).ncard := by
          rw [← Set.image_univ]
          exact Set.ncard_image_le Set.finite_univ
      _ = n := by simp
  have hge : (maximalIdeal R).spanFinrank ≤ (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by
    have hfg : (maximalIdeal (R ⧸ Ideal.span {x})).FG := IsNoetherian.noetherian _
    let s := (maximalIdeal (R ⧸ Ideal.span {x})).generators
    have hsfin : s.Finite := Submodule.FG.finite_generators hfg
    have hscard : s.ncard = (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank :=
      Submodule.FG.generators_ncard hfg
    have hsspan : Ideal.span s = maximalIdeal (R ⧸ Ideal.span {x}) :=
      (maximalIdeal (R ⧸ Ideal.span {x})).span_generators
    choose lift hlift using fun z : R ⧸ Ideal.span {x} =>
      Ideal.Quotient.mk_surjective (I := Ideal.span {x}) z
    let t : Set R := insert x (lift '' s)
    have htspan : Ideal.span t = maximalIdeal R := by
      apply le_antisymm
      · rw [Ideal.span_le]
        intro r hr
        rcases Set.mem_insert_iff.mp hr with rfl | ⟨z, hz, rfl⟩
        · exact hx
        · have hz' : Ideal.Quotient.mk (Ideal.span {x}) (lift z) ∈ maximalIdeal (R ⧸ Ideal.span {x}) := by
            rw [hlift z, ← hsspan]
            exact Ideal.subset_span hz
          rw [hmap, mk_mem_map_iff_mem_sup] at hz'
          have hle' : maximalIdeal R ⊔ Ideal.span {x} = maximalIdeal R :=
            sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx)
          rwa [hle'] at hz'
      · intro r hr
        have hrm : Ideal.Quotient.mk (Ideal.span {x}) r ∈ Ideal.span s := by
          rw [hsspan, hmap]
          exact Ideal.mem_map_of_mem _ hr
        have hmap_t : Ideal.map (Ideal.Quotient.mk (Ideal.span {x})) (Ideal.span (lift '' s)) = Ideal.span s := by
          rw [Ideal.map_span, ← Set.image_comp]
          have : (Ideal.Quotient.mk (Ideal.span {x}) ∘ lift) '' s = s := by
            ext z
            simp [hlift]
          rw [this]
        rw [← hmap_t, mk_mem_map_iff_mem_sup] at hrm
        rw [show t = {x} ∪ (lift '' s) from rfl, Ideal.span_union, sup_comm]
        exact hrm
    calc (maximalIdeal R).spanFinrank
        = (Ideal.span t).spanFinrank := by rw [htspan]
      _ ≤ t.ncard := Submodule.spanFinrank_span_le_ncard_of_finite ((hsfin.image lift).insert x)
      _ ≤ (lift '' s).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ s.ncard + 1 := Nat.add_le_add_right (Set.ncard_image_le hsfin) 1
      _ = (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by rw [hscard]
  omega

lemma isRegularLocalRing_quotient_span_singleton {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
    let _ := isLocalRing_quotient_of_ne_top hne
    IsRegularLocalRing (R ⧸ Ideal.span {x}) := by
  have hne : Ideal.span {x} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal R).ne_top
      (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
  let _ := isLocalRing_quotient_of_ne_top hne
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hsf := spanFinrank_maximalIdeal_quotient_span_singleton hx hx2
  have hreg : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have hdim : ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by
    have h1 := ringKrullDim_le_ringKrullDim_quotSMulTop_succ hx
    have heq : x • (⊤ : Ideal R) = Ideal.span {x} := by
      ext z
      rw [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton]
      exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, trivial, hy.symm⟩⟩
    rwa [heq] at h1
  have hcast : ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) + (1 : ℕ) ≤
      ringKrullDim (R ⧸ Ideal.span {x}) + (1 : ℕ) := by
    calc ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) + (1 : ℕ)
        = (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
          norm_cast
      _ = ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := by rw [hsf]
      _ = ringKrullDim R := hreg
      _ ≤ ringKrullDim (R ⧸ Ideal.span {x}) + (1 : ℕ) := by simpa using hdim
  exact ENat.WithBot.add_le_add_natCast_right_iff.mp hcast

lemma isDomain_of_isPrime_bot {R : Type*} [CommRing R] (h : (⊥ : Ideal R).IsPrime) : IsDomain R := by
  have hnt : Nontrivial R := ⟨⟨0, 1, fun h01 => h.ne_top
    (Ideal.eq_top_of_isUnit_mem ⊥ (by rw [← h01]; exact zero_mem _) isUnit_one)⟩⟩
  have hnz : NoZeroDivisors R := ⟨fun {a b} hab => by
    have hmem : a * b ∈ (⊥ : Ideal R) := Ideal.mem_bot.mpr hab
    simpa only [Ideal.mem_bot] using h.mem_or_mem hmem⟩
  exact NoZeroDivisors.to_isDomain R

lemma isField_of_spanFinrank_maximalIdeal_zero {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hd : (maximalIdeal R).spanFinrank = 0) : IsField R := by
  have hbot : maximalIdeal R = ⊥ := by
    have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian _
    have hcard : (maximalIdeal R).generators.ncard = 0 := by
      rw [Submodule.FG.generators_ncard hfg, hd]
    have hemp : (maximalIdeal R).generators = ∅ :=
      (Set.ncard_eq_zero (Submodule.FG.finite_generators hfg)).mp hcard
    rw [← (maximalIdeal R).span_generators, hemp]
    exact Submodule.span_empty
  exact (IsLocalRing.isField_iff_maximalIdeal_eq).mpr hbot

lemma isDomain_of_isRegularLocalRing_aux :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d → IsDomain R
  | 0, R, _, _, hd => by
    let : Field R := (isField_of_spanFinrank_maximalIdeal_zero hd).toField
    infer_instance
  | d + 1, R, _, _, hd => by
    have hne_bot : maximalIdeal R ≠ ⊥ := by
      intro hbot
      have : (maximalIdeal R).spanFinrank = 0 := by simp [hbot]
      omega
    have hmin_fin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    have hmin_prime : ∀ P ∈ minimalPrimes R, P.IsPrime := fun P hP => hP.1.1
    have hmin_ne_max : ∀ P ∈ minimalPrimes R, P ≠ maximalIdeal R := by
      intro P hP hEq
      have hdim0 : ringKrullDim R ≤ 0 := by
        have hzero : Ring.KrullDimLE 0 R := by
          rw [Ring.krullDimLE_zero_iff_forall_minimalPrimes_isMaximal]
          intro Q hQ
          have hle : Q ≤ maximalIdeal R := le_maximalIdeal hQ.1.1.ne_top
          rw [← hEq] at hle
          have hQeq : Q = P := le_antisymm hle (hP.2 ⟨hQ.1.1, bot_le⟩ hle)
          rw [hQeq, hEq]
          exact maximalIdeal.isMaximal R
        exact hzero.krullDim_le
      have hreg : ((d + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim R := by
        rw [← hd]
        exact IsRegularLocalRing.spanFinrank_maximalIdeal
      rw [← hreg] at hdim0
      have : d + 1 ≤ 0 := by exact_mod_cast hdim0
      omega
    obtain ⟨x, hx, hx2, hxnot⟩ :=
      exists_notMem_sq_and_notMem_primes hne_bot hmin_fin hmin_prime hmin_ne_max
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
    let _ : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_of_ne_top hne
    have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      isRegularLocalRing_quotient_span_singleton hx hx2
    have hsf : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by
      have := spanFinrank_maximalIdeal_quotient_span_singleton hx hx2
      omega
    have hdomQ : IsDomain (R ⧸ Ideal.span {x}) :=
      isDomain_of_isRegularLocalRing_aux d (R ⧸ Ideal.span {x}) hsf
    have hprime_x : (Ideal.span {x}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime (Ideal.span {x})).mp hdomQ
    obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := Ideal.span {x}) bot_le
    have : P.IsPrime := hPmin.1.1
    have hxP : x ∉ P := hxnot P hPmin
    have hPsmul : P ≤ Ideal.span {x} • P := by
      intro a ha
      have ha' : a ∈ Ideal.span {x} := hPle ha
      rw [Ideal.mem_span_singleton] at ha'
      obtain ⟨r, rfl⟩ := ha'
      have hr : r ∈ P := (hPmin.1.1.mem_or_mem ha).resolve_left hxP
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) hr
    have hPbot : P = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) P
        (IsNoetherian.noetherian P) hPsmul
        (((Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx).trans
          (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]))
    exact isDomain_of_isPrime_bot (hPbot ▸ hPmin.1.1)

lemma isDomain_of_isRegularLocalRing (R : Type) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  isDomain_of_isRegularLocalRing_aux (maximalIdeal R).spanFinrank R rfl

lemma prime_of_notMem_maximalIdeal_sq {R : Type} [CommRing R] [IsRegularLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) : Prime x := by
  have : IsDomain R := isDomain_of_isRegularLocalRing R
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx2 (zero_mem _)
  have hne : Ideal.span {x} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal R).ne_top
      (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
  let _ : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_of_ne_top hne
  have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
    isRegularLocalRing_quotient_span_singleton hx hx2
  have : IsDomain (R ⧸ Ideal.span {x}) := isDomain_of_isRegularLocalRing (R ⧸ Ideal.span {x})
  have hpr : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  exact (Ideal.span_singleton_prime hx0).mp hpr

/-! ### Section 2: Finite global dimension of regular local rings -/

lemma hasProjectiveDimensionLE_of_shortExact {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g)
    (n : ℕ)
    [HasProjectiveDimensionLE (ModuleCat.of R A) n]
    [HasProjectiveDimensionLE (ModuleCat.of R B) (n + 1)] :
    HasProjectiveDimensionLE (ModuleCat.of R C) (n + 1) := by
  have hcomp : g.comp f = 0 := by
    ext a
    change g (f a) = 0
    rw [← LinearMap.mem_ker, ← hex]
    exact ⟨a, rfl⟩
  let S : ShortComplex (ModuleCat.{0} R) := ModuleCat.shortComplexOfCompEqZero f g hcomp
  have hS : S.ShortExact := {
    exact := (ShortComplex.moduleCat_exact_iff S).mpr fun b hb => by
      change b ∈ LinearMap.ker g at hb
      rw [← hex] at hb
      exact hb
    mono_f := (ModuleCat.mono_iff_injective _).mpr hf
    epi_g := (ModuleCat.epi_iff_surjective _).mpr hg
  }
  exact hS.hasProjectiveDimensionLT_X₃ (n + 1) inferInstance inferInstance

lemma hasProjectiveDimensionLE_restrictScalars_succ {R : Type} [CommRing R]
    {x : R} (hreg : IsSMulRegular R x) :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module (R ⧸ Ideal.span {x}) M]
      [Module R M] [IsScalarTower R (R ⧸ Ideal.span {x}) M],
      HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span {x}) M) n →
      HasProjectiveDimensionLE (ModuleCat.of R M) (n + 1)
  | 0, M, _, _, _, _, hM => by
    let Rbar := R ⧸ Ideal.span {x}
    have : Projective (ModuleCat.of Rbar M) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr hM
    have : Module.Projective Rbar M := (IsProjective.iff_projective (R := Rbar) M).mpr inferInstance
    obtain ⟨f, hf⟩ := Module.projective_lifting_property
      (Finsupp.linearCombination Rbar (fun m : M => m)) LinearMap.id
      (fun m => ⟨Finsupp.single m 1, by simp⟩)
    let ret : Retract (ModuleCat.of R M) (ModuleCat.of R (M →₀ Rbar)) := {
      i := ModuleCat.ofHom (f.restrictScalars R)
      r := ModuleCat.ofHom ((Finsupp.linearCombination Rbar (fun m : M => m)).restrictScalars R)
      retract := by
        ext m
        exact LinearMap.congr_fun hf m
    }
    let mulX : (M →₀ R) →ₗ[R] (M →₀ R) := x • LinearMap.id
    let proj : (M →₀ R) →ₗ[R] (M →₀ Rbar) :=
      Finsupp.mapRange.linearMap (Ideal.Quotient.mkₐ R (Ideal.span {x})).toLinearMap
    have hmulX_inj : Function.Injective mulX := by
      intro u v huv
      ext m
      have hm : x * u m = x * v m := by
        have := congrArg (fun w => w m) huv
        simpa [mulX, smul_eq_mul] using this
      exact hreg hm
    have hproj_surj : Function.Surjective proj :=
      Finsupp.mapRange_surjective _ rfl Ideal.Quotient.mk_surjective
    have hrange_ker : LinearMap.range mulX = LinearMap.ker proj := by
      ext u
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨v, rfl⟩
        ext m
        change Ideal.Quotient.mk (Ideal.span {x}) (x * v m) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · intro hu
        have hmem : ∀ m, u m ∈ Ideal.span {x} := fun m => by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          exact congrArg (fun w => w m) hu
        choose v hv using fun m => Ideal.mem_span_singleton.mp (hmem m)
        refine ⟨Finsupp.onFinset u.support v (fun m hvm => ?_), ?_⟩
        · rw [Finsupp.mem_support_iff]
          intro hu0
          apply hvm
          apply hreg
          change x * v m = x * 0
          rw [mul_zero, ← hv m, hu0]
        · ext m
          change x * v m = u m
          exact (hv m).symm
    have : Projective (ModuleCat.of R (M →₀ R)) :=
      (IsProjective.iff_projective (R := R) (M →₀ R)).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ R)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ R)) 1 :=
      hasProjectiveDimensionLT_of_ge _ 1 2 (by decide)
    have : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ Rbar)) 1 :=
      hasProjectiveDimensionLE_of_shortExact mulX proj hmulX_inj hproj_surj hrange_ker 0
    exact ret.hasProjectiveDimensionLT 2
  | n + 1, M, _, _, _, _, hM => by
    let Rbar := R ⧸ Ideal.span {x}
    let g : (M →₀ Rbar) →ₗ[Rbar] M := Finsupp.linearCombination Rbar (fun m : M => m)
    have hg : Function.Surjective g := fun m => ⟨Finsupp.single m 1, by simp [g]⟩
    let K := LinearMap.ker g
    let S := g.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hg
    have : Projective (ModuleCat.of Rbar (M →₀ Rbar)) :=
      (IsProjective.iff_projective (R := Rbar) (M →₀ Rbar)).mp inferInstance
    have hK : HasProjectiveDimensionLE (ModuleCat.of Rbar K) n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hM
    have hKR : HasProjectiveDimensionLE (ModuleCat.of R K) (n + 1) :=
      hasProjectiveDimensionLE_restrictScalars_succ hreg n K hK
    have hP0 : HasProjectiveDimensionLE (ModuleCat.of Rbar (M →₀ Rbar)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
    have hPR1 : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ Rbar)) 1 :=
      hasProjectiveDimensionLE_restrictScalars_succ hreg 0 (M →₀ Rbar) hP0
    have hPR : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ Rbar)) (n + 2) :=
      hasProjectiveDimensionLT_of_ge _ 2 (n + 3) (by omega)
    let fR : K →ₗ[R] (M →₀ Rbar) := K.subtype.restrictScalars R
    have hfR : Function.Injective fR := Subtype.val_injective
    have hexR : LinearMap.range fR = LinearMap.ker (g.restrictScalars R) := by
      ext v
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
    exact hasProjectiveDimensionLE_of_shortExact (A := K) (B := M →₀ Rbar)
      fR (g.restrictScalars R) hfR hg hexR (n + 1)

lemma hasProjectiveDimensionLE_of_isRegularLocalRing_aux :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d →
      ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
        HasProjectiveDimensionLE (ModuleCat.of R M) d
  | 0, R, _, _, hd, M, _, _, _ => by
    let : Field R := (isField_of_spanFinrank_maximalIdeal_zero hd).toField
    have : Projective (ModuleCat.of R M) :=
      (IsProjective.iff_projective (R := R) M).mp inferInstance
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  | d + 1, R, _, _, hd, M, _, _, _ => by
    have : IsDomain R := isDomain_of_isRegularLocalRing R
    have hne_bot : maximalIdeal R ≠ ⊥ := by
      intro hbot
      have : (maximalIdeal R).spanFinrank = 0 := by simp [hbot]
      omega
    obtain ⟨x, hx, hx2, _⟩ := exists_notMem_sq_and_notMem_primes hne_bot Set.finite_empty
      (fun _ h => h.elim) (fun _ h => h.elim)
    have hx0 : x ≠ 0 := fun h => hx2 (h ▸ zero_mem _)
    have hregR : IsSMulRegular R x := IsSMulRegular.of_right_eq_zero_of_smul fun {a} h =>
      (mul_eq_zero.mp h).resolve_left hx0
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
    let _ : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_of_ne_top hne
    have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      isRegularLocalRing_quotient_span_singleton hx hx2
    have hsf : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by
      have := spanFinrank_maximalIdeal_quotient_span_singleton hx hx2
      omega
    obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R M
    let N := LinearMap.ker g
    have : Module.Finite R N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
    have hregN : IsSMulRegular N x := by
      intro a b hab
      ext i
      have hi : x * a.1 i = x * b.1 i := congrArg (fun v : N => v.1 i) hab
      exact hregR hi
    have : Module.Finite R (QuotSMulTop x N) :=
      Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    have : Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x N) :=
      Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x}) (QuotSMulTop x N)
    have hQbar : HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x N)) d :=
      hasProjectiveDimensionLE_of_isRegularLocalRing_aux d (R ⧸ Ideal.span {x}) hsf (QuotSMulTop x N)
    have hQR : HasProjectiveDimensionLE (ModuleCat.of R (QuotSMulTop x N)) (d + 1) :=
      hasProjectiveDimensionLE_restrictScalars_succ hregR d (QuotSMulTop x N) hQbar
    have hpdQ : projectiveDimension (ModuleCat.of R (QuotSMulTop x N)) ≤ (d + 1 : ℕ) :=
      (projectiveDimension_le_iff _ _).mpr hQR
    have hpdEq := ModuleCat.projectiveDimension_quotSMulTop_eq_succ_of_isSMulRegular
      (ModuleCat.of R N) x hregN hx
    rw [hpdEq] at hpdQ
    have hpdN : projectiveDimension (ModuleCat.of R N) ≤ d := by
      rw [Nat.cast_add, Nat.cast_one] at hpdQ
      rw [← Nat.cast_one (R := WithBot ℕ∞)] at hpdQ
      exact ENat.WithBot.add_le_add_natCast_right_iff.mp hpdQ
    have hN : HasProjectiveDimensionLE (ModuleCat.of R N) d :=
      (projectiveDimension_le_iff _ _).mp hpdN
    have : Projective (ModuleCat.of R (Fin k → R)) :=
      (IsProjective.iff_projective (R := R) (Fin k → R)).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (Fin k → R)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (Fin k → R)) (d + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (d + 2) (by omega)
    exact hasProjectiveDimensionLE_of_shortExact N.subtype g Subtype.val_injective hg
      (by ext v; simp [N]) d

lemma hasProjectiveDimensionLE_of_isRegularLocalRing {R : Type} [CommRing R] [IsRegularLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    HasProjectiveDimensionLE (ModuleCat.of R M) (maximalIdeal R).spanFinrank :=
  hasProjectiveDimensionLE_of_isRegularLocalRing_aux (maximalIdeal R).spanFinrank R rfl M

/-! ### Section 3: Finite free resolutions -/


lemma resolutionRules : ∃ Res : ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M], ℕ → Prop,
    (∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V],
      Res A V 0 ↔ ∃ k : ℕ, Nonempty (V ≃ₗ[A] (Fin k → A))) ∧
    (∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V] {d : ℕ},
      Res A V (d+1) ↔ ∃ (W : Type) (_addW : AddCommGroup W) (_modW : Module A W) (k : ℕ)
        (f : W →ₗ[A] (Fin k → A)) (g : (Fin k → A) →ₗ[A] V),
        Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧ Res A W d) := by
  let res (A : Type) [CommRing A] := Nat.rec
    (motive := fun _ => ∀ V : Type, [AddCommGroup V] → [Module A V] → Prop)
    (fun V _ _ => ∃ k : ℕ, Nonempty (V ≃ₗ[A] (Fin k → A)))
    (fun _ prev V _ _ => ∃ (W : Type) (_addW : AddCommGroup W) (_modW : Module A W) (k : ℕ)
      (f : W →ₗ[A] (Fin k → A)) (g : (Fin k → A) →ₗ[A] V),
      Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧ prev W)
  exact ⟨fun A _ V _ _ n => res A n V, by intros; rfl, by intros; rfl⟩

section Resolutions

variable {Res : ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M], ℕ → Prop}
lemma resEquiv
    (base : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V],
      Res A V 0 ↔ ∃ k : ℕ, Nonempty (V ≃ₗ[A] (Fin k → A)))
    (step : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V] {d : ℕ},
      Res A V (d+1) ↔ ∃ (W : Type) (_addW : AddCommGroup W) (_modW : Module A W) (k : ℕ)
        (f : W →ₗ[A] (Fin k → A)) (g : (Fin k → A) →ₗ[A] V),
        Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧ Res A W d) {R : Type} [CommRing R]
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {n : ℕ} (e : M ≃ₗ[R] N) (h : Res R M n) :
    Res R N n := by
  cases n with
  | zero =>
    obtain ⟨k,⟨e0⟩⟩ := base.mp h
    exact base.mpr ⟨k,⟨e.symm.trans e0⟩⟩
  | succ n =>
    obtain ⟨K, _, _, k, f, g, hf, hg, hex, hK⟩ := step.mp h
    refine step.mpr ⟨K, _, _, k, f, e.toLinearMap.comp g, hf, e.surjective.comp hg, ?_, hK⟩
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, hex]

lemma resOfPD
    (base : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V],
      Res A V 0 ↔ ∃ k : ℕ, Nonempty (V ≃ₗ[A] (Fin k → A)))
    (step : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V] {d : ℕ},
      Res A V (d+1) ↔ ∃ (W : Type) (_addW : AddCommGroup W) (_modW : Module A W) (k : ℕ)
        (f : W →ₗ[A] (Fin k → A)) (g : (Fin k → A) →ₗ[A] V),
        Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧ Res A W d) {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLE (ModuleCat.of R M) n → Res R M n
  | 0, M, _, _, _, hM => by
    have : Projective (ModuleCat.of R M) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr hM
    have : Module.Projective R M := (IsProjective.iff_projective (R := R) M).mpr inferInstance
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    let b := Module.Free.chooseBasis R M
    have : Finite (Module.Free.ChooseBasisIndex R M) := Module.Finite.finite_basis b
    let : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
    let eqv := Fintype.equivFin (Module.Free.ChooseBasisIndex R M)
    let e : M ≃ₗ[R] (Fin (Fintype.card (Module.Free.ChooseBasisIndex R M)) → R) :=
      (b.equivFun).trans (LinearEquiv.funCongrLeft R R eqv.symm)
    exact base.mpr ⟨_,⟨e⟩⟩
  | n + 1, M, _, _, _, hM => by
    obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R M
    let K := LinearMap.ker g
    have : Module.Finite R K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    let S := g.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hg
    have : Projective (ModuleCat.of R (Fin k → R)) :=
      (IsProjective.iff_projective (R := R) (Fin k → R)).mp inferInstance
    have hK : HasProjectiveDimensionLE (ModuleCat.of R K) n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hM
    refine step.mpr ⟨K, _, _, k, K.subtype, g, Subtype.val_injective, hg, by ext v; simp [K], ?_⟩
    exact resOfPD base step n K hK

lemma resPD
    (base : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V],
      Res A V 0 ↔ ∃ k : ℕ, Nonempty (V ≃ₗ[A] (Fin k → A)))
    (step : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V] {d : ℕ},
      Res A V (d+1) ↔ ∃ (W : Type) (_addW : AddCommGroup W) (_modW : Module A W) (k : ℕ)
        (f : W →ₗ[A] (Fin k → A)) (g : (Fin k → A) →ₗ[A] V),
        Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧ Res A W d) {R : Type} [CommRing R]
    {M : Type} [AddCommGroup M] [Module R M] {n : ℕ}
    (h : Res R M n) : HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  induction n generalizing M with
  | zero =>
    obtain ⟨k, ⟨e⟩⟩ := base.mp h
    have : Module.Free R M := Module.Free.of_equiv e.symm
    have : Projective (ModuleCat.of R M) :=
      (IsProjective.iff_projective (R := R) M).mp inferInstance
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  | succ n ih =>
    obtain ⟨K, _, _, k, f, g, hf, hg, hex, hK⟩ := step.mp h
    specialize ih hK
    have := ih
    have : Projective (ModuleCat.of R (Fin k → R)) :=
      (IsProjective.iff_projective (R := R) (Fin k → R)).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (Fin k → R)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (Fin k → R)) (n + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (n + 2) (by omega)
    exact hasProjectiveDimensionLE_of_shortExact f g hf hg hex n

lemma quotSMulTop_fin_equiv {R : Type} [CommRing R] (x : R) (k : ℕ) :
    Nonempty (QuotSMulTop x (Fin k → R) ≃ₗ[R ⧸ Ideal.span {x}] (Fin k → (R ⧸ Ideal.span {x}))) := by
  constructor
  let Rbar := R ⧸ Ideal.span {x}
  let φ : (Fin k → R) →ₗ[R] (Fin k → Rbar) :=
    LinearMap.compLeft (Ideal.Quotient.mkₐ R (Ideal.span {x})).toLinearMap (Fin k)
  have hker : LinearMap.ker φ = x • (⊤ : Submodule R (Fin k → R)) := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    constructor
    · intro hv
      have hmem : ∀ i, v i ∈ Ideal.span {x} := fun i => by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact congrFun hv i
      choose w hw using fun i => Ideal.mem_span_singleton.mp (hmem i)
      refine ⟨w, ?_⟩
      ext i
      exact (hw i).symm
    · rintro ⟨w, rfl⟩
      ext i
      change Ideal.Quotient.mk (Ideal.span {x}) (x * w i) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hsurj : Function.Surjective φ := fun w => by
    choose v hv using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {x}) (w i)
    exact ⟨v, funext hv⟩
  let eR : QuotSMulTop x (Fin k → R) ≃ₗ[R] (Fin k → Rbar) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)
  exact eR.extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))

lemma resQuot
    (base : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V],
      Res A V 0 ↔ ∃ k : ℕ, Nonempty (V ≃ₗ[A] (Fin k → A)))
    (step : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V] {d : ℕ},
      Res A V (d+1) ↔ ∃ (W : Type) (_addW : AddCommGroup W) (_modW : Module A W) (k : ℕ)
        (f : W →ₗ[A] (Fin k → A)) (g : (Fin k → A) →ₗ[A] V),
        Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧ Res A W d) {R : Type} [CommRing R] {x : R} (hregR : IsSMulRegular R x)
    {M : Type} [AddCommGroup M] [Module R M] {n : ℕ}
    (h : Res R M n) (hregM : IsSMulRegular M x) :
    Res (R ⧸ Ideal.span {x}) (QuotSMulTop x M) n := by
  let Rbar := R ⧸ Ideal.span {x}
  induction n generalizing M with
  | zero =>
    obtain ⟨k, ⟨e⟩⟩ := base.mp h
    let eQ : QuotSMulTop x M ≃ₗ[Rbar] QuotSMulTop x (Fin k → R) :=
      (QuotSMulTop.congr x e).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    exact base.mpr ⟨_,⟨(eQ.trans (quotSMulTop_fin_equiv x k).some)⟩⟩
  | succ n ih =>
    obtain ⟨K, _, _, k, f, g, hf, hg, hex, hK⟩ := step.mp h
    specialize ih hK
    have hregK : IsSMulRegular K x := by
      intro a b hab
      apply hf
      ext i
      have hi : x * (f a i) = x * (f b i) := by
        have := congrArg (fun v => v i) (congrArg f hab)
        simpa [map_smul, smul_eq_mul] using this
      exact hregR hi
    have hfmap : (x • (⊤ : Submodule R K)) ≤ (x • (⊤ : Submodule R (Fin k → R))).comap f := by
      rintro _ ⟨u, _, rfl⟩
      change f (x • u) ∈ x • (⊤ : Submodule R (Fin k → R))
      rw [map_smul]
      exact Submodule.smul_mem_pointwise_smul (f u) x ⊤ trivial
    have hgmap : (x • (⊤ : Submodule R (Fin k → R))) ≤ (x • (⊤ : Submodule R M)).comap g := by
      rintro _ ⟨w, _, rfl⟩
      change g (x • w) ∈ x • (⊤ : Submodule R M)
      rw [map_smul]
      exact Submodule.smul_mem_pointwise_smul (g w) x ⊤ trivial
    let fQ : QuotSMulTop x K →ₗ[Rbar] QuotSMulTop x (Fin k → R) :=
      (Submodule.mapQ (x • ⊤) (x • ⊤) f hfmap).extendScalarsOfSurjective
        Ideal.Quotient.mk_surjective
    let gQ : QuotSMulTop x (Fin k → R) →ₗ[Rbar] QuotSMulTop x M :=
      (Submodule.mapQ (x • ⊤) (x • ⊤) g hgmap).extendScalarsOfSurjective
        Ideal.Quotient.mk_surjective
    let eF := (quotSMulTop_fin_equiv x k).some
    let f' : QuotSMulTop x K →ₗ[Rbar] (Fin k → Rbar) := eF.toLinearMap.comp fQ
    let g' : (Fin k → Rbar) →ₗ[Rbar] QuotSMulTop x M := gQ.comp eF.symm.toLinearMap
    have hfQ_inj : Function.Injective fQ := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (x • (⊤ : Submodule R K)) q
      have hfu : f u ∈ x • (⊤ : Submodule R (Fin k → R)) :=
        (Submodule.Quotient.mk_eq_zero (x • (⊤ : Submodule R (Fin k → R)))).mp hq
      rw [Submodule.mem_smul_pointwise_iff_exists] at hfu
      obtain ⟨w, _, hw⟩ := hfu
      have hgw0 : g w = 0 := by
        apply hregM
        change x • g w = x • (0 : M)
        rw [smul_zero, ← map_smul, hw]
        have : f u ∈ LinearMap.ker g := hex ▸ ⟨u, rfl⟩
        exact this
      have hw_range : w ∈ LinearMap.range f := hex.symm ▸ hgw0
      obtain ⟨v, rfl⟩ := hw_range
      have huv : u = x • v := hf (by rw [← hw, map_smul])
      rw [huv]
      exact (Submodule.Quotient.mk_eq_zero (x • (⊤ : Submodule R K))).mpr
        (Submodule.smul_mem_pointwise_smul v x ⊤ trivial)
    have hgQ_surj : Function.Surjective gQ := fun q => by
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (x • (⊤ : Submodule R M)) q
      obtain ⟨w, rfl⟩ := hg m
      exact ⟨Submodule.mkQ (x • (⊤ : Submodule R (Fin k → R))) w, rfl⟩
    have hrangeQ : LinearMap.range fQ = LinearMap.ker gQ := by
      ext q
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (x • (⊤ : Submodule R (Fin k → R))) q
      constructor
      · rintro ⟨q', hq'⟩
        obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (x • (⊤ : Submodule R K)) q'
        have hdiff : f u - w ∈ x • (⊤ : Submodule R (Fin k → R)) :=
          (Submodule.Quotient.eq (x • (⊤ : Submodule R (Fin k → R)))).mp hq'
        rw [Submodule.mem_smul_pointwise_iff_exists] at hdiff
        obtain ⟨z, _, hz⟩ := hdiff
        have hgw : g w = x • (-g z) := by
          have h0 : g (f u) = 0 := by
            have : f u ∈ LinearMap.ker g := hex ▸ ⟨u, rfl⟩
            exact this
          have h1 : g (f u - w) = x • g z := by rw [← hz, map_smul]
          rw [map_sub, h0, zero_sub] at h1
          rw [smul_neg, ← h1, neg_neg]
        change Submodule.mkQ (x • (⊤ : Submodule R M)) (g w) = 0
        rw [hgw]
        exact (Submodule.Quotient.mk_eq_zero (x • (⊤ : Submodule R M))).mpr
          (Submodule.smul_mem_pointwise_smul (-g z) x ⊤ trivial)
      · intro hw
        have hgw : g w ∈ x • (⊤ : Submodule R M) :=
          (Submodule.Quotient.mk_eq_zero (x • (⊤ : Submodule R M))).mp hw
        rw [Submodule.mem_smul_pointwise_iff_exists] at hgw
        obtain ⟨m, _, hm⟩ := hgw
        obtain ⟨z, rfl⟩ := hg m
        have hker : w - x • z ∈ LinearMap.ker g := by
          change g (w - x • z) = 0
          rw [map_sub, map_smul, hm, sub_self]
        rw [← hex] at hker
        obtain ⟨u, hu⟩ := hker
        refine ⟨Submodule.mkQ (x • (⊤ : Submodule R K)) u, ?_⟩
        change Submodule.Quotient.mk (f u) = Submodule.Quotient.mk w
        rw [Submodule.Quotient.eq]
        have : f u - w = x • (-z) := by rw [hu]; module
        rw [this]
        exact Submodule.smul_mem_pointwise_smul (-z) x ⊤ trivial
    refine step.mpr ⟨_, _, _, k, f', g', (eF.injective.comp hfQ_inj), (hgQ_surj.comp eF.symm.surjective), ?_, (ih hregK)⟩
    ext v
    simp only [f', g', LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨q, rfl⟩
      rw [eF.symm_apply_apply]
      have : fQ q ∈ LinearMap.ker gQ := hrangeQ ▸ ⟨q, rfl⟩
      exact this
    · intro hv
      have : eF.symm v ∈ LinearMap.range fQ := hrangeQ.symm ▸ hv
      obtain ⟨q, hq⟩ := this
      exact ⟨q, by rw [hq, eF.apply_symm_apply]⟩

lemma localizedModule_fin_equiv {R : Type} [CommRing R] (T : Submonoid R) (k : ℕ) :
    Nonempty (LocalizedModule T (Fin k → R) ≃ₗ[Localization T] (Fin k → Localization T)) := by
  constructor
  let S := Localization T
  let f : (Fin k → R) →ₗ[R] (Fin k → S) := LinearMap.compLeft (Algebra.linearMap R S) (Fin k)
  have : IsLocalizedModule T f := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [Module.End.isUnit_iff]
      obtain ⟨u, hu'⟩ := IsLocalization.map_units S s
      refine ⟨fun v w h => funext fun i => ?_, fun w => ⟨fun i => (↑u⁻¹ : S) * w i, funext fun i => ?_⟩⟩
      · have hi : (algebraMap R S s) * v i = (algebraMap R S s) * w i := by
          simpa [Algebra.smul_def] using congrFun h i
        rw [← hu'] at hi
        exact u.isUnit.mul_left_cancel hi
      · simp only [Module.algebraMap_end_apply, Pi.smul_apply, Algebra.smul_def, ← hu',
          ← mul_assoc, Units.mul_inv, one_mul]
    · intro w
      have hex : ∀ i : Fin k, ∃ p : R × T, w i * algebraMap R S p.2 = algebraMap R S p.1 :=
        fun i => IsLocalization.surj T (w i)
      choose p hp using hex
      let prodS : T := ∏ i : Fin k, (p i).2
      let b : Fin k → R := fun i => (p i).1 * ∏ j ∈ Finset.univ.erase i, ((p j).2 : R)
      refine ⟨⟨b, prodS⟩, ?_⟩
      ext i
      simp only [Submonoid.smul_def, Pi.smul_apply, Algebra.smul_def, f, LinearMap.compLeft_apply]
      have hprod : (prodS : R) = ((p i).2 : R) * ∏ j ∈ Finset.univ.erase i, ((p j).2 : R) := by
        simpa [prodS] using
          (Finset.mul_prod_erase Finset.univ (fun j : Fin k => ((p j).2 : R)) (Finset.mem_univ i)).symm
      rw [hprod, map_mul, mul_assoc, mul_comm (algebraMap R S (∏ j ∈ Finset.univ.erase i, ((p j).2 : R))),
        ← mul_assoc, mul_comm (algebraMap R S ((p i).2 : R)), hp i]
      simp [b, map_mul]
    · intro v w hvw
      have h1 : ∀ i, ∃ c : T, (c : R) * v i = (c : R) * w i := fun i => by
        have hi : algebraMap R S (v i) = algebraMap R S (w i) := congrFun hvw i
        exact (IsLocalization.eq_iff_exists T S).mp hi
      choose c hc using h1
      refine ⟨∏ i : Fin k, c i, funext fun i => ?_⟩
      simp only [Submonoid.smul_def, Pi.smul_apply, smul_eq_mul]
      have hprod : ((∏ j : Fin k, c j : T) : R) =
          (c i : R) * ∏ j ∈ Finset.univ.erase i, (c j : R) := by
        simpa using
          (Finset.mul_prod_erase Finset.univ (fun j : Fin k => (c j : R)) (Finset.mem_univ i)).symm
      rw [hprod, mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, (c j : R)), ← mul_assoc, hc i,
        mul_assoc, mul_comm (w i), ← mul_assoc]
  exact (IsLocalizedModule.iso T f).extendScalarsOfIsLocalization T S

lemma resLoc
    (base : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V],
      Res A V 0 ↔ ∃ k : ℕ, Nonempty (V ≃ₗ[A] (Fin k → A)))
    (step : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V] {d : ℕ},
      Res A V (d+1) ↔ ∃ (W : Type) (_addW : AddCommGroup W) (_modW : Module A W) (k : ℕ)
        (f : W →ₗ[A] (Fin k → A)) (g : (Fin k → A) →ₗ[A] V),
        Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧ Res A W d) {R : Type} [CommRing R] (T : Submonoid R)
    {M : Type} [AddCommGroup M] [Module R M] {n : ℕ}
    (h : Res R M n) :
    Res (Localization T) (LocalizedModule T M) n := by
  let S := Localization T
  induction n generalizing M with
  | zero =>
    obtain ⟨k, ⟨e⟩⟩ := base.mp h
    let eL : LocalizedModule T M ≃ₗ[S] LocalizedModule T (Fin k → R) :=
      LinearEquiv.ofLinearMap (LocalizedModule.map T e.toLinearMap)
        (LocalizedModule.map T e.symm.toLinearMap)
        (by ext x; induction x using LocalizedModule.induction_on with
            | h v s =>
              change LocalizedModule.map T e.toLinearMap
                (LocalizedModule.map T e.symm.toLinearMap (LocalizedModule.mk v s)) = _
              rw [LocalizedModule.map_mk, LocalizedModule.map_mk]
              exact congrArg (fun z => LocalizedModule.mk z s) (e.apply_symm_apply v))
        (by ext x; induction x using LocalizedModule.induction_on with
            | h m s =>
              change LocalizedModule.map T e.symm.toLinearMap
                (LocalizedModule.map T e.toLinearMap (LocalizedModule.mk m s)) = _
              rw [LocalizedModule.map_mk, LocalizedModule.map_mk]
              exact congrArg (fun z => LocalizedModule.mk z s) (e.symm_apply_apply m))
    exact base.mpr ⟨_,⟨(eL.trans (localizedModule_fin_equiv T k).some)⟩⟩
  | succ n ih =>
    obtain ⟨K, _, _, k, f, g, hf, hg, hex, hK⟩ := step.mp h
    specialize ih hK
    let fS : LocalizedModule T K →ₗ[S] LocalizedModule T (Fin k → R) := LocalizedModule.map T f
    let gS : LocalizedModule T (Fin k → R) →ₗ[S] LocalizedModule T M := LocalizedModule.map T g
    let eF := (localizedModule_fin_equiv T k).some
    let f' : LocalizedModule T K →ₗ[S] (Fin k → S) := eF.toLinearMap.comp fS
    let g' : (Fin k → S) →ₗ[S] LocalizedModule T M := gS.comp eF.symm.toLinearMap
    have hfS_inj : Function.Injective fS := LocalizedModule.map_injective T f hf
    have hgS_surj : Function.Surjective gS := LocalizedModule.map_surjective T g hg
    have hrangeS : LinearMap.range fS = LinearMap.ker gS := by
      ext x
      induction x using LocalizedModule.induction_on with
      | h w s =>
        constructor
        · rintro ⟨y, hy⟩
          induction y using LocalizedModule.induction_on with
          | h u t =>
            rw [LinearMap.mem_ker, ← hy]
            dsimp only [fS, gS]
            rw [LocalizedModule.map_mk, LocalizedModule.map_mk]
            have h0 : g (f u) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f u)
            rw [h0]
            exact LocalizedModule.zero_mk t
        · intro hx
          rw [LinearMap.mem_ker] at hx
          dsimp only [gS] at hx
          rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (1 : T), LocalizedModule.mk_eq] at hx
          obtain ⟨c, hc⟩ := hx
          simp only [one_smul, smul_zero, Submonoid.smul_def] at hc
          have hker : (c : R) • w ∈ LinearMap.ker g := by
            change g ((c : R) • w) = 0
            rw [map_smul, hc]
          rw [← hex] at hker
          obtain ⟨u, hu⟩ := hker
          refine ⟨LocalizedModule.mk u (c * s), ?_⟩
          dsimp only [fS]
          rw [LocalizedModule.map_mk, hu, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [Submonoid.smul_def, Submonoid.coe_mul, one_smul]
          rw [← mul_smul, mul_comm]
    refine step.mpr ⟨_, _, _, k, f', g', (eF.injective.comp hfS_inj), (hgS_surj.comp eF.symm.surjective), ?_, ih⟩
    ext v
    simp only [f', g', LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, rfl⟩
      rw [eF.symm_apply_apply]
      have : fS y ∈ LinearMap.ker gS := hrangeS ▸ ⟨y, rfl⟩
      exact this
    · intro hv
      have : eF.symm v ∈ LinearMap.range fS := hrangeS.symm ▸ hv
      obtain ⟨y, hy⟩ := this
      exact ⟨y, by rw [hy, eF.apply_symm_apply]⟩

/-! ### Section 4: Serre's theorem and localization of regular local rings -/

lemma exists_minimal_surjection {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ (k : ℕ) (g : (Fin k → A) →ₗ[A] M), Function.Surjective g ∧
      ∀ v ∈ LinearMap.ker g, ∀ i : Fin k, v i ∈ maximalIdeal A := by
  classical
  let kF := A ⧸ maximalIdeal A
  let : Field kF := Ideal.Quotient.field (maximalIdeal A)
  let V := M ⧸ (maximalIdeal A • (⊤ : Submodule A M))
  have : Module.Finite A V :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have : Module.Finite kF V := Module.Finite.of_restrictScalars_finite A kF V
  let k := Module.finrank kF V
  let b : Basis (Fin k) kF V := Module.finBasis kF V
  choose m hm using fun i : Fin k => Submodule.mkQ_surjective (maximalIdeal A • (⊤ : Submodule A M)) (b i)
  let g : (Fin k → A) →ₗ[A] M := Fintype.linearCombination A m
  have hg_surj : Function.Surjective g := by
    apply g.surjective_of_surjective_comp_mkQ (maximalIdeal A)
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    intro v
    have hv := b.sum_repr v
    choose c hc using fun i : Fin k => Ideal.Quotient.mk_surjective (I := maximalIdeal A) (b.repr v i)
    refine ⟨c, ?_⟩
    change Submodule.mkQ (maximalIdeal A • (⊤ : Submodule A M)) (∑ i : Fin k, c i • m i) = v
    rw [map_sum, ← hv]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hm i, ← hc i]
    rfl
  refine ⟨k, g, hg_surj, ?_⟩
  intro v hv i
  have hsum : ∑ j : Fin k, (Ideal.Quotient.mk (maximalIdeal A) (v j)) • b j = 0 := by
    have h0 : Submodule.mkQ (maximalIdeal A • (⊤ : Submodule A M)) (g v) = 0 := by
      rw [LinearMap.mem_ker.mp hv, map_zero]
    change Submodule.mkQ (maximalIdeal A • (⊤ : Submodule A M)) (∑ j : Fin k, v j • m j) = 0 at h0
    rw [map_sum] at h0
    convert h0 using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, hm j]
    rfl
  have hcoeff := (Fintype.linearIndependent_iff.mp b.linearIndependent)
    (fun j => Ideal.Quotient.mk (maximalIdeal A) (v j)) hsum i
  exact Ideal.Quotient.eq_zero_iff_mem.mp hcoeff

lemma pdZero
    (base : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V],
      Res A V 0 ↔ ∃ k : ℕ, Nonempty (V ≃ₗ[A] (Fin k → A)))
    (step : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V] {d : ℕ},
      Res A V (d+1) ↔ ∃ (W : Type) (_addW : AddCommGroup W) (_modW : Module A W) (k : ℕ)
        (f : W →ₗ[A] (Fin k → A)) (g : (Fin k → A) →ₗ[A] V),
        Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧ Res A W d)
    {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {a : A} (ha0 : a ≠ 0) (ha : ∀ y ∈ maximalIdeal A, y * a = 0) :
    ∀ (r : ℕ) (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      HasProjectiveDimensionLE (ModuleCat.of A M) r →
      HasProjectiveDimensionLE (ModuleCat.of A M) 0
  | 0, _, _, _, _, hM => hM
  | r + 1, M, _, _, _, hM => by
    obtain ⟨k, g, hg_surj, hg_min⟩ := exists_minimal_surjection (A := A) M
    let K := LinearMap.ker g
    have : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    let S := g.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hg_surj
    have : Projective (ModuleCat.of A (Fin k → A)) :=
      (IsProjective.iff_projective (R := A) (Fin k → A)).mp inferInstance
    have hKr : HasProjectiveDimensionLE (ModuleCat.of A K) r :=
      (hS.hasProjectiveDimensionLT_X₃_iff r inferInstance).mp hM
    have hK0 : HasProjectiveDimensionLE (ModuleCat.of A K) 0 :=
      pdZero base step ha0 ha r K hKr
    have hKres : Res A K 0 := resOfPD base step 0 K hK0
    obtain ⟨d, ⟨e⟩⟩ := base.mp hKres
    have hd0 : d = 0 := by
      by_contra hd
      have hdpos : 0 < d := Nat.pos_of_ne_zero hd
      let idx : Fin d := ⟨0, hdpos⟩
      let u : K := e.symm (Pi.single idx 1)
      have hau : a • u = 0 := by
        apply Subtype.ext
        ext i
        change a * u.1 i = 0
        rw [mul_comm]
        exact ha (u.1 i) (hg_min u.1 u.2 i)
      have h1 : e (a • u) = 0 := by rw [hau, map_zero]
      rw [map_smul, LinearEquiv.apply_symm_apply] at h1
      have h0 := congrFun h1 idx
      simp [idx] at h0
      exact ha0 h0
    have hg_inj : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv0 : (⟨v, hv⟩ : K) = 0 := by
        apply e.injective
        ext j
        exact (hd0 ▸ j).elim0
      exact congrArg Subtype.val hv0
    have : Module.Free A M := Module.Free.of_equiv (LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩)
    have : Projective (ModuleCat.of A M) :=
      (IsProjective.iff_projective (R := A) M).mp inferInstance
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance

lemma avoidMax
    (base : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V],
      Res A V 0 ↔ ∃ k : ℕ, Nonempty (V ≃ₗ[A] (Fin k → A)))
    (step : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V] {d : ℕ},
      Res A V (d+1) ↔ ∃ (W : Type) (_addW : AddCommGroup W) (_modW : Module A W) (k : ℕ)
        (f : W →ₗ[A] (Fin k → A)) (g : (Fin k → A) →ₗ[A] V),
        Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧ Res A W d)
    {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (hm : maximalIdeal A ≠ ⊥) {r : ℕ}
    (hpd : HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ maximalIdeal A)) r) :
    maximalIdeal A ∉ associatedPrimes A A := by
  intro hass
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hass
  obtain ⟨_, a, haeq⟩ := hass
  have ha0 : a ≠ 0 := by
    rintro rfl
    have htop : maximalIdeal A = ⊤ := by
      rw [haeq]
      ext x
      simp [Submodule.mem_colon_singleton]
    exact (maximalIdeal.isMaximal A).ne_top htop
  have ha : ∀ y ∈ maximalIdeal A, y * a = 0 := fun y hy => by
    rw [haeq, Submodule.mem_colon_singleton] at hy
    simpa [smul_eq_mul] using hy
  have : Module.Finite A (A ⧸ maximalIdeal A) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A (maximalIdeal A)).toLinearMap
      Ideal.Quotient.mk_surjective
  have hpd0 : HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ maximalIdeal A)) 0 :=
    pdZero base step ha0 ha r (A ⧸ maximalIdeal A) hpd
  have : Projective (ModuleCat.of A (A ⧸ maximalIdeal A)) :=
    (projective_iff_hasProjectiveDimensionLE_zero _).mpr hpd0
  have : Module.Projective A (A ⧸ maximalIdeal A) :=
    (IsProjective.iff_projective (R := A) (A ⧸ maximalIdeal A)).mpr inferInstance
  have : Module.Free A (A ⧸ maximalIdeal A) := Module.free_of_flat_of_isLocalRing
  have : Nontrivial (A ⧸ maximalIdeal A) :=
    Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal A).ne_top
  have hann : Module.annihilator A (A ⧸ maximalIdeal A) = ⊥ :=
    Module.annihilator_eq_bot.mpr inferInstance
  apply hm
  rw [← le_bot_iff, ← hann]
  intro y hy
  rw [Module.mem_annihilator]
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk (maximalIdeal A) (y * r) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r _ hy)

lemma retract_residueField_of_notMem_sq
    {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {y : A} (hy : y ∈ maximalIdeal A) (hy2 : y ∉ maximalIdeal A ^ 2)
    [Module (A ⧸ Ideal.span {y}) (A ⧸ maximalIdeal A)]
    [IsScalarTower A (A ⧸ Ideal.span {y}) (A ⧸ maximalIdeal A)] :
    Nonempty (Retract
      (ModuleCat.of (A ⧸ Ideal.span {y}) (A ⧸ maximalIdeal A))
      (ModuleCat.of (A ⧸ Ideal.span {y}) (QuotSMulTop y (maximalIdeal A)))) := by
  let Abar := A ⧸ Ideal.span {y}
  obtain ⟨n, z, _, _, hspan, hynot⟩ := exists_ideal_compl_of_notMem_sq hy hy2
  let J : Ideal A := Ideal.span (Set.range z)
  have hsup : Ideal.span {y} ⊔ J = maximalIdeal A := hspan
  have hynotJ : y ∉ J := fun hyJ => hynot (Ideal.mem_sup_left hyJ)
  -- Inclusion i : A / m → QuotSMulTop y m, [r] ↦ [r * y]
  let mulY : A →ₗ[A] maximalIdeal A := {
    toFun := fun r => ⟨r * y, Ideal.mul_mem_left _ r hy⟩
    map_add' := fun a b => Subtype.ext (add_mul a b y)
    map_smul' := fun a b => Subtype.ext (by simp [smul_eq_mul, mul_assoc])
  }
  let iA : A →ₗ[A] QuotSMulTop y (maximalIdeal A) :=
    (Submodule.mkQ (y • (⊤ : Submodule A (maximalIdeal A)))).comp mulY
  have hi_ker : maximalIdeal A ≤ LinearMap.ker iA := by
    intro r hr
    change Submodule.mkQ (y • (⊤ : Submodule A (maximalIdeal A))) ⟨r * y, _⟩ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have : (⟨r * y, Ideal.mul_mem_left _ r hy⟩ : maximalIdeal A) = y • ⟨r, hr⟩ := by
      ext; simp [smul_eq_mul, mul_comm]
    rw [this]
    exact Submodule.smul_mem_pointwise_smul (⟨r, hr⟩ : maximalIdeal A) y ⊤ trivial
  let iR : (A ⧸ maximalIdeal A) →ₗ[A] QuotSMulTop y (maximalIdeal A) :=
    Submodule.liftQ (maximalIdeal A) iA hi_ker
  -- Projection p : QuotSMulTop y m → A / m
  have hex_rep : ∀ w : maximalIdeal A, ∃ r : A, w.1 - r * y ∈ J := by
    intro w
    have hw : w.1 ∈ Ideal.span {y} ⊔ J := hsup.symm ▸ w.2
    rw [Submodule.mem_sup] at hw
    obtain ⟨u, hu, v, hv, huv⟩ := hw
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨r, rfl⟩ := hu
    have hsub : w.1 - r * y = v := by rw [← huv]; ring
    exact ⟨r, hsub.symm ▸ hv⟩
  have huniq : ∀ w : maximalIdeal A, ∀ r₁ r₂ : A,
      w.1 - r₁ * y ∈ J → w.1 - r₂ * y ∈ J → r₁ - r₂ ∈ maximalIdeal A := by
    intro w r₁ r₂ h1 h2
    have hdiff : (r₂ - r₁) * y ∈ J := by
      have : (r₂ - r₁) * y = (w.1 - r₁ * y) - (w.1 - r₂ * y) := by ring
      rw [this]
      exact Ideal.sub_mem _ h1 h2
    by_contra hnot
    have hnot' : r₂ - r₁ ∉ maximalIdeal A := by
      intro h
      apply hnot
      have : r₁ - r₂ = -(r₂ - r₁) := by ring
      rw [this]
      exact neg_mem h
    have hu : IsUnit (r₂ - r₁) := (IsLocalRing.notMem_maximalIdeal).mp hnot'
    obtain ⟨u, hu'⟩ := hu
    have : y ∈ J := by
      have hy_eq : y = (↑u⁻¹ : A) * ((r₂ - r₁) * y) := by
        rw [← mul_assoc, ← hu', Units.inv_mul, one_mul]
      rw [hy_eq]
      exact Ideal.mul_mem_left _ _ hdiff
    exact hynotJ this
  choose rep hrep using hex_rep
  let pA : maximalIdeal A →ₗ[A] (A ⧸ maximalIdeal A) := {
    toFun := fun w => Ideal.Quotient.mk (maximalIdeal A) (rep w)
    map_add' := fun w₁ w₂ => by
      rw [← map_add, Ideal.Quotient.eq]
      have h12 : (w₁ + w₂).1 - (rep w₁ + rep w₂) * y ∈ J := by
        have : (w₁ + w₂).1 - (rep w₁ + rep w₂) * y = (w₁.1 - rep w₁ * y) + (w₂.1 - rep w₂ * y) := by
          change (w₁.1 + w₂.1) - _ = _; ring
        rw [this]
        exact Ideal.add_mem _ (hrep w₁) (hrep w₂)
      exact huniq (w₁ + w₂) (rep (w₁ + w₂)) (rep w₁ + rep w₂) (hrep (w₁ + w₂)) h12
    map_smul' := fun c w => by
      change Ideal.Quotient.mk (maximalIdeal A) (rep (c • w)) =
        Ideal.Quotient.mk (maximalIdeal A) c * Ideal.Quotient.mk (maximalIdeal A) (rep w)
      rw [← map_mul, Ideal.Quotient.eq]
      have hcw : (c • w).1 - (c * rep w) * y ∈ J := by
        have : (c • w).1 - (c * rep w) * y = c * (w.1 - rep w * y) := by
          change c * w.1 - _ = _; ring
        rw [this]
        exact Ideal.mul_mem_left _ c (hrep w)
      exact huniq (c • w) (rep (c • w)) (c * rep w) (hrep (c • w)) hcw
  }
  have hp_ker : y • (⊤ : Submodule A (maximalIdeal A)) ≤ LinearMap.ker pA := by
    rintro _ ⟨w, _, rfl⟩
    change Ideal.Quotient.mk (maximalIdeal A) (rep (y • w)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have h0 : (y • w).1 - w.1 * y ∈ J := by
      change y * w.1 - w.1 * y ∈ J
      rw [mul_comm, sub_self]
      exact zero_mem _
    have hdiff := huniq (y • w) (rep (y • w)) w.1 (hrep (y • w)) h0
    have : rep (y • w) = (rep (y • w) - w.1) + w.1 := by ring
    rw [this]
    exact Ideal.add_mem _ hdiff w.2
  let pR : QuotSMulTop y (maximalIdeal A) →ₗ[A] (A ⧸ maximalIdeal A) :=
    Submodule.liftQ (y • (⊤ : Submodule A (maximalIdeal A))) pA hp_ker
  let iBar : (A ⧸ maximalIdeal A) →ₗ[Abar] QuotSMulTop y (maximalIdeal A) := {
    toFun := iR
    map_add' := iR.map_add
    map_smul' := fun c x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      change iR ((algebraMap A Abar a) • x) = (algebraMap A Abar a) • iR x
      rw [algebraMap_smul, algebraMap_smul, iR.map_smul]
  }
  let pBar : QuotSMulTop y (maximalIdeal A) →ₗ[Abar] (A ⧸ maximalIdeal A) := {
    toFun := pR
    map_add' := pR.map_add
    map_smul' := fun c x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      change pR ((algebraMap A Abar a) • x) = (algebraMap A Abar a) • pR x
      rw [algebraMap_smul, algebraMap_smul, pR.map_smul]
  }
  refine ⟨{
    i := ModuleCat.ofHom iBar
    r := ModuleCat.ofHom pBar
    retract := by
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_id]
      apply LinearMap.ext
      intro q
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      change pR (iR (Ideal.Quotient.mk (maximalIdeal A) r)) = Ideal.Quotient.mk (maximalIdeal A) r
      rw [show iR (Ideal.Quotient.mk (maximalIdeal A) r) =
            Submodule.Quotient.mk (p := y • (⊤ : Submodule A (maximalIdeal A)))
              ⟨r * y, Ideal.mul_mem_left _ r hy⟩ from Submodule.liftQ_apply (maximalIdeal A) iA r]
      rw [show pR (Submodule.Quotient.mk (p := y • (⊤ : Submodule A (maximalIdeal A)))
            ⟨r * y, Ideal.mul_mem_left _ r hy⟩) =
            Ideal.Quotient.mk (maximalIdeal A) (rep ⟨r * y, Ideal.mul_mem_left _ r hy⟩)
          from Submodule.liftQ_apply (y • (⊤ : Submodule A (maximalIdeal A))) pA _]
      rw [Ideal.Quotient.eq]
      exact huniq ⟨r * y, Ideal.mul_mem_left _ r hy⟩ _ r (hrep _) (by simp)
  }⟩

lemma regOfPD
    (base : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V],
      Res A V 0 ↔ ∃ k : ℕ, Nonempty (V ≃ₗ[A] (Fin k → A)))
    (step : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V] {d : ℕ},
      Res A V (d+1) ↔ ∃ (W : Type) (_addW : AddCommGroup W) (_modW : Module A W) (k : ℕ)
        (f : W →ₗ[A] (Fin k → A)) (g : (Fin k → A) →ₗ[A] V),
        Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧ Res A W d) :
    ∀ (m : ℕ) (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      (maximalIdeal A).spanFinrank = m →
      (∃ r : ℕ, HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ maximalIdeal A)) r) →
      IsRegularLocalRing A
  | 0, A, _, _, _, hm, _ => by
    let : Field A := (isField_of_spanFinrank_maximalIdeal_zero hm).toField
    infer_instance
  | m + 1, A, _, _, _, hm, ⟨r, hr⟩ => by
    have hm_ne_bot : maximalIdeal A ≠ ⊥ := by
      intro hbot
      have : (maximalIdeal A).spanFinrank = 0 := by simp [hbot]
      omega
    have hnot_ass : maximalIdeal A ∉ associatedPrimes A A :=
      avoidMax base step hm_ne_bot hr
    have hass_fin : (associatedPrimes A A).Finite := associatedPrimes.finite A A
    have hass_prime : ∀ P ∈ associatedPrimes A A, P.IsPrime := fun P hP => hP.1
    have hass_ne : ∀ P ∈ associatedPrimes A A, P ≠ maximalIdeal A :=
      fun P hP hEq => hnot_ass (hEq ▸ hP)
    obtain ⟨y, hy, hy2, hynot⟩ :=
      exists_notMem_sq_and_notMem_primes hm_ne_bot hass_fin hass_prime hass_ne
    have hy_nzd : y ∈ nonZeroDivisors A := by
      have hcompl : y ∉ ⋃ P ∈ associatedPrimes A A, (P : Set A) := by
        simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
        exact hynot
      rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors A] at hcompl
      simpa using hcompl
    have hregA : IsSMulRegular A y :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors hy_nzd
    have hregM : IsSMulRegular (maximalIdeal A) y := by
      intro a b hab
      apply Subtype.ext
      exact hregA (congrArg Subtype.val hab)
    -- Obtain HasProjectiveDimensionLE (maximalIdeal A) r
    have hpdM : HasProjectiveDimensionLE (ModuleCat.of A (maximalIdeal A)) r := by
      cases r with
      | zero =>
        exfalso
        have : Projective (ModuleCat.of A (A ⧸ maximalIdeal A)) :=
          (projective_iff_hasProjectiveDimensionLE_zero _).mpr hr
        have : Module.Projective A (A ⧸ maximalIdeal A) :=
          (IsProjective.iff_projective (R := A) (A ⧸ maximalIdeal A)).mpr inferInstance
        have : Module.Free A (A ⧸ maximalIdeal A) := Module.free_of_flat_of_isLocalRing
        have : Nontrivial (A ⧸ maximalIdeal A) :=
          Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal A).ne_top
        have hann : Module.annihilator A (A ⧸ maximalIdeal A) = ⊥ :=
          Module.annihilator_eq_bot.mpr inferInstance
        apply hm_ne_bot
        rw [← le_bot_iff, ← hann]
        intro z hz
        rw [Module.mem_annihilator]
        intro q
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right s _ hz)
      | succ r' =>
        let g : A →ₗ[A] (A ⧸ maximalIdeal A) := (Ideal.Quotient.mkₐ A (maximalIdeal A)).toLinearMap
        have hg : Function.Surjective g := Ideal.Quotient.mk_surjective
        let S := g.shortComplexKer
        have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hg
        have : Projective (ModuleCat.of A A) :=
          (IsProjective.iff_projective (R := A) A).mp inferInstance
        have hker : HasProjectiveDimensionLE (ModuleCat.of A (LinearMap.ker g)) r' :=
          (hS.hasProjectiveDimensionLT_X₃_iff r' inferInstance).mp hr
        have hkeq : LinearMap.ker g = maximalIdeal A := Ideal.mk_ker
        have e : (LinearMap.ker g) ≃ₗ[A] maximalIdeal A := LinearEquiv.ofEq _ _ hkeq
        have hM' : HasProjectiveDimensionLE (ModuleCat.of A (maximalIdeal A)) r' :=
          ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
            (M := ModuleCat.of A (LinearMap.ker g))
            (N := ModuleCat.of A (maximalIdeal A)) e r'
        exact hasProjectiveDimensionLT_of_ge _ (r' + 1) (r' + 2) (Nat.le_succ _)
    have : Module.Finite A (maximalIdeal A) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    have hresM : Res A (maximalIdeal A) r :=
      resOfPD base step r (maximalIdeal A) hpdM
    have hresQ : Res (A ⧸ Ideal.span {y}) (QuotSMulTop y (maximalIdeal A)) r :=
      resQuot base step hregA hresM hregM
    have hpdQ : HasProjectiveDimensionLE
        (ModuleCat.of (A ⧸ Ideal.span {y}) (QuotSMulTop y (maximalIdeal A))) r :=
      resPD base step hresQ
    have hne : Ideal.span {y} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal A).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal A)).mpr hy))
    let Abar := A ⧸ Ideal.span {y}
    let _ : IsLocalRing Abar := isLocalRing_quotient_of_ne_top hne
    have hyle : Ideal.span {y} ≤ maximalIdeal A :=
      (Ideal.span_singleton_le_iff_mem (maximalIdeal A)).mpr hy
    let : Algebra Abar (A ⧸ maximalIdeal A) := (Ideal.Quotient.factor hyle).toAlgebra
    have : IsScalarTower A Abar (A ⧸ maximalIdeal A) := by
      refine IsScalarTower.of_algebraMap_eq fun r => ?_
      change Ideal.Quotient.mk (maximalIdeal A) r =
        Ideal.Quotient.factor hyle (Ideal.Quotient.mk (Ideal.span {y}) r)
      rw [Ideal.Quotient.factor_mk]
    obtain ⟨ret⟩ := retract_residueField_of_notMem_sq hy hy2
    have hpdRes : HasProjectiveDimensionLE (ModuleCat.of Abar (A ⧸ maximalIdeal A)) r :=
      ret.hasProjectiveDimensionLT (r + 1)
    -- A / m ≃ₗ[Abar] Abar / maximalIdeal Abar
    have hmap : maximalIdeal Abar = (maximalIdeal A).map (Ideal.Quotient.mk (Ideal.span {y})) :=
      maximalIdeal_quotient_eq_map hne
    let φA : A →ₗ[A] (Abar ⧸ maximalIdeal Abar) :=
      (Ideal.Quotient.mkₐ Abar (maximalIdeal Abar)).toLinearMap.restrictScalars A
        |>.comp (Ideal.Quotient.mkₐ A (Ideal.span {y})).toLinearMap
    have hkerφ : LinearMap.ker φA = maximalIdeal A := by
      ext z
      change Ideal.Quotient.mk (maximalIdeal Abar) (Ideal.Quotient.mk (Ideal.span {y}) z) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, hmap, mk_mem_map_iff_mem_sup,
        sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem (maximalIdeal A)).mpr hy)]
    have hsurjφ : Function.Surjective φA :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    let eRes : (A ⧸ maximalIdeal A) ≃ₗ[Abar] (Abar ⧸ maximalIdeal Abar) :=
      ((Submodule.quotEquivOfEq _ _ hkerφ.symm).trans
        (φA.quotKerEquivOfSurjective hsurjφ)).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    have hpdResBar : HasProjectiveDimensionLE (ModuleCat.of Abar (Abar ⧸ maximalIdeal Abar)) r :=
      ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
        (M := ModuleCat.of Abar (A ⧸ maximalIdeal A))
        (N := ModuleCat.of Abar (Abar ⧸ maximalIdeal Abar)) eRes r
    have hsf : (maximalIdeal Abar).spanFinrank = m := by
      have h1 : (maximalIdeal Abar).spanFinrank + 1 = (maximalIdeal A).spanFinrank :=
        spanFinrank_maximalIdeal_quotient_span_singleton hy hy2
      omega
    have hregBar : IsRegularLocalRing Abar :=
      regOfPD base step m Abar hsf ⟨r, hpdResBar⟩
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    have hdimEq := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hregA hy
    rw [← hdimEq, ← hregBar.spanFinrank_maximalIdeal, hm, hsf]
    norm_cast

lemma localized_quotient_prime_equiv {R : Type} [CommRing R] (Q : Ideal R) [Q.IsPrime] :
    Nonempty (LocalizedModule Q.primeCompl (R ⧸ Q) ≃ₗ[Localization.AtPrime Q]
      (Localization.AtPrime Q ⧸ maximalIdeal (Localization.AtPrime Q))) := by
  constructor
  let A := Localization.AtPrime Q
  let mA := maximalIdeal A
  have hmA : mA = Q.map (algebraMap R A) := (Localization.AtPrime.map_eq_maximalIdeal (I := Q)).symm
  let fR : R →ₗ[R] (A ⧸ mA) :=
    (Ideal.Quotient.mkₐ A mA).toLinearMap.restrictScalars R |>.comp (Algebra.linearMap R A)
  have hQle : Q ≤ LinearMap.ker fR := by
    intro r hr
    change Ideal.Quotient.mk mA (algebraMap R A r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hmA]
    exact Ideal.mem_map_of_mem _ hr
  let φ : (R ⧸ Q) →ₗ[R] (A ⧸ mA) := Submodule.liftQ Q fR hQle
  have : IsLocalizedModule Q.primeCompl φ := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [Module.End.isUnit_iff]
      obtain ⟨u, hu⟩ := IsLocalization.map_units A s
      refine ⟨fun x y hxy => ?_, fun y => ⟨(↑u⁻¹ : A) • y, ?_⟩⟩
      · have h1 : (u : A) • x = (u : A) • y := by simpa [hu, Algebra.smul_def] using hxy
        have h2 := congrArg ((↑u⁻¹ : A) • ·) h1
        simpa [smul_smul] using h2
      · rw [Module.algebraMap_end_apply, ← algebraMap_smul A (s : R), ← hu, smul_smul,
          Units.mul_inv, one_smul]
    · intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj Q.primeCompl a
      refine ⟨⟨Ideal.Quotient.mk Q r, s⟩, ?_⟩
      simp only [Submonoid.smul_def, ← algebraMap_smul A (s : R)]
      change Ideal.Quotient.mk mA (algebraMap R A s * a) = Ideal.Quotient.mk mA (algebraMap R A r)
      rw [mul_comm, hrs]
    · intro x y hxy
      obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hmem : algebraMap R A (r₁ - r₂) ∈ Q.map (algebraMap R A) := by
        rw [← hmA, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero]
        exact hxy
      rw [IsLocalization.mem_map_algebraMap_iff Q.primeCompl A] at hmem
      obtain ⟨⟨⟨q, hq⟩, s⟩, hqs⟩ := hmem
      have hdiff : algebraMap R A ((s : R) * (r₁ - r₂)) = algebraMap R A q := by
        rw [map_mul, mul_comm, hqs]
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists Q.primeCompl A).mp hdiff
      refine ⟨t * s, ?_⟩
      change Ideal.Quotient.mk Q (((t * s : Q.primeCompl) : R) * r₁) =
        Ideal.Quotient.mk Q (((t * s : Q.primeCompl) : R) * r₂)
      rw [Ideal.Quotient.eq]
      have : ((t * s : Q.primeCompl) : R) * r₁ - ((t * s : Q.primeCompl) : R) * r₂ = (t : R) * q := by
        have hmul : (t : R) * ((s : R) * (r₁ - r₂)) = (t : R) * q := ht
        calc ((t * s : Q.primeCompl) : R) * r₁ - ((t * s : Q.primeCompl) : R) * r₂
            = (t : R) * ((s : R) * (r₁ - r₂)) := by simp [Submonoid.coe_mul]; ring
          _ = (t : R) * q := hmul
      rw [this]
      exact Ideal.mul_mem_left _ _ hq
  exact (IsLocalizedModule.iso Q.primeCompl φ).extendScalarsOfIsLocalization Q.primeCompl A

lemma regLoc
    (base : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V],
      Res A V 0 ↔ ∃ k : ℕ, Nonempty (V ≃ₗ[A] (Fin k → A)))
    (step : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V] {d : ℕ},
      Res A V (d+1) ↔ ∃ (W : Type) (_addW : AddCommGroup W) (_modW : Module A W) (k : ℕ)
        (f : W →ₗ[A] (Fin k → A)) (g : (Fin k → A) →ₗ[A] V),
        Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧ Res A W d) {R : Type} [CommRing R] [IsRegularLocalRing R]
    (Q : Ideal R) [Q.IsPrime] : IsRegularLocalRing (Localization.AtPrime Q) := by
  let A := Localization.AtPrime Q
  have : Module.Finite R (R ⧸ Q) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R Q).toLinearMap Ideal.Quotient.mk_surjective
  have hpd := hasProjectiveDimensionLE_of_isRegularLocalRing (R := R) (R ⧸ Q)
  have hres := resOfPD base step (maximalIdeal R).spanFinrank (R ⧸ Q) hpd
  have hresA : Res A (LocalizedModule Q.primeCompl (R ⧸ Q)) (maximalIdeal R).spanFinrank :=
    resLoc base step Q.primeCompl hres
  have hresRes : Res A (A ⧸ maximalIdeal A) (maximalIdeal R).spanFinrank :=
    resEquiv base step (localized_quotient_prime_equiv Q).some hresA
  exact regOfPD base step
    (maximalIdeal A).spanFinrank A rfl ⟨(maximalIdeal R).spanFinrank, resPD base step hresRes⟩

end Resolutions

lemma isRegularLocalRing_localization_atPrime {R : Type} [CommRing R] [IsRegularLocalRing R]
    (Q : Ideal R) [Q.IsPrime] : IsRegularLocalRing (Localization.AtPrime Q) := by
  obtain ⟨Res, base, step⟩ := resolutionRules
  exact regLoc base step Q

end AuslanderBuchsbaum
open OMA.S_mo_243113 AuslanderBuchsbaum IsLocalRing
open CategoryTheory Abelian
open scoped TensorProduct
/-! ### Section 1: Adic completion of a Noetherian ring is Noetherian -/

lemma factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hmn : m ≤ n)
    (y : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n y) = AdicCompletion.evalₐ I m y := by
  obtain ⟨cs, rfl⟩ := AdicCompletion.mk_surjective I R y
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have h : cs.val m - cs.val n ∈ I ^ m • (⊤ : Ideal R) := SModEq.sub_mem.mp (cs.property hmn)
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
  have hneg : cs.val n - cs.val m = -(cs.val m - cs.val n) := by ring
  rw [hneg]
  exact neg_mem h

lemma exists_homogeneous_aeval_eq {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R)
    (I : Ideal R) (hI : Ideal.span (Set.range a) = I) :
    ∀ k : ℕ, ∀ x ∈ I ^ k,
      ∃ p : MvPolynomial (Fin m) R, p.IsHomogeneous k ∧ MvPolynomial.aeval a p = x
  | 0, x, _ =>
    ⟨MvPolynomial.C x, MvPolynomial.isHomogeneous_C (Fin m) x,
      by simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]⟩
  | k + 1, x, hx => by
    rw [pow_succ, ← Ideal.smul_eq_mul] at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro u hu v hv
      obtain ⟨p, hp, rfl⟩ := exists_homogeneous_aeval_eq a I hI k u hu
      rw [← hI] at hv
      induction hv using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        exact ⟨p * MvPolynomial.X j, hp.mul (MvPolynomial.isHomogeneous_X R j),
          by simp only [map_mul, MvPolynomial.aeval_X, smul_eq_mul]⟩
      | zero =>
        exact ⟨0, MvPolynomial.isHomogeneous_zero (Fin m) R (k + 1),
          by simp only [map_zero, smul_zero]⟩
      | add _ _ _ _ ihy ihz =>
        obtain ⟨q₁, hq₁, e₁⟩ := ihy
        obtain ⟨q₂, hq₂, e₂⟩ := ihz
        exact ⟨q₁ + q₂, hq₁.add hq₂, by simp only [map_add, e₁, e₂, smul_add]⟩
      | smul r _ _ ihy =>
        obtain ⟨q, hq, e⟩ := ihy
        refine ⟨MvPolynomial.C r * q, hq.C_mul r, ?_⟩
        simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, e,
          smul_eq_mul]
        ring
    · intro _ _ hx' hy'
      obtain ⟨p₁, hp₁, e₁⟩ := hx'
      obtain ⟨p₂, hp₂, e₂⟩ := hy'
      exact ⟨p₁ + p₂, hp₁.add hp₂, by simp only [map_add, e₁, e₂]⟩

lemma isNoetherianRing_adicCompletion {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  let m := Fintype.card s
  let e : s ≃ Fin m := Fintype.equivFin s
  let a : Fin m → R := fun j => (e.symm j).1
  have hrange : Set.range a = (s : Set R) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (e.symm j).2
    · intro hx
      refine ⟨e ⟨x, hx⟩, ?_⟩
      simp only [a, Equiv.symm_apply_apply]
  have hI : Ideal.span (Set.range a) = I := by rw [hrange]; exact hs
  let evalA : MvPolynomial (Fin m) R →+* R := (MvPolynomial.aeval a).toRingHom
  have hle1 : (MvPolynomial.idealOfVars (Fin m) R).map evalA ≤ I := by
    rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [← hI]
    exact Ideal.subset_span ⟨j, by
      change a j = MvPolynomial.aeval a (MvPolynomial.X j)
      rw [MvPolynomial.aeval_X]⟩
  have hker (n : ℕ) : MvPolynomial.idealOfVars (Fin m) R ^ n ≤ (I ^ n).comap evalA := by
    rw [← Ideal.map_le_iff_le_comap]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Ideal.map_mul]
      exact Ideal.mul_mono ih hle1
  let f (n : ℕ) : MvPowerSeries (Fin m) R →+* R ⧸ I ^ n :=
    (Ideal.quotientMap (I ^ n) evalA (hker n)).comp
      (MvPowerSeries.truncTotalAlgHom (Fin m) R n).toRingHom
  have hf : ∀ {k n : ℕ} (hle : k ≤ n), (Ideal.Quotient.factorPow I hle).comp (f n) = f k := by
    intro k n hle
    ext F
    change Ideal.Quotient.mk (I ^ k) (evalA (F.truncTotal n)) =
      Ideal.Quotient.mk (I ^ k) (evalA (F.truncTotal k))
    rw [Ideal.Quotient.eq, ← map_sub]
    exact hker k (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl F)
  let Φ : MvPowerSeries (Fin m) R →+* AdicCompletion I R := AdicCompletion.liftRingHom I f hf
  have hΦ : Function.Surjective Φ := by
    intro y
    let s₀ : ℕ → R := fun n =>
      if n = 0 then 0 else (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n y)).choose
    have hs₀ : ∀ n, Ideal.Quotient.mk (I ^ n) (s₀ n) = AdicCompletion.evalₐ I n y := by
      intro n
      by_cases hn : n = 0
      · subst hn
        have : Subsingleton (R ⧸ I ^ 0) :=
          Ideal.Quotient.subsingleton_iff.mpr (by simp)
        exact Subsingleton.elim _ _
      · simp only [s₀, if_neg hn]
        exact (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n y)).choose_spec
    have hdiff (k : ℕ) : s₀ (k + 1) - s₀ k ∈ I ^ k := by
      rw [← Ideal.Quotient.eq]
      have hfac := factorPow_evalₐ I (Nat.le_succ k) y
      rw [← hs₀ (k + 1), ← hs₀ k] at hfac
      simpa only [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk] using hfac
    choose p hp_hom hp_eval using fun k => exists_homogeneous_aeval_eq a I hI k _ (hdiff k)
    let F : MvPowerSeries (Fin m) R := fun d => (p d.degree).coeff d
    have htrunc (n : ℕ) : F.truncTotal n = ∑ k ∈ Finset.range n, p k := by
      ext d
      rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPolynomial.coeff_sum]
      by_cases hd : d.degree < n
      · rw [if_pos hd, Finset.sum_eq_single d.degree]
        · rfl
        · intro k _ hkd
          exact (hp_hom k).coeff_eq_zero (Ne.symm hkd)
        · intro hnot
          exact (hnot (Finset.mem_range.mpr hd)).elim
      · rw [if_neg hd, Eq.comm]
        refine Finset.sum_eq_zero fun k hk => (hp_hom k).coeff_eq_zero ?_
        have hklt : k < n := Finset.mem_range.mp hk
        omega
    refine ⟨F, AdicCompletion.ext_evalₐ fun n => ?_⟩
    rw [AdicCompletion.evalₐ_liftRingHom]
    change Ideal.Quotient.mk (I ^ n) (evalA (F.truncTotal n)) = AdicCompletion.evalₐ I n y
    rw [htrunc n, map_sum]
    have hsum : ∑ k ∈ Finset.range n, evalA (p k) = s₀ n := by
      induction n with
      | zero => simp [s₀]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, show evalA (p k) = s₀ (k + 1) - s₀ k from hp_eval k]
        ring
    rw [hsum, hs₀ n]
  exact isNoetherianRing_of_surjective (MvPowerSeries (Fin m) R) (AdicCompletion I R) Φ hΦ

/-! ### Section 2: Completion of a regular local ring is a regular local ring of equal dimension -/

lemma ringKrullDim_le_of_faithfullyFlat {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  have : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun l => ?_
  obtain ⟨P, _, _⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := S) l.last.asIdeal
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P
  rw [← hlen]
  exact le_iSup (fun p : LTSeries (PrimeSpectrum S) => (p.length : WithBot ℕ∞)) L

lemma isRegularLocalRing_adicCompletion (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsRegularLocalRing (AdicCompletion (maximalIdeal R) R) := by
  have : IsNoetherianRing (AdicCompletion (maximalIdeal R) R) :=
    isNoetherianRing_adicCompletion (maximalIdeal R)
  have : Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [AdicCompletion.spanFinrank_maximalIdeal_eq, IsRegularLocalRing.spanFinrank_maximalIdeal]
  exact ringKrullDim_le_of_faithfullyFlat

lemma ringKrullDim_adicCompletion_eq (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    ringKrullDim (AdicCompletion (maximalIdeal R) R) = ringKrullDim R := by
  have : IsRegularLocalRing (AdicCompletion (maximalIdeal R) R) :=
    isRegularLocalRing_adicCompletion R
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := AdicCompletion (maximalIdeal R) R),
    AdicCompletion.spanFinrank_maximalIdeal_eq, IsRegularLocalRing.spanFinrank_maximalIdeal]

/-! ### Section 3: Surjective transition maps on maximal-adic completions -/

lemma exists_completion_hom {S R : Type*} [CommRing S] [CommRing R]
    [IsNoetherianRing S] [IsNoetherianRing R] [IsLocalRing S] [IsLocalRing R]
    (φ : S →+* R) (hφ : Function.Surjective φ) :
    ∃ ψ : AdicCompletion (maximalIdeal S) S →+* AdicCompletion (maximalIdeal R) R,
      Function.Surjective ψ ∧
      ∀ n x (r : S),
        AdicCompletion.evalₐ (maximalIdeal S) n x =
          Ideal.Quotient.mk ((maximalIdeal S) ^ n) r →
        AdicCompletion.evalₐ (maximalIdeal R) n (ψ x) =
          Ideal.Quotient.mk ((maximalIdeal R) ^ n) (φ r) := by
  classical
  have hmap (n : ℕ) : ((maximalIdeal S) ^ n).map φ = (maximalIdeal R) ^ n := by
    rw [Ideal.map_pow, IsLocalRing.map_maximalIdeal_of_surjective φ hφ]
  have hle (n : ℕ) : (maximalIdeal S) ^ n ≤ ((maximalIdeal R) ^ n).comap φ :=
    Ideal.map_le_iff_le_comap.mp (hmap n).le
  let f (n : ℕ) : AdicCompletion (maximalIdeal S) S →+* R ⧸ (maximalIdeal R) ^ n :=
    (Ideal.quotientMap ((maximalIdeal R) ^ n) φ (hle n)).comp
      (AdicCompletion.evalₐ (maximalIdeal S) n).toRingHom
  have hf : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorPow (maximalIdeal R) hmn).comp (f n) = f m := by
    intro m n hmn
    ext x
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal S) n x)
    have hrm : AdicCompletion.evalₐ (maximalIdeal S) m x =
        Ideal.Quotient.mk ((maximalIdeal S) ^ m) r := by
      rw [← factorPow_evalₐ (maximalIdeal S) hmn x, ← hr, Ideal.Quotient.factorPow,
        Ideal.Quotient.factor_mk]
    change Ideal.Quotient.factorPow (maximalIdeal R) hmn
        (Ideal.quotientMap ((maximalIdeal R) ^ n) φ (hle n)
          (AdicCompletion.evalₐ (maximalIdeal S) n x)) =
      Ideal.quotientMap ((maximalIdeal R) ^ m) φ (hle m)
        (AdicCompletion.evalₐ (maximalIdeal S) m x)
    rw [← hr, hrm, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
      Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  let ψ : AdicCompletion (maximalIdeal S) S →+* AdicCompletion (maximalIdeal R) R :=
    AdicCompletion.liftRingHom (maximalIdeal R) f hf
  have heval : ∀ n x (r : S),
      AdicCompletion.evalₐ (maximalIdeal S) n x =
        Ideal.Quotient.mk ((maximalIdeal S) ^ n) r →
      AdicCompletion.evalₐ (maximalIdeal R) n (ψ x) =
        Ideal.Quotient.mk ((maximalIdeal R) ^ n) (φ r) := by
    intro n x r hr
    rw [AdicCompletion.evalₐ_liftRingHom]
    change Ideal.quotientMap ((maximalIdeal R) ^ n) φ (hle n)
        (AdicCompletion.evalₐ (maximalIdeal S) n x) =
      Ideal.Quotient.mk ((maximalIdeal R) ^ n) (φ r)
    rw [hr, Ideal.quotientMap_mk]
  refine ⟨ψ, ?_, heval⟩
  intro y
  let b : ℕ → R := fun n =>
    (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n y)).choose
  have hb (n : ℕ) :
      Ideal.Quotient.mk ((maximalIdeal R) ^ n) (b n) =
        AdicCompletion.evalₐ (maximalIdeal R) n y :=
    (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n y)).choose_spec
  have hbdiff (n : ℕ) : b (n + 1) - b n ∈ (maximalIdeal R) ^ n := by
    rw [← Ideal.Quotient.eq]
    have hfac := factorPow_evalₐ (maximalIdeal R) (Nat.le_succ n) y
    rw [← hb (n + 1), ← hb n] at hfac
    simpa only [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk] using hfac
  have step (n : ℕ) (s : S) (hs : φ s = b n) :
      ∃ s' : S, φ s' = b (n + 1) ∧ s' - s ∈ (maximalIdeal S) ^ n := by
    have hmem : b (n + 1) - φ s ∈ ((maximalIdeal S) ^ n).map φ := by
      rw [hmap n, hs]
      exact hbdiff n
    obtain ⟨d, hd, hφd⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).mp hmem
    refine ⟨s + d, ?_, by convert hd using 1; ring⟩
    rw [map_add, hφd]
    ring
  let seq : ∀ n : ℕ, {s : S // φ s = b n} := Nat.rec
    (motive := fun n => {s : S // φ s = b n})
    ⟨(hφ (b 0)).choose, (hφ (b 0)).choose_spec⟩
    (fun n prev =>
      ⟨(step n prev.1 prev.2).choose, (step n prev.1 prev.2).choose_spec.1⟩)
  have hseq_diff (n : ℕ) : (seq (n + 1)).1 - (seq n).1 ∈ (maximalIdeal S) ^ n :=
    (step n (seq n).1 (seq n).2).choose_spec.2
  let cs : AdicCompletion.AdicCauchySequence (maximalIdeal S) S :=
    AdicCompletion.AdicCauchySequence.mk (maximalIdeal S) S (fun n => (seq n).1) fun n => by
      rw [SModEq.sub_mem]
      change (seq n).1 - (seq (n + 1)).1 ∈ (maximalIdeal S) ^ n • (⊤ : Ideal S)
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      have hneg : (seq n).1 - (seq (n + 1)).1 = -((seq (n + 1)).1 - (seq n).1) := by ring
      rw [hneg]
      exact neg_mem (hseq_diff n)
  refine ⟨AdicCompletion.mk (maximalIdeal S) S cs, AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [heval n _ (seq n).1 (AdicCompletion.evalₐ_mk (maximalIdeal S) n cs), (seq n).2, hb n]

/-! ### Section 4: Faithfully flat descent of Noetherianity and regularity -/

lemma isNoetherianRing_of_faithfullyFlat {B C : Type*} [CommRing B] [CommRing C]
    [Algebra B C] [Module.FaithfullyFlat B C] [IsNoetherianRing C] :
    IsNoetherianRing B := by
  let emb : Ideal B ↪o Ideal C := {
    toFun := Ideal.map (algebraMap B C)
    inj' := Ideal.map_injective_of_faithfullyFlat
    map_rel_iff' := by
      intro I J
      refine ⟨fun h => ?_, fun h => Ideal.map_mono h⟩
      have h' : (I.map (algebraMap B C)).comap (algebraMap B C) ≤
          (J.map (algebraMap B C)).comap (algebraMap B C) :=
        Ideal.comap_mono h
      rwa [Ideal.comap_map_eq_self_of_faithfullyFlat,
        Ideal.comap_map_eq_self_of_faithfullyFlat] at h'
  }
  exact isNoetherianRing_iff.mpr
    (isNoetherian_mk ⟨OrderEmbedding.wellFounded emb.dual
      (isNoetherianRing_iff.mp ‹IsNoetherianRing C›).wf⟩)

lemma hasProjectiveDimensionLE_of_faithfullyFlat
    {B C : Type} [CommRing B] [CommRing C] [IsLocalRing B] [IsNoetherianRing B]
    [Algebra B C] [Module.FaithfullyFlat B C] :
    ∀ (d : ℕ) (M : Type) [AddCommGroup M] [Module B M] [Module.Finite B M],
      HasProjectiveDimensionLE (ModuleCat.of C (C ⊗[B] M)) d →
      HasProjectiveDimensionLE (ModuleCat.of B M) d
  | 0, M, _, _, _, hM => by
    have : Projective (ModuleCat.of C (C ⊗[B] M)) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr hM
    have : Module.Projective C (C ⊗[B] M) :=
      (IsProjective.iff_projective (R := C) (C ⊗[B] M)).mpr inferInstance
    have : Module.Flat C (C ⊗[B] M) := inferInstance
    have : Module.Flat B M := Module.Flat.of_flat_tensorProduct B M C
    have : Module.Free B M := Module.free_of_flat_of_isLocalRing
    have : Projective (ModuleCat.of B M) :=
      (IsProjective.iff_projective (R := B) M).mp inferInstance
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  | d + 1, M, _, _, _, hM => by
    obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' B M
    let K := LinearMap.ker g
    have : Module.Finite B K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    let fC : (C ⊗[B] K) →ₗ[C] (C ⊗[B] (Fin k → B)) := K.subtype.baseChange C
    let gC : (C ⊗[B] (Fin k → B)) →ₗ[C] (C ⊗[B] M) := g.baseChange C
    have hcompC : gC.comp fC = 0 := by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul c v =>
        change g.baseChange C (K.subtype.baseChange C (c ⊗ₜ[B] v)) = 0
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        have hv : g (K.subtype v) = 0 := v.2
        rw [hv, TensorProduct.tmul_zero]
      | add _ _ hx hy => simp only [map_add, LinearMap.zero_apply, hx, hy, add_zero]
    have hfC : Function.Injective fC := by
      simpa only [fC, LinearMap.baseChange_eq_ltensor] using
        Module.Flat.lTensor_preserves_injective_linearMap K.subtype Subtype.val_injective
    have hgC : Function.Surjective gC := by
      simpa only [gC, LinearMap.baseChange_eq_ltensor] using
        LinearMap.lTensor_surjective C hg
    have hexC : Function.Exact fC gC := by
      simpa only [fC, gC, LinearMap.baseChange_eq_ltensor] using
        Module.Flat.lTensor_exact C (LinearMap.exact_subtype_ker_map g)
    let SC : ShortComplex (ModuleCat.{0} C) := ModuleCat.shortComplexOfCompEqZero fC gC hcompC
    have hSC : SC.ShortExact := {
      exact := (ShortComplex.moduleCat_exact_iff SC).mpr fun x hx => (hexC x).mp hx
      mono_f := (ModuleCat.mono_iff_injective _).mpr hfC
      epi_g := (ModuleCat.epi_iff_surjective _).mpr hgC
    }
    have : Module.Free C (C ⊗[B] (Fin k → B)) :=
      Module.Free.of_equiv (TensorProduct.piScalarRight B C C (Fin k)).symm
    have : Projective (ModuleCat.of C (C ⊗[B] (Fin k → B))) :=
      (IsProjective.iff_projective (R := C) (C ⊗[B] (Fin k → B))).mp inferInstance
    have hKC : HasProjectiveDimensionLE (ModuleCat.of C (C ⊗[B] K)) d :=
      (hSC.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp hM
    have : HasProjectiveDimensionLE (ModuleCat.of B K) d :=
      hasProjectiveDimensionLE_of_faithfullyFlat d K hKC
    have : Projective (ModuleCat.of B (Fin k → B)) :=
      (IsProjective.iff_projective (R := B) (Fin k → B)).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of B (Fin k → B)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of B (Fin k → B)) (d + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (d + 2) (by omega)
    exact hasProjectiveDimensionLE_of_shortExact K.subtype g Subtype.val_injective hg
      (Submodule.range_subtype K) d

lemma isRegularLocalRing_of_faithfullyFlat {B C : Type} [CommRing B] [CommRing C]
    [IsLocalRing B] [IsRegularLocalRing C] [Algebra B C]
    [IsLocalHom (algebraMap B C)] [Module.Flat B C] :
    IsRegularLocalRing B := by
  have : Module.FaithfullyFlat B C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : IsNoetherianRing B := isNoetherianRing_of_faithfullyFlat (C := C)
  let qB : B →ₗ[B] (B ⧸ maximalIdeal B) := (Ideal.Quotient.mkₐ B (maximalIdeal B)).toLinearMap
  have hqB : Function.Surjective qB := Ideal.Quotient.mk_surjective
  have : Module.Finite B (B ⧸ maximalIdeal B) := Module.Finite.of_surjective qB hqB
  have hsurjC : Function.Surjective (qB.baseChange C) := by
    simpa only [LinearMap.baseChange_eq_ltensor] using
      LinearMap.lTensor_surjective C hqB
  have : Module.Finite C (C ⊗[B] (B ⧸ maximalIdeal B)) :=
    Module.Finite.of_surjective
      ((qB.baseChange C).comp (TensorProduct.AlgebraTensorModule.rid B C C).symm.toLinearMap)
      (hsurjC.comp (TensorProduct.AlgebraTensorModule.rid B C C).symm.surjective)
  have hpdC : HasProjectiveDimensionLE (ModuleCat.of C (C ⊗[B] (B ⧸ maximalIdeal B)))
      (maximalIdeal C).spanFinrank :=
    hasProjectiveDimensionLE_of_isRegularLocalRing (R := C) (C ⊗[B] (B ⧸ maximalIdeal B))
  have hpdB : HasProjectiveDimensionLE (ModuleCat.of B (B ⧸ maximalIdeal B))
      (maximalIdeal C).spanFinrank :=
    hasProjectiveDimensionLE_of_faithfullyFlat (C := C)
      (maximalIdeal C).spanFinrank (B ⧸ maximalIdeal B) hpdC
  obtain ⟨_, base, step⟩ := resolutionRules
  exact regOfPD base step (maximalIdeal B).spanFinrank B rfl ⟨_, hpdB⟩

/-- Test a single colon at a finite-height prime. A multiplier outside
the prime may depend on the colon, but must work for every projection.
Here I is given by a finite generating list a. Only b and entries of a
inside the prime need be considered. -/
def H1 : Prop :=
  ∀ (R : ℕ → Type) [∀ i, CommRing (R i)] [∀ i, IsRegularLocalRing (R i)]
    (φ : ∀ i, R (i+1) →+* R i), (∀ i, Function.Surjective (φ i)) →
    ∀ (Q : Ideal (projLimRing R φ)) [Q.IsPrime], Q.height < ⊤ →
    ∀ (n : ℕ) (a : Fin n → projLimRing R φ) (b : projLimRing R φ),
      (∀ l, a l ∈ Q) → b ∈ Q →
    ∃ d ∉ Q, ∀ i, ∃ j ≥ i, ∀ x : projLimRing R φ,
      b.val j * x.val j ∈ Ideal.span (Set.range fun l => (a l).val j) →
      ∃ z : projLimRing R φ, b*z ∈ Ideal.span (Set.range a) ∧
        z.val i = d.val i * x.val i
namespace Relations
variable {R S : ℕ → Type} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
  {φ : ∀ i, R (i + 1) →+* R i} {ψ : ∀ i, S (i + 1) →+* S i}
lemma below {a b : projLimRing R φ} {k : ℕ} (e : ((Pi.evalRingHom R k).comp (projLimRing R φ).subtype) a = ((Pi.evalRingHom R k).comp (projLimRing R φ).subtype) b)
    {j : ℕ} (hj : j ≤ k) : ((Pi.evalRingHom R j).comp (projLimRing R φ).subtype) a = ((Pi.evalRingHom R j).comp (projLimRing R φ).subtype) b :=
  Nat.decreasingInduction (motive := fun i _ => a.1 i = b.1 i)
    (fun i _ h => by rw [← a.2 i, ← b.2 i, h]) e hj
-- Generalizes the compatible lift in the PID case by @bigdegenenergy.
-- Prescribed conditions need only hold on a tail. Extend downwards by projection.
lemma thread (φ : ∀ i : ℕ, R (i + 1) →+* R i) (k : ℕ) (P : ∀ i, R i → Prop)
    (h0 : ∃ a, P k a)
    (hs : ∀ i ≥ k, ∀ a, P i a → ∃ b, P (i+1) b ∧ φ i b = a) :
    ∃ x : projLimRing R φ, ∀ i ≥ k, P i (((Pi.evalRingHom R i).comp (projLimRing R φ).subtype) x) := by
  classical
  obtain ⟨a, ha⟩ := h0
  let s (i : ℕ) (x : R i) := if h : k ≤ i ∧ P i x then
    (hs i h.1 x h.2).choose else 0
  let x (j : ℕ) : R j := if h : k ≤ j then Nat.leRecOn h (s _) a else
    Nat.decreasingInduction (fun i _ => φ i) a (by omega : j ≤ k)
  have ini : x k = a := by simp [x, Nat.leRecOn_self]
  have step (i : ℕ) (hi : k ≤ i) : x (i+1) = s i (x i) := by
    simp [x, hi, hi.trans (Nat.le_succ i), Nat.leRecOn_succ]
  have hx (i : ℕ) (hi : k ≤ i) : P i (x i) := by
    induction i, hi using Nat.le_induction with
    | base => rwa [ini]
    | succ i hi ih =>
      rw [step i hi, show s i (x i) = _ from dif_pos (And.intro hi ih)]
      exact (hs i hi (x i) ih).choose_spec.1
  refine ⟨⟨x, fun i => ?_⟩, hx⟩
  rcases lt_trichotomy (i + 1) k with h | rfl | h
  · simp only [x, dif_neg (show ¬k ≤ i by omega), dif_neg (show ¬k ≤ i + 1 by omega)]
    exact (Nat.decreasingInduction_succ_left _ _ _ _).symm
  · simp [x, Nat.leRecOn_self]
  · have hi := Nat.le_of_lt_succ h
    rw [step i hi, show s i (x i) = _ from dif_pos (And.intro hi (hx i hi))]
    exact (hs i hi _ (hx i hi)).choose_spec.2

lemma onto (hs : ∀ i, Function.Surjective (φ i)) (k : ℕ) :
    Function.Surjective (((Pi.evalRingHom R k).comp (projLimRing R φ).subtype)) := by
  intro a
  obtain ⟨x,hx⟩ := thread φ k (fun i b => ∀ e : i = k, e ▸ b = a)
    ⟨a, by simp⟩ (by
      intro i hi b _
      obtain ⟨c,hc⟩ := hs i b
      exact ⟨c, fun h => False.elim (by omega),hc⟩)
  exact ⟨x, hx k le_rfl rfl⟩

lemma lower {x y : projLimRing R φ} {i j : ℕ} (h : i ≤ j) (e : x.val j = y.val j) :
    x.val i = y.val i :=
  below (a := x) (b := y) (k := j) e h

lemma dot {n : ℕ} (a x : Fin n → projLimRing R φ) (i : ℕ) :
    (∑ l, a l * x l : projLimRing R φ).val i = ∑ l, (a l).val i * (x l).val i := by
  let p := (Pi.evalRingHom R i).comp (projLimRing R φ).subtype
  exact (map_sum p (fun l => a l * x l) Finset.univ).trans
    (Finset.sum_congr rfl fun l _ => map_mul p (a l) (x l))

end Relations
namespace Relations
section Split
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [IsNoetherianRing A] [Module.Flat A B] [IsLocalRing B]
  [IsLocalHom (algebraMap A B)]

/-- On any finitely generated submodule containing 1 a flat local
algebra admits a linear retraction to the base. -/
lemma retract (M : Submodule A B) (hm : M.FG) (one : M) (h1 : one.val = 1) :
    ∃ f : M →ₗ[A] A, f one = 1 := by
  have : Module.Finite A M := Module.Finite.iff_fg.mpr hm
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  obtain ⟨k,p,g,e⟩ := Module.Flat.exists_factorization_of_finitePresentation M.subtype
  have he : g (p one) = 1 := by rw [← LinearMap.comp_apply, ← e];exact h1
  have h : ∃ i, IsUnit (p one i) := by
    by_contra! h
    have hmem : g (p one) ∈ maximalIdeal B := by
      let b := Finsupp.basisSingleOne (R := A) (ι := Fin k)
      rw [← b.sum_repr (p one), map_sum]
      apply Ideal.sum_mem
      intro i _
      rw [map_smul, Algebra.smul_def]
      apply Ideal.mul_mem_right
      change algebraMap A B (p one i) ∈ maximalIdeal B
      exact fun hu => h i (isUnit_of_map_unit (algebraMap A B) _ hu)
    rw [he] at hmem
    exact hmem isUnit_one
  obtain ⟨i,hi⟩ := h
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv'.mp hi
  exact ⟨a • ((Finsupp.lapply i).comp p),ha⟩

/-- Reflect a simultaneous finite linear system. -/
lemma reflect {k n : ℕ} (v : Fin n → Fin k → A) (x : Fin n → A)
    (y : Fin k → B) (e : ∀ i, (∑ j, v i j • y j) = algebraMap A B (x i)) :
    ∃ z : Fin k → A, ∀ i, (∑ j, v i j * z j) = x i := by
  let M := Submodule.span A (insert (1:B) (Set.range y))
  let one : M := ⟨1,Submodule.subset_span (Set.mem_insert 1 _)⟩
  let u (j : Fin k) : M := ⟨y j,Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j))⟩
  obtain ⟨f,hf⟩ := retract M (Submodule.fg_span ((Set.finite_range _).insert 1)) one rfl
  refine ⟨fun j => f (u j), fun i => ?_⟩
  have h : (∑ j, v i j • u j) = x i • one := by
    apply Subtype.ext
    rw [Submodule.coe_sum,Submodule.coe_smul_of_tower]
    simpa only [Submodule.coe_smul_of_tower, u, one, Algebra.smul_def, mul_one] using e i
  have he := congrArg f h
  simpa only [map_sum,map_smul,hf,smul_eq_mul,mul_one] using he

end Split
end Relations

namespace Relations
variable {R S : ℕ → Type} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
  {φ : ∀ i, R (i + 1) →+* R i} {ψ : ∀ i, S (i + 1) →+* S i}
  [∀ i, Algebra (R i) (S i)] [∀ i, Module.Flat (R i) (S i)]

/-- A relation over the larger tower at j is, at any earlier stage i,
a linear combination of reductions of relations valid at j in the
original tower. -/
lemma descend (hs : ∀ i, Function.Surjective (φ i)) (ht : ∀ i, Function.Surjective (ψ i))
    (f : projLimRing R φ →+* projLimRing S ψ)
    (hf : ∀ x i, (f x).val i = algebraMap (R i) (S i) (x.val i))
    {i j : ℕ} (hij : i ≤ j) {n : ℕ} (a : Fin n → projLimRing R φ)
    (x : Fin n → projLimRing S ψ) (h : (∑ l, (f (a l)).val j * (x l).val j) = 0) :
    ∃ (k : ℕ) (u : Fin n → Fin k → projLimRing R φ) (y : Fin k → S i),
      (∀ l, (x l).val i = ∑ t, (u l t).val i • y t) ∧
      ∀ t, (∑ l, (a l).val j * (u l t).val j) = 0 := by
  have he : (∑ l, (a l).val j • (x l).val j) = 0 := by
    simpa only [hf, Algebra.smul_def] using h
  obtain ⟨k,p,z,eq,hp⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun l => (a l).val j) (x := fun l => (x l).val j) he
  choose u hu using fun l t => onto hs j (p l t)
  choose y hy using fun t => onto ht j (z t)
  change ∀ l t, (u l t).val j = p l t at hu
  change ∀ t, (y t).val j = z t at hy
  refine ⟨k,u,fun t => (y t).val i,fun l => ?_,fun t => ?_⟩
  · have e : (x l).val j = (∑ t, f (u l t) * y t : projLimRing S ψ).val j := by
      rw [dot (fun t => f (u l t)) y j]
      simpa only [hf,hu,hy,Algebra.smul_def] using eq l
    have e' := lower (x := x l) (y := ∑ t, f (u l t) * y t) hij e
    rw [dot (fun t => f (u l t)) y i] at e'
    simpa only [hf,Algebra.smul_def] using e'
  · simpa only [hu] using hp t

end Relations
namespace Relations
section Products
variable {R : ℕ → Type} [∀ i, CommRing (R i)]
  {φ : ∀ i, R (i+1) →+* R i}

/-- Products of two elements in the stagewise closure of a finite ideal
belong to the ideal. Consecutive lifts of b differ by a relation at the
earlier stage. Multiplication by c turns this into the projection of a
global Koszul relation. The successive corrections give a thread. -/
lemma productLift {n : ℕ} (a : Fin n → projLimRing R φ) (b c : projLimRing R φ)
    (hb : ∀ i, ∃ u : Fin n → projLimRing R φ, (∑ l, (a l).val i * (u l).val i) = b.val i)
    (hc : ∀ i, ∃ v : Fin n → projLimRing R φ, (∑ l, (a l).val i * (v l).val i) = c.val i) :
    ∃ w : Fin n → projLimRing R φ, (∑ l, a l * w l) = c * b := by
  classical
  choose u hu using hb
  choose v hv using hc
  let D (x : Fin n → projLimRing R φ) := ∑ l, a l * x l
  let r (i : ℕ) := u i - u (i+1)
  let z (i : ℕ) (l : Fin n) := D (v i) * r i l - D (r i) * v i l
  have hk (i : ℕ) : D (z i) = 0 := by
    simp only [D,z,mul_sub,Finset.sum_sub_distrib]
    simp_rw [mul_left_comm (a _) (∑ l, a l * v i l),
      mul_left_comm (a _) (∑ l, a l * r i l), ← Finset.mul_sum]
    rw [mul_comm,sub_self]
  have hz (i : ℕ) (l : Fin n) :
      (z i l).val i = c.val i * ((u i l).val i - (u (i+1) l).val i) := by
    have h0 : (D (r i)).val i = 0 := by
      have e : (D (u (i+1))).val i = b.val i :=
        lower (x := D (u (i+1))) (y := b) (Nat.le_succ i)
          (by exact (dot a (u (i+1)) _).trans (hu _))
      change (∑ l, a l * (u i l - u (i+1) l) : projLimRing R φ).val i = 0
      simp only [mul_sub,Finset.sum_sub_distrib]
      change (D (u i)).val i - (D (u (i+1))).val i = 0
      exact sub_eq_zero.mpr (((dot a (u i) i).trans (hu i)).trans e.symm)
    have he : (D (v i)).val i = c.val i := (dot a (v i) i).trans (hv i)
    change (D (v i)).val i * ((u i l).val i - (u (i+1) l).val i) -
      (D (r i)).val i * (v i l).val i = _
    rw [he,h0,zero_mul,sub_zero]
  let k (i : ℕ) := ∑ m ∈ Finset.range i, z m
  have hdk (i : ℕ) : D (k i) = 0 := by
    simp only [D,k,Finset.sum_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun m _ => hk m)
  let w (i : ℕ) (l : Fin n) := c * u i l + k i l
  have same (i : ℕ) (l : Fin n) : (w (i+1) l).val i = (w i l).val i := by
    have e : k (i+1) = k i + z i := Finset.sum_range_succ _ _
    unfold w
    rw [e]
    change c.val i * (u (i+1) l).val i + ((k i l).val i + (z i l).val i) =
      c.val i * (u i l).val i + (k i l).val i
    rw [hz];ring
  let y : Fin n → projLimRing R φ := fun l => ⟨fun i => (w i l).val i,
    fun i => ((w (i+1) l).property i).trans (same i l)⟩
  refine ⟨y,Subtype.ext (funext fun i => ?_)⟩
  rw [dot]
  change (∑ l, (a l).val i * (w i l).val i) = c.val i * b.val i
  rw [← dot]
  have e : D (w i) = c * D (u i) + D (k i) := by
    simp only [D,w,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    simp_rw [mul_left_comm (a _) c]
  rw [show (∑ l, a l * w i l) = _ from e,hdk,add_zero]
  exact congrArg (c.val i * ·) ((dot _ _ _).trans (hu i))

end Products
section Colons
variable {R : ℕ → Type} [∀ i, CommRing (R i)]
  [∀ i, IsRegularLocalRing (R i)] {φ : ∀ i, R (i+1) →+* R i}

lemma allColons (h : H1) (hs : ∀ i, Function.Surjective (φ i))
    (Q : Ideal (projLimRing R φ)) [Q.IsPrime] (hq : Q.height < ⊤)
    {n : ℕ} (a : Fin n → projLimRing R φ) (b : projLimRing R φ) :
    ∃ d ∉ Q, ∀ i, ∃ j ≥ i, ∀ x : projLimRing R φ,
      b.val j * x.val j ∈ Ideal.span (Set.range fun l => (a l).val j) →
      ∃ z : projLimRing R φ, b*z ∈ Ideal.span (Set.range a) ∧
        z.val i = d.val i * x.val i := by
  by_cases ha : ∀ l, a l ∈ Q
  · by_cases hb : b ∈ Q
    · exact h R φ hs Q hq n a b ha hb
    refine ⟨b,hb,fun i => ⟨i,le_rfl,fun x hx => ?_⟩⟩
    obtain ⟨y,hy⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    choose u hu using fun l => onto hs i (y l)
    change ∀ l, (u l).val i = y l at hu
    refine ⟨∑ l, u l * a l,Ideal.mul_mem_left _ _
      (Ideal.mem_span_range_iff_exists_fun.mpr ⟨u,rfl⟩),?_⟩
    rw [dot]
    simpa only [hu] using hy
  push Not at ha
  obtain ⟨l,hl⟩ := ha
  refine ⟨a l,hl,fun i => ⟨i,le_rfl,fun x _ => ⟨a l*x,?_,rfl⟩⟩⟩
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self l)))

/-- Correct the first coordinate using a colon. Subtraction leaves a
relation on a shorter row at a sufficiently late intermediate stage. -/
lemma liftRow (h : H1) (hs : ∀ i, Function.Surjective (φ i))
    (Q : Ideal (projLimRing R φ)) [Q.IsPrime] (hq : Q.height < ⊤)
    (n : ℕ) (a : Fin n → projLimRing R φ) :
    ∃ d ∉ Q, ∀ i, ∃ j ≥ i, ∀ u : Fin n → projLimRing R φ,
      (∑ l, (a l).val j * (u l).val j) = 0 →
      ∃ z : Fin n → projLimRing R φ, (∑ l, a l * z l) = 0 ∧
        ∀ l, (z l).val i = d.val i * (u l).val i := by
  induction n with
  | zero => exact ⟨1,‹Q.IsPrime›.one_notMem,fun i => ⟨i,le_rfl,fun u _ => ⟨u,by simp,fun i => Fin.elim0 i⟩⟩⟩
  | succ n ih =>
    let r (l : Fin n) := a l.succ
    obtain ⟨d,hd,hD⟩ := ih r
    obtain ⟨e,he,hE⟩ := allColons h hs Q hq r (a 0)
    refine ⟨d*e,‹Q.IsPrime›.mul_notMem hd he,fun i => ?_⟩
    obtain ⟨m,him,hm⟩ := hD i
    obtain ⟨j,hmj,hj⟩ := hE m
    refine ⟨j,him.trans hmj,fun u hu => ?_⟩
    have hu' : (∑ l, (a l).val m * (u l).val m) = 0 := by
      rw [← dot] at hu ⊢
      exact lower (x := ∑ l, a l * u l) (y := 0) hmj hu
    rw [Fin.sum_univ_succ] at hu hu'
    obtain ⟨x,hx,ex⟩ := hj (u 0) (Ideal.mem_span_range_iff_exists_fun.mpr
      ⟨fun l => -(u l.succ).val j, by
        simp only [r,neg_mul,Finset.sum_neg_distrib]
        simpa only [mul_comm] using (eq_neg_of_add_eq_zero_left hu).symm⟩)
    obtain ⟨y,hy⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    have hy' : (∑ l, (r l).val m * (y l).val m) = (a 0).val m * x.val m := by
      have ee := congrArg (fun t : projLimRing R φ => t.val m) hy
      change (∑ l, y l*r l : projLimRing R φ).val m = (a 0).val m * x.val m at ee
      rw [dot] at ee
      simpa only [mul_comm] using ee
    let v (l : Fin n) := e * u l.succ + y l
    have hv : (∑ l, (r l).val m * (v l).val m) = 0 := by
      change (∑ l, (r l).val m * (e.val m * (u l.succ).val m + (y l).val m)) = 0
      simp only [mul_add,Finset.sum_add_distrib,hy',ex]
      simp_rw [mul_left_comm ((r _).val m) (e.val m),← Finset.mul_sum]
      unfold r
      rw [eq_neg_of_add_eq_zero_right hu']
      ring
    obtain ⟨w,hw,ew⟩ := hm v hv
    refine ⟨Fin.cons (d*x) (fun l => w l - d*y l),?_,?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,mul_sub,Finset.sum_sub_distrib]
      change a 0 * (d*x) + ((∑ l, r l*w l) - ∑ l, r l * (d*y l)) = 0
      rw [hw]
      simp_rw [mul_left_comm (r _) d,← Finset.mul_sum,mul_comm (r _) (y _)]
      rw [hy]
      ring
    · intro l
      refine Fin.cases ?_ (fun k => ?_) l
      · rw [Fin.cons_zero]
        have ex' : x.val i = e.val i * (u 0).val i := lower (x := x) (y := e*u 0) him ex
        change d.val i * x.val i = d.val i * e.val i * (u 0).val i
        rw [ex',mul_assoc]
      · rw [Fin.cons_succ]
        change (w k).val i - d.val i * (y k).val i = d.val i * e.val i * (u k.succ).val i
        rw [ew]
        change d.val i * (e.val i * (u k.succ).val i + (y k).val i) - _ = _
        ring

end Colons
lemma finitePart {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Q : Ideal A) (x : B) (hx : x ∈ Q.map f) :
    ∃ I : Ideal A, I.FG ∧ I ≤ Q ∧ x ∈ I.map f := by
  change x ∈ Submodule.span B (f '' (Q : Set A)) at hx
  refine Submodule.span_induction (p := fun y _ => ∃ I : Ideal A, I.FG ∧ I ≤ Q ∧ y ∈ I.map f)
    ?_ ⟨⊥,Submodule.fg_bot,bot_le,by simp⟩ ?_ ?_ hx
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨Ideal.span {a}, Submodule.fg_span_singleton _,(Ideal.span_singleton_le_iff_mem _).mpr ha,
      Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _))⟩
  · rintro x y _ _ ⟨I,hi,hi',hx⟩ ⟨J,hj,hj',hy⟩
    exact ⟨I ⊔ J,Submodule.FG.sup hi hj,sup_le hi' hj',Ideal.add_mem _
      (Ideal.map_mono le_sup_left hx) (Ideal.map_mono le_sup_right hy)⟩
  · rintro a x _ ⟨I,hi,hi',hx⟩
    exact ⟨I,hi,hi',(I.map f).smul_mem _ hx⟩

variable {R S : ℕ → Type} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
  {φ : ∀ i, R (i + 1) →+* R i} {ψ : ∀ i, S (i + 1) →+* S i}
  [∀ i, Algebra (R i) (S i)] [∀ i, Module.Flat (R i) (S i)]
  [∀ i, IsRegularLocalRing (R i)] [∀ i, IsRegularLocalRing (S i)]
  [∀ i, IsLocalHom (algebraMap (R i) (S i))]

lemma contractAt (hs : ∀ i, Function.Surjective (φ i))
    (f : projLimRing R φ →+* projLimRing S ψ)
    (hf : ∀ x i, (f x).val i = algebraMap (R i) (S i) (x.val i))
    (Q : Ideal (projLimRing R φ)) [Q.IsPrime]
    (b : projLimRing R φ) (hb : f b ∈ Q.map f) : b ∈ Q := by
  obtain ⟨I,hi,hi',hb⟩ := finitePart f Q _ hb
  obtain ⟨n,a,ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hi
  subst I
  rw [Ideal.map_span, ← Set.range_comp] at hb
  obtain ⟨x,hx⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb
  have exist (k : ℕ) : ∃ y : Fin n → projLimRing R φ,
      (∑ l, (a l).val k * (y l).val k) = b.val k := by
    have e : (∑ l, (a l).val k • (x l).val k) = algebraMap (R k) (S k) (b.val k) := by
      have eq := congrArg (fun t : projLimRing S ψ => t.val k) hx
      change (∑ l, x l * (f ∘ a) l : projLimRing S ψ).val k = (f b).val k at eq
      rw [dot] at eq
      simpa only [Function.comp_apply,hf,Algebra.smul_def,mul_comm] using eq
    obtain ⟨z,hz⟩ := reflect (fun (_ : Fin 1) l => (a l).val k)
      (fun _ => b.val k) (fun l => (x l).val k) (fun _ => e)
    choose y hy using fun l => onto hs k (z l)
    change ∀ l, (y l).val k = z l at hy
    exact ⟨y,by simpa only [hy] using hz 0⟩
  obtain ⟨z,hz⟩ := productLift a b b exist exist
  have he : b*b ∈ Q :=
    hi' (Ideal.mem_span_range_iff_exists_fun.mpr ⟨z,by simpa only [mul_comm] using hz⟩)
  exact (‹Q.IsPrime›.mem_or_mem he).elim id id
end Relations

/-- Local membership test at finite height in the complete tower.
Assume a uniform denominator for finite generation of P.
The family of vectors V may be infinite. Finite projections are allowed
to use different finite subfamilies. -/
def H2 : Prop :=
  ∀ (S : ℕ → Type) [∀ i, CommRing (S i)] [∀ i, IsRegularLocalRing (S i)]
    [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
    (ψ : ∀ i, S (i+1) →+* S i), (∀ i, Function.Surjective (ψ i)) →
    ∀ (P : Ideal (projLimRing S ψ)) [P.IsPrime], P.height < ⊤ →
    IsNoetherianRing (Localization.AtPrime P) →
    (∃ d ∉ P, ∃ I : Ideal (projLimRing S ψ), I.FG ∧ I ≤ P ∧ ∀ x ∈ P, d*x ∈ I) →
    ∀ (n : ℕ) (V : Set (Fin n → projLimRing S ψ)) (x : Fin n → projLimRing S ψ),
    (∀ i, ∃ (k : ℕ) (u : Fin k → Fin n → projLimRing S ψ) (y : Fin k → S i),
      (∀ t, u t ∈ V) ∧ ∀ l, (x l).val i = ∑ t, (u t l).val i * y t) →
    ∃ (s : projLimRing S ψ), s ∉ P ∧
      ∃ (k : ℕ) (u : Fin k → Fin n → projLimRing S ψ) (y : Fin k → projLimRing S ψ),
        (∀ t, u t ∈ V) ∧ ∀ l, s * x l = ∑ t, u t l * y t

namespace Relations

lemma localizedFlat {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (P : Ideal B) [P.IsPrime]
    (h : ∀ (n : ℕ) (a : Fin n → A) (x : Fin n → B), (∑ l, f (a l) * x l) = 0 →
      ∃ s ∉ P, ∃ (k : ℕ) (u : Fin n → Fin k → A) (y : Fin k → B),
        (∀ t, (∑ l, a l * u l t) = 0) ∧ ∀ l, s * x l = ∑ t, f (u l t) * y t) :
    ((algebraMap B (Localization.AtPrime P)).comp f).Flat := by
  let C := Localization.AtPrime P
  let g := algebraMap B C
  let : Algebra A C := (g.comp f).toAlgebra
  suffices Module.Flat A C by
    have e := RingHom.flat_algebraMap_iff.mpr this
    rw [RingHom.algebraMap_toAlgebra] at e
    exact e
  apply Module.Flat.of_forall_isTrivialRelation
  intro n a z hz
  simp only [Algebra.smul_def,RingHom.algebraMap_toAlgebra,RingHom.comp_apply] at hz
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples P.primeCompl Finset.univ z
  have hx (l : Fin n) : ∃ b : B, g b = g d.val * z l := by
    obtain ⟨b,hb⟩ := hd l (Finset.mem_univ _)
    exact ⟨b, hb.trans (Algebra.smul_def _ _)⟩
  choose x ex using hx
  have zero : g (∑ l, f (a l) * x l) = 0 := by
    rw [map_sum]
    simp only [map_mul,ex,mul_left_comm (g (f _)) (g d.val),← Finset.mul_sum,hz,mul_zero]
  obtain ⟨e,he⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl C _).mp zero
  have eq : (∑ l, f (a l) * (e.val * x l)) = 0 := by
    simpa only [mul_left_comm (f _) e.val,← Finset.mul_sum] using he
  obtain ⟨s,hs,k,u,y,hu,hy⟩ := h n a (fun l => e.val * x l) eq
  have un : IsUnit (g s * (g e.val * g d.val)) :=
    (IsLocalization.map_units C (⟨s,hs⟩ : P.primeCompl)).mul
      ((IsLocalization.map_units C e).mul (IsLocalization.map_units C d))
  obtain ⟨w,hw⟩ := un.exists_left_inv
  refine ⟨k,u,fun t => w * g (y t),fun l => ?_,hu⟩
  have step := congrArg g (hy l)
  simp only [map_mul,map_sum,ex] at step
  simp only [Algebra.smul_def,RingHom.algebraMap_toAlgebra,RingHom.comp_apply,
    mul_left_comm (g (f _)) w,← Finset.mul_sum]
  rw [← step,← mul_assoc (g e.val),← mul_assoc (g s),← mul_assoc,hw,one_mul]

end Relations

namespace Relations
variable {R S : ℕ → Type} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
  {φ : ∀ i, R (i + 1) →+* R i} {ψ : ∀ i, S (i + 1) →+* S i}
  [∀ i, Algebra (R i) (S i)] [∀ i, Module.Flat (R i) (S i)]
  [∀ i, IsRegularLocalRing (R i)] [∀ i, IsRegularLocalRing (S i)]
  [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]

lemma flatAt (h : H1) (close : H2)
    (hs : ∀ i, Function.Surjective (φ i)) (ht : ∀ i, Function.Surjective (ψ i))
    (f : projLimRing R φ →+* projLimRing S ψ)
    (hf : ∀ x i, (f x).val i = algebraMap (R i) (S i) (x.val i))
    (Q : Ideal (projLimRing R φ)) [Q.IsPrime] (hq : Q.height < ⊤)
    (P : Ideal (projLimRing S ψ)) [P.IsPrime] (hp : P.height < ⊤)
    (heq : Q = P.comap f)
    (hn : IsNoetherianRing (Localization.AtPrime P))
    (hd : (∃ d ∉ P, ∃ I : Ideal (projLimRing S ψ), I.FG ∧ I ≤ P ∧ ∀ x ∈ P, d*x ∈ I)) :
    ((algebraMap (projLimRing S ψ) (Localization.AtPrime P)).comp f).Flat := by
  apply localizedFlat
  intro n a x hx
  let V : Set (Fin n → projLimRing S ψ) :=
    {v | ∃ w : Fin n → projLimRing R φ, (∑ l, a l * w l) = 0 ∧ ∀ l, v l = f (w l)}
  obtain ⟨d,hdQ,hl⟩ := liftRow h hs Q hq n a
  have hdP : f d ∉ P := fun hd => hdQ (heq.symm ▸ (show d ∈ P.comap f from hd))
  let dx (l : Fin n) := f d * x l
  have e (i : ℕ) : ∃ (k : ℕ) (u : Fin k → Fin n → projLimRing S ψ) (y : Fin k → S i),
      (∀ t, u t ∈ V) ∧ ∀ l, (dx l).val i = ∑ t, (u t l).val i * y t := by
    obtain ⟨j,hij,hj⟩ := hl i
    obtain ⟨k,u,y,ey,hu⟩ := descend hs ht f hf hij a x (by
      rw [← dot (fun l => f (a l)) x j,hx];rfl)
    choose z hz ez using fun t => hj (fun l => u l t) (hu t)
    refine ⟨k,fun t l => f (z t l),y,fun t => ⟨z t,hz t,fun _ => rfl⟩,?_⟩
    intro l
    change (f d).val i * (x l).val i = ∑ t, (f (z t l)).val i * y t
    rw [ey,Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by
      simp only [hf,ez,map_mul,Algebra.smul_def,mul_assoc]
  obtain ⟨s,hsp,k,u,y,hu,hy⟩ := close S ψ ht P hp hn hd n V dx e
  choose w hw he using hu
  refine ⟨s*f d,‹P.IsPrime›.mul_notMem hsp hdP,k,fun l t => w t l,y,hw,?_⟩
  intro l
  simpa only [mul_assoc,he,dx] using hy l
end Relations

/-- Zero divisors after successive cuts by nonzerodivisors are covered
by finitely many minimal primes
in the complete tower. -/
def H3 : Prop :=
  ∀ (S : ℕ → Type) [∀ i, CommRing (S i)] [∀ i, IsRegularLocalRing (S i)]
    [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
    (ψ : ∀ i, S (i+1) →+* S i), (∀ i, Function.Surjective (ψ i)) →
    ∀ (n : ℕ) (J : ℕ → Ideal (projLimRing S ψ)), J 0 = ⊥ → J n ≠ ⊤ →
      (∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a * b ∈ J i → b ∈ J i) →
      ∃ U : Finset (Ideal (projLimRing S ψ)),
        (∀ P ∈ U, P ∈ (J n).minimalPrimes) ∧
        ∀ a b, a * b ∈ J n → b ∉ J n → ∃ P ∈ U, a ∈ P

namespace Relations

/-- A regular element raises the lower bound on heights of enclosing
primes, even without Noetherianity. -/
lemma up {A : Type} [CommRing A] (I : Ideal A) {n : ℕ}
    (ht : ∀ P : Ideal A, P.IsPrime → I ≤ P → (n : ℕ∞) ≤ P.height)
    (a : A) (ha : ∀ b, a*b ∈ I → b ∈ I) (P : Ideal A) (hp : P.IsPrime)
    (h : I ⊔ Ideal.span {a} ≤ P) : ((n+1 : ℕ) : ℕ∞) ≤ P.height := by
  obtain ⟨p,hpmin,hle⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans h : I ≤ P)
  have hpp : p.IsPrime := hpmin.1.1
  have hne : p ≠ P := by
    rintro rfl
    have hm : a ∈ p := (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans h)
    obtain ⟨b,hb,e⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hpmin hm
    exact hb (ha b e)
  rw [Nat.cast_add,Nat.cast_one]
  exact (add_le_add_left (ht p hpp hpmin.1.2) 1).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hne))

section Saturation
variable {A B : Type} [CommRing A] [CommRing B]

lemma saturation (f : A →+* B) (Q : Ideal A) [Q.IsPrime] :
    ∃ cl : Ideal B → Ideal B, ∀ I b, b ∈ cl I ↔ ∃ d ∉ Q, f d * b ∈ I := by
  refine ⟨fun I => {
    carrier := {b | ∃ d ∉ Q, f d * b ∈ I}
    zero_mem' := ⟨1,Ideal.IsPrime.one_notMem ‹Q.IsPrime›, by simp⟩
    add_mem' := ?_
    smul_mem' := ?_ },fun I b => Iff.rfl⟩
  · rintro x y ⟨d,hd,hx⟩ ⟨e,he,hy⟩
    refine ⟨d*e,‹Q.IsPrime›.mul_notMem hd he,?_⟩
    rw [map_mul, mul_add, mul_right_comm, mul_assoc _ _ y]
    exact I.add_mem (I.mul_mem_right _ hx) (I.mul_mem_left _ hy)
  · rintro r x ⟨d,hd,hx⟩
    exact ⟨d,hd,by rw [smul_eq_mul,mul_left_comm];exact I.mul_mem_left _ hx⟩

/-- Perturb a chosen element by an element of L to miss a finite
antichain of primes. -/
lemma perturb (U : Finset (Ideal B)) (I L : Ideal B) (x : B)
    (hp : ∀ P ∈ U, P ∈ I.minimalPrimes)
    (hx : ∀ P ∈ U, L ≤ P → x ∉ P) :
    ∃ y ∈ L, ∀ P ∈ U, x + y ∉ P := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨0,L.zero_mem,by simp⟩
  | @insert P U hP ih =>
    obtain ⟨a,ha,h⟩ := ih (fun p h => hp p (Finset.mem_insert_of_mem h))
      (fun p h => hx p (Finset.mem_insert_of_mem h))
    have hm := Finset.mem_insert_self P U
    by_cases h' : x+a ∈ P
    · have nl : ¬ L ≤ P := by
        intro e
        exact hx P hm e (by simpa using P.sub_mem h' (e ha))
      have np : ∀ p ∈ U, ∃ b ∈ p, b ∉ P := by
        intro p hu
        by_contra! le
        have hle : p ≤ P := fun z hz => le z hz
        have e : P ≤ p := (hp P hm).2 (hp p (Finset.mem_insert_of_mem hu)).1 hle
        exact hP ((le_antisymm hle e) ▸ hu)
      obtain ⟨b,hb,hbp⟩ := Set.not_subset.mp nl
      choose! z hz hn using np
      let c := b * ∏ p ∈ U, z p
      have : P.IsPrime := (hp P hm).isPrime
      have hc : c ∉ P := (hp P hm).isPrime.mul_notMem hbp
        (fun hh => by obtain ⟨p,h,he⟩ := Ideal.IsPrime.prod_mem_iff.mp hh; exact hn p h he)
      refine ⟨a+c,L.add_mem ha (L.mul_mem_right _ hb),?_⟩
      intro p hmu hmem
      rw [← add_assoc] at hmem
      rcases Finset.mem_insert.mp hmu with rfl|hu
      · exact hc (by simpa using p.sub_mem hmem h')
      · have : p.IsPrime := (hp p (Finset.mem_insert_of_mem hu)).isPrime
        have e : c ∈ p := p.mul_mem_left _ (Ideal.IsPrime.prod_mem_iff.mpr ⟨p,hu,hz p hu⟩)
        exact h p hu (by simpa using p.sub_mem hmem e)
    · exact ⟨a,ha,fun p hmu => by rcases Finset.mem_insert.mp hmu with rfl|hu; exact h';exact h p hu⟩
end Saturation
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
section
variable {A : Type} [CommRing A]

lemma smul_mk (I : Ideal A) (a b : A) :
    a • Ideal.Quotient.mk I b = Ideal.Quotient.mk I (a*b) := by
  rw [Algebra.smul_def,Ideal.Quotient.algebraMap_eq,map_mul]

lemma cutSeq (I J : Ideal A) (a : A) (he : J = I ⊔ Ideal.span {a})
    (ha : ∀ b, a*b ∈ I → b ∈ I) :
    ∃ f : ModuleCat.of A (A ⧸ I) ⟶ ModuleCat.of A (A ⧸ J),
      ∃ h : (a • 𝟙 _) ≫ f = 0, (ShortComplex.mk (a • 𝟙 _) f h).ShortExact := by
  have inc : I ≤ J := he.symm ▸ le_sup_left
  have aj : a ∈ J := (Ideal.span_singleton_le_iff_mem J).mp (he.symm ▸ le_sup_right)
  let f := ModuleCat.ofHom (Ideal.Quotient.factorₐ A inc).toLinearMap
  have e : (a • 𝟙 _) ≫ f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.factor inc (a • Ideal.Quotient.mk I b) = 0
    rw [smul_mk,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
    exact J.mul_mem_right b aj
  refine ⟨f,e,?_⟩
  refine {exact := ?_,mono_f := ?_,epi_g := ?_}
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk J b = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem,he] at hx
    obtain ⟨c,hc,d,hd,ed⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hd
    refine ⟨Ideal.Quotient.mk I w,?_⟩
    change a • Ideal.Quotient.mk I w = Ideal.Quotient.mk I b
    rw [smul_mk,← ed,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hc,zero_add]
  · rw [ModuleCat.mono_iff_injective]
    intro x y h
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective y
    change a • Ideal.Quotient.mk I b = a • Ideal.Quotient.mk I c at h
    rw [smul_mk,smul_mk,Ideal.Quotient.mk_eq_mk_iff_sub_mem,← mul_sub] at h
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (ha _ h)
  · rw [ModuleCat.epi_iff_surjective]
    exact Ideal.Quotient.factor_surjective inc
end
section
variable {A : Type} [CommRing A]

/-!
We use the Ext argument from Mathlib.RingTheory.Depth.Rees without the
Noetherian hypothesis. All regularity and annihilation data are explicit.
-/
lemma extStep (I J : Ideal A) (a : A) (he : J = I ⊔ Ideal.span {a})
    (ha : ∀ b, a*b ∈ I → b ∈ I) (N : ModuleCat.{0} A)
    (han : a ∈ Module.annihilator A N) (n : ℕ)
    (h : ∀ i < n, Subsingleton (Ext N (ModuleCat.of A (A ⧸ J)) i)) :
    ∀ i < n+1, Subsingleton (Ext N (ModuleCat.of A (A ⧸ I)) i) := by
  obtain ⟨f,e,hs⟩ := cutSeq I J a he ha
  let M := ModuleCat.of A (A ⧸ I)
  rintro (_|i) hi
  · have : Subsingleton (N →ₗ[A] M) := by
      refine ⟨fun g l => LinearMap.ext fun v => ?_⟩
      have hi' : Function.Injective (fun z : M => a • z) :=
        (ModuleCat.mono_iff_injective _).mp hs.mono_f
      apply hi'
      change a • g v = a • l v
      rw [← g.map_smul,← l.map_smul,Module.mem_annihilator.mp han v,map_zero,map_zero]
    exact (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton
  let g := AddCommGrpCat.ofHom ((Ext.mk₀ (a • 𝟙 M)).postcomp N (add_zero (i+1)))
  have : Mono g := by
    apply (Ext.covariant_sequence_exact₁' N hs i (i+1) rfl).mono_g
    exact (AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h i (by omega))).eq_zero_of_src _
  have hg : g = 0 := Ext.postcomp_smul_id_eq_zero_of_mem_annihilator han (i+1)
  exact AddCommGrpCat.subsingleton_of_isZero (IsZero.of_mono_eq_zero _ hg)

lemma extLower (I J : Ideal A) (a : A) (he : J = I ⊔ Ideal.span {a})
    (ha : ∀ b, a*b ∈ I → b ∈ I) (N : ModuleCat.{0} A)
    (i : ℕ) (h₁ : Subsingleton (Ext N (ModuleCat.of A (A ⧸ I)) i))
    (h₂ : Subsingleton (Ext N (ModuleCat.of A (A ⧸ I)) (i+1))) :
    Subsingleton (Ext N (ModuleCat.of A (A ⧸ J)) i) := by
  obtain ⟨f,e,hs⟩ := cutSeq I J a he ha
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Ext.covariant_sequence_exact₃' N hs i (i+1) rfl)
    ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr h₁).eq_zero_of_src _)
    ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr h₂).eq_zero_of_tgt _)
end
section
variable {A : Type} [CommRing A]

/-- An element surviving at a minimal prime, killed modulo J by any
specified finite subideal of that prime. -/
lemma finiteSocle (J P : Ideal A) (hp : P ∈ J.minimalPrimes)
    (I : Ideal A) (hf : I.FG) (hIP : I ≤ P) :
    ∃ z ∉ J, ∀ a ∈ I, a*z ∈ J := by
  classical
  have hP := hp.isPrime
  obtain ⟨cl,hcl⟩ := saturation (RingHom.id A) P
  have e (x : A) : x ∈ cl J ↔ ∃ d ∉ P, d*x ∈ J := hcl J x
  have sub : J ≤ cl J := fun x hx => (e x).mpr ⟨1,hP.one_notMem,by simpa using hx⟩
  have hstep (w : A) (hw : w ∉ cl J) (x : A) (hx : x ∈ P) :
      ∃ b : A, b*w ∉ cl J ∧ x*(b*w) ∈ J := by
    let L := (cl J).colon (Ideal.span {w})
    have hL (r : A) : r ∈ L ↔ r*w ∈ cl J := Ideal.mem_colon_span_singleton
    have hle : J ≤ L := fun r hr => (hL r).mpr (sub (J.mul_mem_right w hr))
    have hLP : L ≤ P := by
      intro r hr
      by_contra h
      obtain ⟨d,hd,he⟩ := (e _).mp ((hL r).mp hr)
      exact hw ((e _).mpr ⟨d*r,hP.mul_notMem hd h,by rwa [mul_assoc]⟩)
    have hm : P ∈ L.minimalPrimes :=
      ⟨⟨hP,hLP⟩,fun Q hQ hQP => hp.2 ⟨hQ.1,hle.trans hQ.2⟩ hQP⟩
    obtain ⟨y,hy,hy'⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hm hx
    obtain ⟨d,hd,he⟩ := (e _).mp ((hL _).mp hy')
    refine ⟨d*y,?_,by convert he using 1;ring⟩
    intro hn
    obtain ⟨u,hu,he⟩ := (e _).mp hn
    exact hy ((hL y).mpr ((e _).mpr ⟨u*d,hP.mul_notMem hu hd,by simpa [mul_assoc] using he⟩))
  have aux (s : Finset A) (hs : ∀ x ∈ s, x ∈ P) :
      ∃ z ∉ cl J, ∀ x ∈ s, x*z ∈ J := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1,?_,by simp⟩
      intro h
      obtain ⟨d,hd,hd'⟩ := (e _).mp h
      exact hd (hp.le (by simpa using hd'))
    | @insert x s _ ih =>
      obtain ⟨w,hw,hw'⟩ := ih (fun a ha => hs a (Finset.mem_insert_of_mem ha))
      obtain ⟨b,hb,hb'⟩ := hstep w hw x (hs x (Finset.mem_insert_self _ _))
      refine ⟨b*w,hb,fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl|h
      · exact hb'
      · rw [mul_left_comm]
        exact J.mul_mem_left _ (hw' a h)
  obtain ⟨s,hs⟩ := hf
  subst I
  obtain ⟨z,hz,hz'⟩ := aux s (fun a ha => hIP (Ideal.subset_span ha))
  have inc : Ideal.span (s : Set A) ≤ J.colon (Ideal.span {z}) :=
    Ideal.span_le.mpr fun a ha => Ideal.mem_colon_span_singleton.mpr (hz' a ha)
  exact ⟨z,fun h => hz (sub h),fun a ha => Ideal.mem_colon_span_singleton.mp (inc ha)⟩

lemma noHom (J I : Ideal A)
    (h : Subsingleton (Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A (A ⧸ J)) 0))
    (z : A) (hz : ∀ x ∈ I, x*z ∈ J) : z ∈ J := by
  have hh : Subsingleton (ModuleCat.of A (A ⧸ I) ⟶ ModuleCat.of A (A ⧸ J)) :=
    Ext.addEquiv₀.subsingleton_congr.mp h
  have : Subsingleton ((A ⧸ I) →ₗ[A] (A ⧸ J)) := ModuleCat.homAddEquiv.subsingleton_congr.mp hh
  let v := LinearMap.toSpanSingleton A (A ⧸ J) (Ideal.Quotient.mk J z)
  have hv : I ≤ v.ker := by
    intro a ha
    rw [LinearMap.mem_ker,LinearMap.toSpanSingleton_apply,smul_mk,Ideal.Quotient.eq_zero_iff_mem]
    exact hz a ha
  have eq : I.liftQ v hv = 0 := Subsingleton.elim _ _
  have he := LinearMap.congr_fun eq (Submodule.Quotient.mk (1 : A))
  rw [Submodule.liftQ_apply,LinearMap.toSpanSingleton_apply,one_smul,LinearMap.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem] at he
  exact he
end
section
variable {A : Type} [CommRing A]

lemma extVanish (n : ℕ) (K : ℕ → Ideal A)
    (steps : ∀ i < n, ∃ a, K (i+1) = K i ⊔ Ideal.span {a} ∧ ∀ b, a*b ∈ K i → b ∈ K i) :
    ∀ i < n, Subsingleton (Ext (ModuleCat.of A (A ⧸ K n)) (ModuleCat.of A (A ⧸ K 0)) i) := by
  let N := ModuleCat.of A (A ⧸ K n)
  have inc {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n) : K k ≤ K m := by
    induction m, hkm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      obtain ⟨a,ha,_⟩ := steps m hm
      rw [ha]
      exact (ih (by omega)).trans le_sup_left
  have go (m : ℕ) (hm : m ≤ n) :
      ∀ i < n-m, Subsingleton (Ext N (ModuleCat.of A (A ⧸ K m)) i) := by
    induction hm using Nat.decreasingInduction with
    | self => simp
    | of_succ m hm ih =>
      obtain ⟨a,ha,h⟩ := steps m hm
      have am : a ∈ K n := inc hm le_rfl
        ((Ideal.span_singleton_le_iff_mem (K (m+1))).mp (by rw [ha];exact le_sup_right))
      have ann : a ∈ Module.annihilator A N := by
        rw [Module.mem_annihilator]
        intro x
        obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [smul_mk,Ideal.Quotient.eq_zero_iff_mem]
        exact (K n).mul_mem_right _ am
      rw [show n-m = n-(m+1)+1 by omega]
      exact extStep _ _ a ha h N ann _ ih
  exact fun i hi => go 0 (Nat.zero_le _) i (by omega)

lemma lengthBound (n : ℕ) (J : ℕ → Ideal A) (hJ : J 0 = ⊥)
    (sJ : ∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧ ∀ b, a*b ∈ J i → b ∈ J i)
    (P : Ideal A) (hp : P ∈ (J n).minimalPrimes)
    (K : ℕ → Ideal A) (hK : K 0 = ⊥) (hkp : K (n+1) ≤ P)
    (sK : ∀ i < n+1, ∃ a, K (i+1) = K i ⊔ Ideal.span {a} ∧ ∀ b, a*b ∈ K i → b ∈ K i) :
    False := by
  let N := ModuleCat.of A (A ⧸ K (n+1))
  have fg (i : ℕ) (hi : i ≤ n+1) : (K i).FG := by
    induction i with
    | zero => rw [hK];exact Submodule.fg_bot
    | succ i ih =>
      obtain ⟨a,e,_⟩ := sK i hi
      rw [e]
      exact Submodule.FG.sup (ih (by omega)) (Submodule.fg_span_singleton _)
  have go (m : ℕ) (hm : m ≤ n) :
      ∀ i < n+1-m, Subsingleton (Ext N (ModuleCat.of A (A ⧸ J m)) i) := by
    induction m with
    | zero =>
      rw [hJ,← hK,Nat.sub_zero]
      exact extVanish _ K sK
    | succ m ih =>
      obtain ⟨a,ha,h⟩ := sJ m hm
      intro i hi
      exact extLower _ _ a ha h N i (ih (by omega) i (by omega))
        (ih (by omega) (i+1) (by omega))
  obtain ⟨z,hz,hd⟩ := finiteSocle _ _ hp _ (fg _ le_rfl) hkp
  exact hz (noHom _ _ (go n le_rfl 0 (by omega)) z hd)
end
section
variable {A : Type} [CommRing A]

lemma belowPrime (P : Ideal A) [P.IsPrime] (n : ℕ) (h : (n : ℕ∞) < P.height) :
    ∃ p : Ideal A, p.IsPrime ∧ p < P ∧ (n : ℕ∞) ≤ p.height := by
  let u : PrimeSpectrum A := ⟨P,inferInstance⟩
  have hh : ¬ Order.height u ≤ (n : ℕ∞) := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    exact h.not_ge
  rw [Order.height_le_coe_iff] at hh
  push Not at hh
  obtain ⟨p,hp,hpn⟩ := hh
  refine ⟨p.asIdeal,p.isPrime,hp,?_⟩
  rwa [PrimeSpectrum.height_eq_orderHeight]

/-- A finite cover by minimal primes for the zero divisors after each
regular cut suffices for a sharp height theorem at all such cuts. -/
theorem heightBound
    (cover : ∀ (n : ℕ) (J : ℕ → Ideal A), J 0 = ⊥ → J n ≠ ⊤ →
      (∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a*b ∈ J i → b ∈ J i) →
      ∃ U : Finset (Ideal A), (∀ P ∈ U, P ∈ (J n).minimalPrimes) ∧
        ∀ a b, a*b ∈ J n → b ∉ J n → ∃ P ∈ U, a ∈ P)
    (n : ℕ) (J : ℕ → Ideal A) (hJ : J 0 = ⊥)
    (sJ : ∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧ ∀ b, a*b ∈ J i → b ∈ J i)
    (P : Ideal A) (hp : P ∈ (J n).minimalPrimes) : P.height ≤ n := by
  classical
  have build (s : ℕ) (p : Ideal A) (h : p.IsPrime) (hs : (s : ℕ∞) ≤ p.height) :
      ∃ K : ℕ → Ideal A, K 0 = ⊥ ∧ K s ≤ p ∧
        ∀ i < s, ∃ a, K (i+1) = K i ⊔ Ideal.span {a} ∧ ∀ b, a*b ∈ K i → b ∈ K i := by
    induction s generalizing p with
    | zero => exact ⟨fun _ => ⊥,rfl,bot_le,by simp⟩
    | succ s ih =>
      obtain ⟨q,hq,hqp,hqs⟩ := belowPrime p s
        (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self s) hs)
      obtain ⟨K,h0,hK,hstep⟩ := ih q hq hqs
      obtain ⟨U,hU,hcov⟩ := cover s K h0 (ne_top_of_le_ne_top hq.ne_top hK) hstep
      have hex : ∃ a ∈ p, ∀ Q ∈ U, a ∉ Q := by
        by_contra! hm
        obtain ⟨Q,hQ,hle⟩ := (Ideal.subset_union_prime (I := p) (s := U)
          (f := fun Q => Q) ⊥ ⊥ (fun Q hQ _ _ => (hU Q hQ).isPrime)).mp (by
            intro x hx
            obtain ⟨Q,hQ,e⟩ := hm x hx
            exact Set.mem_iUnion.mpr ⟨Q,Set.mem_iUnion.mpr ⟨hQ,e⟩⟩)
        exact hqp.not_ge (hle.trans ((hU Q hQ).2 ⟨hq,hK⟩ (hqp.le.trans hle)))
      obtain ⟨a,ha,avoid⟩ := hex
      have reg (b : A) (hb : a*b ∈ K s) : b ∈ K s := by
        by_contra he
        obtain ⟨Q,hQ,hm⟩ := hcov _ _ hb he
        exact avoid Q hQ hm
      let L := K s ⊔ Ideal.span {a}
      let K' (i : ℕ) := if i ≤ s then K i else L
      have hl : L ≤ p := sup_le (hK.trans hqp.le) ((Ideal.span_singleton_le_iff_mem _).mpr ha)
      refine ⟨K',by simp [K',h0],by simpa [K'] using hl,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
      · simpa [K',if_pos (Nat.le_of_lt h'),if_pos (show i+1 ≤ s from h')] using hstep i h'
      · exact ⟨a,by simp [K',L],by simpa [K'] using reg⟩
  by_contra! h
  have := hp.isPrime
  obtain ⟨p,hp',hle,hn⟩ := belowPrime P n h
  have hh : ((n+1 : ℕ) : ℕ∞) ≤ P.height := by
    rw [Nat.cast_succ]
    exact (add_le_add_left hn 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hle)
  obtain ⟨K,hK,hkp,sK⟩ := build (n+1) P hp.isPrime hh
  exact lengthBound n J hJ sJ P hp K hK hkp sK
end
section
variable {A : Type} [CommRing A]

/-- Single out one component by prime avoidance, then clear one
denominator there. The same denominator works for all elements of P. -/
lemma clearComponent (J P : Ideal A) [P.IsPrime]
    (hl : ∀ x ∈ P, ∃ d ∉ P, d*x ∈ J)
    (U : Finset (Ideal A)) (hu : ∀ p ∈ U, p.IsPrime ∧ (P ≤ p → P = p))
    (hc : ∀ a b, a*b ∈ J → b ∉ J → ∃ p ∈ U, a ∈ p) :
    ∃ d ∉ P, ∀ x ∈ P, d*x ∈ J := by
  classical
  have hex : ∃ y ∈ P, ∀ p ∈ U, P ≠ p → y ∉ p := by
    by_contra! h
    obtain ⟨p,hp,le⟩ := (Ideal.subset_union_prime (I := P)
      (s := U.filter (fun p => P ≠ p)) (f := fun p => p) ⊥ ⊥
      (fun p hp _ _ => (hu _ (Finset.mem_filter.mp hp).1).1)).mp (by
        intro y hy
        obtain ⟨p,hp,hn,hm⟩ := h y hy
        exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hp,hn⟩,hm⟩⟩)
    exact (Finset.mem_filter.mp hp).2 ((hu p (Finset.mem_filter.mp hp).1).2 le)
  obtain ⟨y,hy,hy'⟩ := hex
  obtain ⟨d,hd,hd'⟩ := hl y hy
  refine ⟨d,hd,fun x hx => ?_⟩
  obtain ⟨e,he,he'⟩ := hl x hx
  by_contra hn
  let I := J.colon (Ideal.span {d*x})
  have hyI : y ∈ I := Ideal.mem_colon_span_singleton.mpr (by
    rw [← mul_assoc,mul_comm y d];exact J.mul_mem_right _ hd')
  have heI : e ∈ I := Ideal.mem_colon_span_singleton.mpr (by
    rw [mul_left_comm];exact J.mul_mem_left _ he')
  obtain ⟨p,hp,le⟩ := (Ideal.subset_union_prime (I := I) (s := U) (f := fun p => p)
    ⊥ ⊥ (fun p hp _ _ => (hu p hp).1)).mp (by
      intro a ha
      obtain ⟨p,hp,hap⟩ := hc _ _ (Ideal.mem_colon_span_singleton.mp ha) hn
      exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hp,hap⟩⟩)
  by_cases h : P = p
  · exact he (h.symm ▸ le heI)
  exact hy' p hp h (le hyI)

lemma clearAt (J P : Ideal A) [P.IsPrime]
    (h : maximalIdeal (Localization.AtPrime P) ≤ J.map (algebraMap A (Localization.AtPrime P))) :
    ∀ x ∈ P, ∃ d ∉ P, d*x ∈ J := by
  intro x hx
  let S := Localization.AtPrime P
  have hm := h ((IsLocalization.AtPrime.to_map_mem_maximal_iff S P x).mpr hx)
  obtain ⟨⟨⟨y,hy⟩,s⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl S).mp hm
  have hd : algebraMap A S (s.val*x) = algebraMap A S y := by
    rw [map_mul,mul_comm];exact he
  obtain ⟨t,ht⟩ := (IsLocalization.eq_iff_exists P.primeCompl S).mp hd
  refine ⟨t.val*s.val,‹P.IsPrime›.mul_notMem t.property s.property,?_⟩
  change t.val * (s.val * x) = t.val*y at ht
  rw [mul_assoc,ht]
  exact J.mul_mem_left _ hy
end
section
variable {A : Type} [CommRing A]
lemma buildCuts
    (cover : ∀ (n : ℕ) (J : ℕ → Ideal A), J 0 = ⊥ → J n ≠ ⊤ →
      (∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a*b ∈ J i → b ∈ J i) →
      ∃ U : Finset (Ideal A), (∀ P ∈ U, P ∈ (J n).minimalPrimes) ∧
        ∀ a b, a*b ∈ J n → b ∉ J n → ∃ P ∈ U, a ∈ P)
    (P : Ideal A) [P.IsPrime] (s : Finset (Localization.AtPrime P))
    (hs : ∀ y ∈ s, y ∈ maximalIdeal (Localization.AtPrime P))
    (ht : (s.card : ℕ∞) ≤ P.height) :
    ∃ J : ℕ → Ideal A, J 0 = ⊥ ∧ J s.card ≤ P ∧ (J s.card).FG ∧
      (∀ i < s.card, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a*b ∈ J i → b ∈ J i) ∧
      ∀ y ∈ s, y ∈ (J s.card).map (algebraMap A (Localization.AtPrime P)) ⊔
        maximalIdeal (Localization.AtPrime P) * maximalIdeal (Localization.AtPrime P) := by
  classical
  let S := Localization.AtPrime P
  let m := maximalIdeal S
  let f := algebraMap A S
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⊥,rfl,bot_le,Submodule.fg_bot,by simp,by simp⟩
  | @insert y s hy ih =>
    rw [Finset.card_insert_of_notMem hy] at ht ⊢
    have hh : (s.card : ℕ∞) < P.height :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self s.card) ht
    obtain ⟨J,h0,hP,fg,steps,hgen⟩ := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz)) hh.le
    obtain ⟨⟨x,u⟩,hu⟩ := IsLocalization.surj P.primeCompl y
    change y * f u.val = f x at hu
    have hx : x ∈ P := (IsLocalization.AtPrime.to_map_mem_maximal_iff S P x).mp (by
      change f x ∈ m
      rw [← hu]
      exact m.mul_mem_right _ (hs y (Finset.mem_insert_self y s)))
    obtain ⟨U,hU,hcov⟩ := cover s.card J h0 (ne_top_of_le_ne_top ‹P.IsPrime›.ne_top hP) steps
    obtain ⟨a,ha,avoid⟩ := perturb U (J s.card) (P*P) x hU (by
      intro p hp le _
      have hg : P ≤ p := ((hU p hp).isPrime.mul_le.mp le).elim id id
      exact hh.not_ge ((Ideal.height_mono hg).trans
        (heightBound cover _ J h0 steps p (hU p hp))))
    have hreg (b : A) (hb : (x+a)*b ∈ J s.card) : b ∈ J s.card := by
      by_contra he
      obtain ⟨Q,hQ,hm⟩ := hcov _ _ hb he
      exact avoid Q hQ hm
    let L := J s.card ⊔ Ideal.span {x+a}
    let K (i : ℕ) := if i ≤ s.card then J i else L
    have hl : L ≤ P := sup_le hP ((Ideal.span_singleton_le_iff_mem _).mpr
      (P.add_mem hx (Ideal.mul_le_left ha)))
    have hfg : L.FG := Submodule.FG.sup fg (Submodule.fg_span_singleton _)
    refine ⟨K,by simp [K,h0],by simpa [K] using hl,by simpa [K] using hfg,?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
      · simpa [K,if_pos (Nat.le_of_lt h'),if_pos (show i+1 ≤ s.card from h')] using steps i h'
      · subst i
        exact ⟨x+a,by simp [K,L],by simpa [K] using hreg⟩
    intro z hz
    rw [show K (s.card+1) = L by simp [K]]
    rcases Finset.mem_insert.mp hz with rfl|hz'
    · apply (Ideal.unit_mul_mem_iff_mem _
        ((IsLocalization.AtPrime.isUnit_to_map_iff S P u.val).mpr u.property)).mp
      change f u.val * z ∈ L.map f ⊔ m*m
      rw [mul_comm (f u.val) z,hu]
      have hm := Ideal.mem_map_of_mem (algebraMap A S) ha
      rw [Ideal.map_mul,IsLocalization.AtPrime.map_eq_maximalIdeal] at hm
      have hl' : f (x+a) ∈ L.map f := Ideal.mem_map_of_mem f
        (show x+a ∈ L from (show Ideal.span {x+a} ≤ L from le_sup_right) (Ideal.subset_span (Set.mem_singleton _)))
      rw [map_add] at hl'
      have hsub : f x + f a - f a ∈ L.map f ⊔ m*m :=
        Ideal.sub_mem _ ((show L.map f ≤ L.map f ⊔ m*m from le_sup_left) hl')
          ((show m*m ≤ L.map f ⊔ m*m from le_sup_right) hm)
      rwa [add_sub_cancel_right] at hsub
    · have hle : (J s.card).map f ⊔ m*m ≤ L.map f ⊔ m*m :=
        sup_le_sup (Ideal.map_mono (show J s.card ≤ L from le_sup_left)) le_rfl
      exact hle (hgen z hz')
end
section
variable {A : Type} [CommRing A]

/-- At a regular localization the finite minimal prime covers give a
single denominator clearing the whole prime into a finite subideal. -/
theorem weakFromRegular
    (cover : ∀ (n : ℕ) (J : ℕ → Ideal A), J 0 = ⊥ → J n ≠ ⊤ →
      (∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a*b ∈ J i → b ∈ J i) →
      ∃ U : Finset (Ideal A), (∀ P ∈ U, P ∈ (J n).minimalPrimes) ∧
        ∀ a b, a*b ∈ J n → b ∉ J n → ∃ P ∈ U, a ∈ P)
    (P : Ideal A) [P.IsPrime] [IsRegularLocalRing (Localization.AtPrime P)] :
    ∃ d ∉ P, ∃ I : Ideal A, I.FG ∧ I ≤ P ∧ ∀ x ∈ P, d*x ∈ I := by
  classical
  let S := Localization.AtPrime P
  let m := maximalIdeal S
  let f := algebraMap A S
  have fg : m.FG := IsNoetherian.noetherian m
  obtain ⟨s,hcard,hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank fg
  have hs : (s.card : ℕ∞) = P.height := by
    have he := IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P S] at he
    rw [hcard]
    exact_mod_cast he
  have hm : ∀ y ∈ s, y ∈ m := by
    intro y hy
    exact (show Submodule.span S (s : Set S) ≤ m from hspan.le) (Submodule.subset_span hy)
  obtain ⟨J,h0,hp,hfg,steps,hgen⟩ := buildCuts cover P s hm hs.le
  have hloc : m ≤ (J s.card).map f := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := m) fg
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    rw [Ideal.smul_eq_mul]
    exact hspan.ge.trans (Submodule.span_le.mpr (fun y hy => hgen y hy))
  obtain ⟨U,hU,hcov⟩ := cover s.card J h0 (ne_top_of_le_ne_top ‹P.IsPrime›.ne_top hp) steps
  obtain ⟨d,hd,hd'⟩ := clearComponent _ P (clearAt _ P hloc) U (by
    intro p h
    refine ⟨(hU p h).isPrime,fun hle => ?_⟩
    by_contra hne
    have := (hU p h).isPrime
    have hh := (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hne)).trans
      (heightBound cover _ J h0 steps p (hU p h))
    rw [← hs] at hh
    exact (show (s.card : ℕ∞) < (s.card : ℕ∞) + 1 by
      exact_mod_cast Nat.lt_succ_self s.card).not_ge hh) hcov
  exact ⟨d,hd,J s.card,hfg,hp,hd'⟩

theorem improveCover
    (cover : ∀ (n : ℕ) (J : ℕ → Ideal A), J 0 = ⊥ → J n ≠ ⊤ →
      (∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a*b ∈ J i → b ∈ J i) →
      ∃ U : Finset (Ideal A), (∀ P ∈ U, P ∈ (J n).minimalPrimes) ∧
        ∀ a b, a*b ∈ J n → b ∉ J n → ∃ P ∈ U, a ∈ P)
    (reg : ∀ (P : Ideal A) [P.IsPrime], P.height < ⊤ →
      IsRegularLocalRing (Localization.AtPrime P)) :
    ∀ (n : ℕ) (J : ℕ → Ideal A), J 0 = ⊥ → J n ≠ ⊤ →
      (∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a*b ∈ J i → b ∈ J i) →
      ∃ U : Finset (Ideal A), (∀ P ∈ U, P ∈ (J n).minimalPrimes ∧
          (∃ d ∉ P, ∃ I : Ideal A, I.FG ∧ I ≤ P ∧ ∀ x ∈ P, d*x ∈ I)) ∧
        ∀ a b, a*b ∈ J n → b ∉ J n → ∃ P ∈ U, a ∈ P := by
  intro n J h0 hn steps
  obtain ⟨U,hU,hcov⟩ := cover n J h0 hn steps
  refine ⟨U,fun P hp => ⟨hU P hp,?_⟩,hcov⟩
  have := (hU P hp).isPrime
  have := reg P (lt_of_le_of_lt (heightBound cover n J h0 steps P (hU P hp)) (by simp))
  exact weakFromRegular cover P
end

/-- Lift a finite-height prime exactly. At each cut perturb an element
by one in the saturation of the previous ideal. This allows us to avoid
components lost under localization without assuming global contraction. -/
lemma liftExact {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Q : Ideal A) [Q.IsPrime] (hq : Q.height < ⊤)
    (contract : ∀ x, f x ∈ Q.map f → x ∈ Q)
    (cover : ∀ (n : ℕ) (J : ℕ → Ideal B), J 0 = ⊥ → J n ≠ ⊤ →
      (∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a*b ∈ J i → b ∈ J i) →
      ∃ U : Finset (Ideal B), (∀ P ∈ U, P ∈ (J n).minimalPrimes ∧
          (∃ d ∉ P, ∃ I : Ideal B, I.FG ∧ I ≤ P ∧ ∀ x ∈ P, d*x ∈ I)) ∧
        ∀ a b, a*b ∈ J n → b ∉ J n → ∃ P ∈ U, a ∈ P) :
    ∃ P : Ideal B, P.IsPrime ∧ P.height < ⊤ ∧
      (∃ d ∉ P, ∃ I : Ideal B, I.FG ∧ I ≤ P ∧ ∀ x ∈ P, d*x ∈ I) ∧ Q = P.comap f := by
  classical
  by_contra! miss
  obtain ⟨cl,hcl⟩ := saturation f Q
  have sub (I : Ideal B) : I ≤ cl I := by
    intro b hb
    exact (hcl I b).mpr ⟨1,‹Q.IsPrime›.one_notMem,by simpa using hb⟩
  have cancel (I : Ideal B) (d : A) (hd : d ∉ Q) (b : B)
      (hb : f d * b ∈ cl I) : b ∈ cl I := by
    obtain ⟨e,he,he'⟩ := (hcl _ _).mp hb
    exact (hcl I b).mpr ⟨e*d,‹Q.IsPrime›.mul_notMem he hd,by rw [map_mul,mul_assoc]; exact he'⟩
  have close {I L : Ideal B} (h : I ≤ cl L) : cl I ≤ cl L := by
    intro b hb
    obtain ⟨d,hd,hm⟩ := (hcl _ _).mp hb
    exact cancel L d hd _ (h hm)
  have bound : (cl (Q.map f)).comap f ≤ Q := by
    intro x hx
    obtain ⟨d,hd,hm⟩ := (hcl _ (f x)).mp hx
    rw [← map_mul] at hm
    exact (‹Q.IsPrime›.mem_or_mem (contract _ hm)).resolve_left hd
  have build (n : ℕ) : ∃ J : ℕ → Ideal B,
      (∀ P : Ideal A, P.IsPrime → (cl (J n)).comap f ≤ P → (n : ℕ∞) ≤ P.height) ∧
      J n ≤ cl (Q.map f) ∧ J 0 = ⊥ ∧
      ∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧ ∀ b, a*b ∈ J i → b ∈ J i := by
    induction n with
    | zero => exact ⟨fun _ => ⊥,by simp,bot_le,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨J,ht,hJ,h0,hsteps⟩ := ih
      have hn : J n ≠ ⊤ := by
        intro e
        have hh : (1 : A) ∈ (cl (Q.map f)).comap f := hJ (e.symm ▸ (show f 1 ∈ ⊤ from trivial))
        exact ‹Q.IsPrime›.one_notMem (bound hh)
      obtain ⟨U,hu,hcov⟩ := cover n J h0 hn hsteps
      let V := U.filter fun P => cl (J n) ≤ P
      have hex : ∃ x ∈ Q, ∀ P ∈ V, f x ∉ P := by
        by_contra! ha
        obtain ⟨P,hp,hqP⟩ := (Ideal.subset_union_prime (I := Q) (s := V)
          (f := fun P => P.comap f) ⊥ ⊥ (fun P hp _ _ => by
            have := (hu P (Finset.mem_filter.mp hp).1).1.isPrime
            exact Ideal.comap_isPrime _ _)).mp (by
              intro x hx
              obtain ⟨P,hp,he⟩ := ha x hx
              exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨hp,he⟩⟩)
        obtain ⟨hPU,hle⟩ := Finset.mem_filter.mp hp
        obtain ⟨hmin,hd⟩ := hu P hPU
        have hfin : P.height < ⊤ := by
          refine lt_of_le_of_lt (heightBound ?_ n J h0 hsteps P hmin) (by simp)
          intro s K hK hne hreg
          obtain ⟨V,hV,hv⟩ := cover s K hK hne hreg
          exact ⟨V,fun p hp => (hV p hp).1,hv⟩
        have hm : P ∈ (cl (J n)).minimalPrimes :=
          ⟨⟨hmin.isPrime,hle⟩,fun L hL hLP => hmin.2 ⟨hL.1,(sub _).trans hL.2⟩ hLP⟩
        refine miss P hmin.isPrime hfin hd (le_antisymm hqP ?_)
        intro x hx
        by_contra hc
        obtain ⟨b,hb,hxb⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hm
          (show f x ∈ P from hx)
        exact hb (cancel _ x hc b hxb)
      obtain ⟨x,hx,havoid⟩ := hex
      obtain ⟨a,ha,ha'⟩ := perturb U (J n) (cl (J n)) (f x) (fun P hp => (hu P hp).1)
        (fun P hp hl => havoid P (Finset.mem_filter.mpr ⟨hp,hl⟩))
      have reg (b : B) (hb : (f x + a)*b ∈ J n) : b ∈ J n := by
        by_contra h
        obtain ⟨P,hp,e⟩ := hcov _ _ hb h
        exact ha' P hp e
      have reg' (b : A) (hb : x*b ∈ (cl (J n)).comap f) : b ∈ (cl (J n)).comap f := by
        rw [Ideal.mem_comap,map_mul] at hb
        have hm : (f x + a) * f b ∈ cl (J n) := by
          rw [add_mul];exact (cl (J n)).add_mem hb ((cl (J n)).mul_mem_right _ ha)
        obtain ⟨d,hd,hb'⟩ := (hcl _ _).mp hm
        rw [mul_left_comm] at hb'
        exact (hcl _ _).mpr ⟨d,hd,reg _ hb'⟩
      let L := J n ⊔ Ideal.span {f x + a}
      have step : cl (J n) ≤ cl L := close (le_sup_left.trans (sub L))
      have inc : L ≤ cl (Q.map f) := sup_le hJ ((Ideal.span_singleton_le_iff_mem _).mpr
        ((cl (Q.map f)).add_mem (sub _ (Ideal.mem_map_of_mem f hx)) (close hJ ha)))
      have lift : (cl (J n)).comap f ⊔ Ideal.span {x} ≤ (cl L).comap f := by
        refine sup_le (Ideal.comap_mono step) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
        have hm : f x + a ∈ cl L := sub L ((show Ideal.span {f x + a} ≤ L from le_sup_right) (Ideal.subset_span (Set.mem_singleton _)))
        exact show f x ∈ cl L by simpa using (cl L).sub_mem hm (step ha)
      let J' (i : ℕ) := if i ≤ n then J i else L
      refine ⟨J',?_,by simpa [J'] using inc,by simp [J',h0],?_⟩
      · intro P hp hP
        have hL : (cl L).comap f ≤ P := by simpa [J'] using hP
        exact up _ ht x reg' P hp (lift.trans hL)
      intro i h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h'|rfl
      · simpa [J',if_pos (Nat.le_of_lt h'),if_pos (show i+1 ≤ n from h')] using hsteps i h'
      · exact ⟨f x + a,by simp [J',L],by simpa [J'] using reg⟩
  obtain ⟨n,hn⟩ := ENat.exists_nat_gt hq.ne
  obtain ⟨J,ht,hJ,_⟩ := build n
  exact hn.not_ge (ht Q inferInstance ((Ideal.comap_mono (close hJ)).trans bound))
end Relations

namespace Relations

lemma pullRegular {A C : Type} [CommRing A] [CommRing C] [IsRegularLocalRing C]
    (g : A →+* C) (flat : g.Flat)
    (Q : Ideal A) [Q.IsPrime] (hq : Q ≤ (maximalIdeal C).comap g) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  let : Algebra A C := g.toAlgebra
  have : Module.Flat A C :=
    RingHom.flat_algebraMap_iff.mp (by rw [RingHom.algebraMap_toAlgebra];exact flat)
  have : Algebra.HasGoingDown A C := Algebra.HasGoingDown.of_flat
  let m := maximalIdeal C
  have : m.LiesOver (m.under A) := ⟨rfl⟩
  have hmq : Q ≤ m.under A := hq
  obtain ⟨p,_,hp,hpQ⟩ := Ideal.exists_ideal_le_liesOver_of_le m hmq
  have eq : Q = p.comap g := Ideal.over_def p Q
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    AuslanderBuchsbaum.isRegularLocalRing_localization_atPrime p
  let : Algebra (Localization.AtPrime Q) (Localization.AtPrime p) :=
    (Localization.localRingHom Q p g eq).toAlgebra
  have : IsLocalHom (algebraMap (Localization.AtPrime Q) (Localization.AtPrime p)) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Localization.isLocalHom_localRingHom Q p g eq
  have : Module.Flat (Localization.AtPrime Q) (Localization.AtPrime p) :=
    RingHom.flat_algebraMap_iff.mp (by
      rw [RingHom.algebraMap_toAlgebra]
      exact flat.localRingHom p Q eq)
  exact isRegularLocalRing_of_faithfullyFlat (C := Localization.AtPrime p)

lemma liftCompletion {R : ℕ → Type} [∀ i, CommRing (R i)] [∀ i, IsRegularLocalRing (R i)]
    (φ : ∀ i, R (i+1) →+* R i) (hs : ∀ i, Function.Surjective (φ i)) :
    ∃ ψ : ∀ i, AdicCompletion (maximalIdeal (R (i+1))) (R (i+1)) →+*
        AdicCompletion (maximalIdeal (R i)) (R i),
      (∀ i, Function.Surjective (ψ i)) ∧
      ∃ f : projLimRing R φ →+*
        projLimRing (fun i => AdicCompletion (maximalIdeal (R i)) (R i)) ψ,
        ∀ x i, (f x).val i = algebraMap (R i) _ (x.val i) := by
  choose ψ ht he using fun i => exists_completion_hom (φ i) (hs i)
  let S (i : ℕ) := AdicCompletion (maximalIdeal (R i)) (R i)
  let F (x : projLimRing R φ) (i : ℕ) : S i := algebraMap (R i) (S i) (x.val i)
  have comp (x : projLimRing R φ) : F x ∈ projLimRing S ψ := by
    intro i
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [he i n _ (x.val (i+1)) (by simp [F,S]),x.property i]
    simp [F,S]
  let f : projLimRing R φ →+* projLimRing S ψ := {
    toFun := fun x => ⟨F x,comp x⟩
    map_zero' := Subtype.ext (funext fun i => map_zero (algebraMap (R i) (S i)))
    map_one' := Subtype.ext (funext fun i => map_one (algebraMap (R i) (S i)))
    map_add' := fun x y => Subtype.ext (funext fun i =>
      map_add (algebraMap (R i) (S i)) (x.val i) (y.val i))
    map_mul' := fun x y => Subtype.ext (funext fun i =>
      map_mul (algebraMap (R i) (S i)) (x.val i) (y.val i)) }
  exact ⟨ψ,ht,f,fun _ _ => rfl⟩

end Relations

/-- The complete-tower case, independently of any descent assertion. -/
def H4 : Prop :=
  ∀ (S : ℕ → Type) [∀ i, CommRing (S i)] [∀ i, IsRegularLocalRing (S i)]
    [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
    (ψ : ∀ i, S (i+1) →+* S i), (∀ i, Function.Surjective (ψ i)) →
    ∀ (P : Ideal (projLimRing S ψ)) [P.IsPrime], P.height < ⊤ →
      IsRegularLocalRing (Localization.AtPrime P)

open Relations

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_243113.main := by
  intro h₁ h₂ h₃ h₄ R _ _ φ _ hs Q _ hq
  refine ⟨?_,IsLocalization.AtPrime.ringKrullDim_eq_height Q _⟩
  obtain ⟨ψ,ht,f,hf⟩ := liftCompletion φ hs
  let S (i : ℕ) := AdicCompletion (maximalIdeal (R i)) (R i)
  have : ∀ i, IsRegularLocalRing (S i) := fun i => isRegularLocalRing_adicCompletion _
  have : ∀ i, IsAdicComplete (maximalIdeal (S i)) (S i) := fun _ => inferInstance
  have hc := contractAt (S := S) hs f hf Q
  obtain ⟨P,hp,hfin,hd,hinc⟩ := liftExact f Q hq hc (improveCover (h₃ S ψ ht) (h₄ S ψ ht))
  have hreg : IsRegularLocalRing (Localization.AtPrime P) := h₄ S ψ ht P hfin
  have hn (B : Type) [CommRing B] [IsRegularLocalRing B] : IsNoetherianRing B := inferInstance
  refine pullRegular _ (flatAt (S := S) h₁ h₂ hs ht f hf Q hq P hfin hinc (hn (Localization.AtPrime P)) hd) Q ?_
  intro x hx
  change algebraMap (projLimRing S ψ) (Localization.AtPrime P) (f x) ∈ maximalIdeal _
  exact fun hu => (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P _).mp hu
    (hinc.le hx)

end OMA.R_mo_243113_R3

import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial Filter
open scoped ComplexConjugate

namespace OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1

private def unitSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private def listLeading (a : List ℤ) : ℤ :=
  a.foldr (fun x lead => if lead = 0 then x else lead) 0

private def Eligible (a : List ℤ) : Prop :=
  (unitSign (a.getD 0 0) ∧ unitSign (listLeading a)) ∧
    a.sum ≠ 0 ∧ ¬ a.sum * listLeading a < 0

private def Interior (p : Polynomial ℤ) (z : ℂ) : Prop :=
  p.eval₂ (Int.castRingHom ℂ) z = 0 ∧ ‖z‖ < 1

-- This predicate contains only finite real algebraic tests.
private def Gate (a : List ℤ) : Prop :=
  let p := polynomialOfCoefficients a
  Eligible a ∧
  (∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0 ∧
    z ^ (2 * p.natDegree + 1).factorial ≠ 1) ∧
  (∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → 1 / 2 < ‖z‖ ∧ ‖z‖ < 2) ∧
  (∀ r : ℝ, 0 < r → p.eval₂ (Int.castRingHom ℝ) r = 0 →
    r ≤ 1 ∧ ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → r ≤ ‖z‖)

private def ScalarPrefix (r : ℝ) : Prop :=
  ∀ k : ℕ, ∃ t : Finset ℕ, t ⊆ Finset.range (k + 1) ∧ 0 ∉ t ∧
    |1 - ∑ i ∈ t, r ^ i| * (1 - |r|) ≤ |r| ^ (k + 1)

private def PrefixTest (S : Set ℂ) : Prop :=
  ∀ k : ℕ, ∃ t : Finset ℕ, t ⊆ Finset.range (k + 1) ∧ 0 ∉ t ∧
    ∀ z ∈ S, ‖1 - ∑ i ∈ t, z ^ i‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1)

private noncomputable def PrefixValue (d : ℕ → Bool) (z : ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), if d i then z ^ i else 0

private def CommonSeries (S : Set ℂ) : Prop :=
  ∃ d : ℕ → Bool, d 0 = false ∧
    ∀ z ∈ S, Tendsto (PrefixValue d z) atTop (nhds 1)

private def RealPowerFiber (p : Polynomial ℤ) (m : ℕ) (r : ℝ) : Prop :=
  0 < m ∧ m ≤ p.natDegree + 1 ∧ |r| < 1 ∧
    ∀ z : ℂ, Interior p z ↔ z ^ m = (r : ℂ)

private def Elementary (p : Polynomial ℤ) : Prop :=
  (∀ z : ℂ, ¬ Interior p z) ∨ ∃ (m : ℕ) (r : ℝ), RealPowerFiber p m r

private def MultipleInterior (p : Polynomial ℤ) : Prop :=
  ∃ z w : ℂ, Interior p z ∧ Interior p w ∧ z ≠ w

private def ElementaryPass (p : Polynomial ℤ) : Prop :=
  (∀ z : ℂ, ¬ Interior p z) ∨
    ∃ (m : ℕ) (r : ℝ), RealPowerFiber p m r ∧ (1 / 2 ≤ r ∨ (r < 0 ∧ 1 ≤ 2 * r ^ 2))

-- The scalar approximation test reduces to an interval membership test.
def H1 : Prop :=
  ∀ r : ℝ, |r| < 1 → (ScalarPrefix r ↔ 1 / 2 ≤ r ∨ (r < 0 ∧ 1 ≤ 2 * r ^ 2))

-- The prefix tests are equivalent to one digit sequence shared by all roots.
def H2 : Prop :=
  (∀ S : Set ℂ, (∀ z ∈ S, ‖z‖ < 1) → (PrefixTest S ↔ CommonSeries S)) ∧
  (∀ (m : ℕ) (a : ℂ), 0 < m → ‖a‖ < 1 →
    (CommonSeries {z : ℂ | z ^ m = a} ↔ CommonSeries {a}))

-- A full power fiber of a real point reduces to finite real algebraic tests.
def H3 : Prop :=
  REPred (fun a : List ℤ => Gate a ∧ ElementaryPass (polynomialOfCoefficients a))

-- The remaining case asks for a shared digit sequence at multiple roots.
def H4 : Prop :=
  REPred (fun a : List ℤ =>
    let p := polynomialOfCoefficients a
    Gate a ∧ MultipleInterior p ∧ ¬ Elementary p ∧ CommonSeries {z | Interior p z})

section

private theorem conj_interior {p : Polynomial ℤ} {z : ℂ} (hz : Interior p z) :
    Interior p (conj z) := by
  have hcast : (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  have he := hom_eval₂ p (Int.castRingHom ℂ) (starRingEnd ℂ) z
  rw [hcast, hz.1, map_zero] at he
  exact ⟨he.symm, by simpa only [Complex.norm_conj] using hz.2⟩

private theorem multiple_of_not_elementary {p : Polynomial ℤ} (hs : ¬ Elementary p) :
    MultipleInterior p := by
  classical
  by_contra hm
  apply hs
  by_cases h : ∃ z : ℂ, Interior p z
  · obtain ⟨z, hz⟩ := h
    have hu (w : ℂ) (hw : Interior p w) : w = z := by
      by_contra hn
      exact hm ⟨w, z, hw, hz, hn⟩
    have hr := Complex.conj_eq_iff_re.mp (hu _ (conj_interior hz))
    refine Or.inr ⟨1, z.re, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), ?_, ?_⟩
    · rw [← Real.norm_eq_abs, ← Complex.norm_real, hr]
      exact hz.2
    · intro w
      rw [pow_one, hr]
      exact ⟨hu w, fun e => e.symm ▸ hz⟩
  · exact Or.inl fun z hz => h ⟨z, hz⟩

private theorem real_prefix (r : ℝ) :
    PrefixTest ({(r : ℂ)} : Set ℂ) ↔ ScalarPrefix r := by
  have he (t : Finset ℕ) :
      ‖(1 : ℂ) - ∑ i ∈ t, (r : ℂ) ^ i‖ = |1 - ∑ i ∈ t, r ^ i| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  constructor
  · intro hp k
    obtain ⟨t, ht, hz, hb⟩ := hp k
    refine ⟨t, ht, hz, ?_⟩
    simpa only [he, Complex.norm_real, Real.norm_eq_abs] using hb (r : ℂ) (Set.mem_singleton _)
  · intro hp k
    obtain ⟨t, ht, hz, hb⟩ := hp k
    refine ⟨t, ht, hz, fun z hz' => ?_⟩
    rw [Set.mem_singleton_iff.mp hz', he, Complex.norm_real, Real.norm_eq_abs]
    exact hb

private theorem fiber_test {p : Polynomial ℤ} {m : ℕ} {r : ℝ}
    (h : RealPowerFiber p m r) (hs : H1) (hc : H2) :
    PrefixTest {z | Interior p z} ↔ 1 / 2 ≤ r ∨ (r < 0 ∧ 1 ≤ 2 * r ^ 2) := by
  have hr : ‖(r : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h.2.2.1
  have hfiber : {z | Interior p z} = {z : ℂ | z ^ m = (r : ℂ)} := Set.ext h.2.2.2
  rw [hc.1 _ (fun _ hz => hz.2), hfiber, hc.2 m (r : ℂ) h.1 hr]
  have hsingle : ∀ z ∈ ({(r : ℂ)} : Set ℂ), ‖z‖ < 1 := fun z hz =>
    (Set.mem_singleton_iff.mp hz).symm ▸ hr
  rw [← hc.1 _ hsingle, real_prefix]
  exact hs r h.2.2.1

private theorem empty_test {p : Polynomial ℤ} (h : ∀ z : ℂ, ¬ Interior p z) :
    PrefixTest {z | Interior p z} :=
  fun _ => ⟨∅, Finset.empty_subset _, Finset.notMem_empty _, fun z hz => (h z hz).elim⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro hs hc hfinite hmultiple
  unfold H3 REPred at hfinite
  unfold H4 REPred at hmultiple
  obtain ⟨_, hf, he⟩ := Partrec.merge' hfinite hmultiple
  suffices hg : REPred (fun a : List ℤ =>
      Gate a ∧ PrefixTest {z | Interior (polynomialOfCoefficients a) z}) by
    refine hg.of_eq fun a => ?_
    have hprefix (p : Polynomial ℤ) : PrefixTest {z | Interior p z} ↔
        (∀ k : ℕ, ∃ t : Finset ℕ, t ⊆ Finset.range (k + 1) ∧ 0 ∉ t ∧
          ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → ‖z‖ < 1 →
            ‖1 - ∑ i ∈ t, z ^ i‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1)) := by
      simp only [PrefixTest, Set.mem_ofPred_eq, Interior, and_imp]
    rw [hprefix]
    simp only [Gate, and_assoc]
    rfl
  refine hf.dom_re.of_eq fun a => ?_
  have dom (q : Prop) : (Part.assert q (fun _ => Part.some ())).Dom ↔ q :=
    ⟨fun h => h.1, fun h => ⟨h, Part.some_dom _⟩⟩
  rw [(he a).2, dom, dom]
  let p := polynomialOfCoefficients a
  have hcommon := hc.1 {z | Interior p z} (fun _ hz => hz.2)
  constructor
  · rintro (⟨hg, hempty | ⟨m, r, hr, hgood⟩⟩ | ⟨hg, _, _, hseq⟩)
    · exact ⟨hg, empty_test hempty⟩
    · exact ⟨hg, (fiber_test hr hs hc).2 hgood⟩
    · exact ⟨hg, hcommon.2 hseq⟩
  · rintro ⟨hg, hp⟩
    by_cases hel : Elementary p
    · rcases hel with hempty | ⟨m, r, hr⟩
      · exact Or.inl ⟨hg, Or.inl hempty⟩
      · exact Or.inl ⟨hg, Or.inr ⟨m, r, hr, (fiber_test hr hs hc).1 hp⟩⟩
    · exact Or.inr ⟨hg, multiple_of_not_elementary hel, hel, hcommon.1 hp⟩

end

end OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1

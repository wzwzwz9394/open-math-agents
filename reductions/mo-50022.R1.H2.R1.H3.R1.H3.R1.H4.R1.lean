import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial

namespace OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H4_R1

private def unitSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private def listLeading (a : List ℤ) : ℤ :=
  a.foldr (fun x lead => if lead = 0 then x else lead) 0

private def Eligible (a : List ℤ) : Prop :=
  (unitSign (a.getD 0 0) ∧ unitSign (listLeading a)) ∧
    a.sum ≠ 0 ∧ ¬ a.sum * listLeading a < 0

private def Witness (p : Polynomial ℤ) : Prop :=
  ∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧ p ∣ 1 - ∑ i ∈ s, X ^ i

private def UnitRoot (p : Polynomial ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0

private def AperiodicUnitRoot (p : Polynomial ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0 ∧
    ∀ n : ℕ, 0 < n → z ^ n ≠ 1

private def OffCircleRoot (p : Polynomial ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ ≠ 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0

-- Every complex root of p lies in the open annulus 1/2 < |z| < 2.
private def Annulus (p : Polynomial ℤ) : Prop :=
  ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → 1 / 2 < ‖z‖ ∧ ‖z‖ < 2

private theorem witness_annulus (h1 : ∀ (s : Finset ℕ) (z : ℂ), 0 ∉ s → 1 - ∑ n ∈ s, z ^ n = 0 →
    1 / 2 < ‖z‖ ∧ ‖z‖ < 2) {p : Polynomial ℤ} (hw : Witness p) : Annulus p := by
  obtain ⟨s, _, hz, q, hq⟩ := hw
  intro z hroot
  apply h1 s z hz
  have he := congrArg (fun r : Polynomial ℤ => r.eval₂ (Int.castRingHom ℂ) z) hq
  simp only [eval₂_mul, hroot, zero_mul] at he
  simpa [eval₂_sub, eval₂_finset_sum, eval₂_pow, eval₂_X, eval₂_one] using he

-- Every root of a polynomial 1 - (sum of distinct positive powers) lies in 1/2 < |z| < 2.
def H1 : Prop :=
  ∀ (s : Finset ℕ) (z : ℂ), 0 ∉ s → 1 - ∑ n ∈ s, z ^ n = 0 → 1 / 2 < ‖z‖ ∧ ‖z‖ < 2

-- Root location only: these inputs have a root outside the annulus.
def H2 : Prop :=
  REPred (fun a : List ℤ =>
    let p := polynomialOfCoefficients a
    Eligible a ∧ UnitRoot p ∧ ¬ AperiodicUnitRoot p ∧ OffCircleRoot p ∧ ¬ Annulus p)

-- Core: all roots lie in the annulus and no witness exists.
def H3 : Prop :=
  REPred (fun a : List ℤ =>
    let p := polynomialOfCoefficients a
    Eligible a ∧ UnitRoot p ∧ ¬ AperiodicUnitRoot p ∧ OffCircleRoot p ∧ Annulus p ∧
      ¬ Witness p)

theorem main : H1 → H2 → H3 → OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro h1 h2 h3
  unfold H2 REPred at h2
  unfold H3 REPred at h3
  obtain ⟨_, hf, he⟩ := Partrec.merge' h2 h3
  refine hf.dom_re.of_eq fun a => ?_
  have dom (p : Prop) : (Part.assert p (fun _ => Part.some ())).Dom ↔ p :=
    ⟨fun h => h.1, fun h => ⟨h, Part.some_dom _⟩⟩
  rw [(he a).2, dom, dom]
  let p := polynomialOfCoefficients a
  change ((Eligible a ∧ UnitRoot p ∧ ¬ AperiodicUnitRoot p ∧ OffCircleRoot p ∧ ¬ Annulus p) ∨
      (Eligible a ∧ UnitRoot p ∧ ¬ AperiodicUnitRoot p ∧ OffCircleRoot p ∧ Annulus p ∧
        ¬ Witness p)) ↔
    (Eligible a ∧ UnitRoot p ∧ ¬ AperiodicUnitRoot p ∧ OffCircleRoot p ∧ ¬ Witness p)
  constructor
  · rintro (⟨he1, hu, hap, ho, hn⟩ | ⟨he1, hu, hap, ho, _, hn⟩)
    · exact ⟨he1, hu, hap, ho, fun hw => hn (witness_annulus h1 hw)⟩
    · exact ⟨he1, hu, hap, ho, hn⟩
  · rintro ⟨he1, hu, hap, ho, hn⟩
    by_cases hA : Annulus p
    · exact Or.inr ⟨he1, hu, hap, ho, hA, hn⟩
    · exact Or.inl ⟨he1, hu, hap, ho, hA⟩

end OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H4_R1

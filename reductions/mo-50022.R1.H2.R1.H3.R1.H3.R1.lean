import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial

namespace OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1

private def unitSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private def listLeading (a : List ℤ) : ℤ :=
  a.foldr (fun x lead => if lead = 0 then x else lead) 0

private def Eligible (a : List ℤ) : Prop :=
  (unitSign (a.getD 0 0) ∧ unitSign (listLeading a)) ∧
    a.sum ≠ 0 ∧ ¬ a.sum * listLeading a < 0

private def Witness (p : Polynomial ℤ) : Prop :=
  ∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧ p ∣ 1 - ∑ i ∈ s, X ^ i

private def Dominates (p : Polynomial ℤ) : Prop :=
  ∃ k : ℕ, (∑ i ∈ p.support.erase k, |p.coeff i|) < |p.coeff k|

private def UnitRoot (p : Polynomial ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0

private def AperiodicUnitRoot (p : Polynomial ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0 ∧
    ∀ n : ℕ, 0 < n → z ^ n ≠ 1

private def OffCircleRoot (p : Polynomial ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ ≠ 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0

private theorem no_certificate (p : Polynomial ℤ) :
    (¬ ∃ b : ℕ, ∃ t : Polynomial ℤ, Dominates (p * t) ∧
      (∑ i ∈ t.support, |t.coeff i|) ≤ (b : ℤ)) ↔
    (¬ ∃ t : Polynomial ℤ, Dominates (p * t)) := by
  constructor
  · rintro h ⟨t, ht⟩
    let m : ℤ := ∑ i ∈ t.support, |t.coeff i|
    have hm : 0 ≤ m := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    exact h ⟨m.toNat, t, ht, by rw [Int.toNat_of_nonneg hm]⟩
  · rintro h ⟨_, t, ht, _⟩
    exact h ⟨t, ht⟩

private theorem eval_one_list (a : List ℤ) :
    (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) 1 = (a.sum : ℂ) := by
  induction a with
  | nil => simp [polynomialOfCoefficients]
  | cons x a ih =>
    change (C x + X * polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) 1 = _
    simp [eval₂_mul, ih]

private theorem leading_list (a : List ℤ) :
    (polynomialOfCoefficients a).leadingCoeff = listLeading a :=
  OMA.R_mo_50022_R1_H2_R1.leading_coeff_list a

def H1 : Prop :=
  ∀ p : Polynomial ℤ, (p.leadingCoeff = 1 ∨ p.leadingCoeff = -1) →
    (∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 →
      z ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ z ^ n = 1) → Witness p

def H2 : Prop :=
  ∀ p : Polynomial ℤ, (¬ ∃ t : Polynomial ℤ, Dominates (p * t)) ↔ UnitRoot p

-- This case has a unit-circle root of infinite multiplicative order.
def H3 : Prop :=
  REPred (fun a : List ℤ => Eligible a ∧ AperiodicUnitRoot (polynomialOfCoefficients a) ∧
    ¬ Witness (polynomialOfCoefficients a))

-- Every unit-circle root is a root of unity here, and at least one root lies
-- off the unit circle.
def H4 : Prop :=
  REPred (fun a : List ℤ =>
    let p := polynomialOfCoefficients a
    Eligible a ∧ UnitRoot p ∧ ¬ AperiodicUnitRoot p ∧ OffCircleRoot p ∧ ¬ Witness p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_50022_R1_H2_R1_H3_R1.H3 := by
  intro hg hr ha hp
  unfold H3 REPred at ha
  unfold H4 REPred at hp
  obtain ⟨_, hf, he⟩ := Partrec.merge' ha hp
  refine hf.dom_re.of_eq fun a => ?_
  have dom (p : Prop) : (Part.assert p (fun _ => Part.some ())).Dom ↔ p :=
    ⟨fun h => h.1, fun h => ⟨h, Part.some_dom _⟩⟩
  rw [(he a).2, dom, dom]
  let p := polynomialOfCoefficients a
  change ((Eligible a ∧ AperiodicUnitRoot p ∧ ¬ Witness p) ∨
      (Eligible a ∧ UnitRoot p ∧ ¬ AperiodicUnitRoot p ∧ OffCircleRoot p ∧ ¬ Witness p)) ↔
    Eligible a ∧
      (¬ ∃ b : ℕ, ∃ t : Polynomial ℤ, Dominates (p * t) ∧
        (∑ i ∈ t.support, |t.coeff i|) ≤ (b : ℤ)) ∧ ¬ Witness p
  rw [no_certificate, hr p]
  constructor
  · rintro (⟨hel, ⟨z, hz, hzero, _⟩, hn⟩ | ⟨hel, hu, _, _, hn⟩)
    · exact ⟨hel, ⟨z, hz, hzero⟩, hn⟩
    · exact ⟨hel, hu, hn⟩
  · rintro ⟨hel, hu, hn⟩
    by_cases h : AperiodicUnitRoot p
    · exact Or.inl ⟨hel, h, hn⟩
    · refine Or.inr ⟨hel, hu, h, ?_, hn⟩
      by_contra ht
      have hl : p.leadingCoeff = 1 ∨ p.leadingCoeff = -1 := by
        change (polynomialOfCoefficients a).leadingCoeff = 1 ∨
          (polynomialOfCoefficients a).leadingCoeff = -1
        rw [leading_list]
        exact hel.1.2
      apply hn (hg p hl ?_)
      intro z hz
      have hnorm : ‖z‖ = 1 := by
        by_contra hne
        exact ht ⟨z, hne, hz⟩
      refine ⟨?_, ?_⟩
      · rintro rfl
        have hz' : (a.sum : ℂ) = 0 := (eval_one_list a).symm.trans hz
        exact hel.2.1 (by exact_mod_cast hz')
      · by_contra hper
        exact h ⟨z, hnorm, hz, fun n hn' heq => hper ⟨n, hn', heq⟩⟩

end OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1

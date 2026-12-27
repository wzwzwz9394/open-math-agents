import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
The normalization comparison for total cube chains. A cell is degenerate
when two consecutive coordinate slices are equal in at least one direction.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

noncomputable section

open scoped BigOperators

private abbrev Cube (p q r : ℕ) :=
  { a : Fin (p + 1) → Fin (q + 1) → Fin (r + 1) → ℤ //
    (∀ j k, a 0 j k = 0) ∧ (∀ i k, a i 0 k = 0) ∧ (∀ i j, a i j 0 = 0) }

private def box {P Q R : Type} (a : P → Q → R → ℤ)
    (i₀ i₁ : P) (j₀ j₁ : Q) (k₀ k₁ : R) : ℤ :=
  a i₁ j₁ k₁ - a i₀ j₁ k₁ - a i₁ j₀ k₁ - a i₁ j₁ k₀ +
    a i₀ j₀ k₁ + a i₀ j₁ k₀ + a i₁ j₀ k₀ - a i₀ j₀ k₀

private def pull {p q r p' q' r' : ℕ} (a : Cube p q r)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    (h : Fin (r' + 1) → Fin (r + 1)) : Cube p' q' r' :=
  ⟨fun i j k => box a.val (f 0) (f i) (g 0) (g j) (h 0) (h k),
    fun _ _ => by unfold box; ring,
    fun _ _ => by unfold box; ring,
    fun _ _ => by unfold box; ring⟩

private abbrev Cell := Σ p : ℕ, Σ q : ℕ, Σ r : ℕ, Cube p q r

private def cellDegree (x : Cell) : ℕ := x.1 + x.2.1 + x.2.2.1

private def firstFaces (x : Cell) : Cell →₀ ℤ := match x with
  | ⟨0, _, _, _⟩ => 0
  | ⟨p + 1, q, r, a⟩ =>
      ∑ i : Fin (p + 2), Finsupp.single ⟨p, q, r, pull a i.succAbove id id⟩ ((-1) ^ i.val)

private def secondFaces (x : Cell) : Cell →₀ ℤ := match x with
  | ⟨_, 0, _, _⟩ => 0
  | ⟨p, q + 1, r, a⟩ =>
      ∑ i : Fin (q + 2), Finsupp.single ⟨p, q, r, pull a id i.succAbove id⟩ ((-1) ^ (p + i.val))

private def thirdFaces (x : Cell) : Cell →₀ ℤ := match x with
  | ⟨_, _, 0, _⟩ => 0
  | ⟨p, q, r + 1, a⟩ =>
      ∑ i : Fin (r + 2), Finsupp.single ⟨p, q, r, pull a id id i.succAbove⟩ ((-1) ^ (p + q + i.val))

private def totalDiff : (Cell →₀ ℤ) →ₗ[ℤ] (Cell →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => firstFaces x + secondFaces x + thirdFaces x

private def totalDeg (k : ℕ) : Submodule ℤ (Cell →₀ ℤ) :=
  Finsupp.supported ℤ ℤ { x | cellDegree x = k }


private def totalCycles (k : ℕ) : Submodule ℤ (Cell →₀ ℤ) :=
  LinearMap.ker totalDiff ⊓ totalDeg k

private def totalBoundaries (k : ℕ) : Submodule ℤ (totalCycles k) :=
  ((totalDeg (k + 1)).map totalDiff).comap (totalCycles k).subtype

private abbrev TotalH (k : ℕ) := ↥(totalCycles k) ⧸ totalBoundaries k

private def comparisonDomain {A B : ℕ → Type} {aAdd : ∀ k, Add (A k)} {bAdd : ∀ k, Add (B k)}
    (P : Prop) (_ : P = ∀ k : ℕ, 4 ≤ k → Nonempty (@AddEquiv (A k) (B k) (aAdd k) (bAdd k))) :
    Σ A : ℕ → Type, ∀ k, Add (A k) :=
  ⟨A, aAdd⟩

private abbrev tripleGroup :=
  comparisonDomain OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 rfl

private abbrev Chains := Cell →₀ ℤ

private def degenerate (x : Cell) : Prop :=
  (∃ i : Fin x.1, ∀ j k, x.2.2.2.val i.castSucc j k = x.2.2.2.val i.succ j k) ∨
  (∃ j : Fin x.2.1, ∀ i k, x.2.2.2.val i j.castSucc k = x.2.2.2.val i j.succ k) ∨
  (∃ k : Fin x.2.2.1, ∀ i j, x.2.2.2.val i j k.castSucc = x.2.2.2.val i j k.succ)

private def degenerateChains (k : ℕ) : Submodule ℤ Chains :=
  Finsupp.supported ℤ ℤ {x | cellDegree x = k ∧ degenerate x}

private theorem degenerate_le_degree (k : ℕ) : degenerateChains k ≤ totalDeg k := by
  intro x hx
  change ↑x.support ⊆ {a | cellDegree a = k ∧ degenerate a} at hx
  change ↑x.support ⊆ {a | cellDegree a = k}
  intro a ha
  exact (hx ha).1

private def normalizedCycles (k : ℕ) : Submodule ℤ Chains :=
  (degenerateChains (k - 1)).comap totalDiff ⊓ totalDeg k

private def normalizedBoundaries (k : ℕ) : Submodule ℤ ↥(normalizedCycles k) :=
  ((totalDeg (k + 1)).map totalDiff ⊔ degenerateChains k).comap
    (normalizedCycles k).subtype

private abbrev NormalizedH (k : ℕ) :=
  ↥(normalizedCycles k) ⧸ normalizedBoundaries k

/-- The alternating total differential squares to zero. -/
private def DifferentialSquares : Prop := ∀ x : Chains, totalDiff (totalDiff x) = 0

/-- A degenerate cycle bounds a degenerate chain in the next degree.
Filter the degenerate generators by direction and then by the position of
the repeated slice. Inserting a repeated slice at the filtration position,
with sign given by that position plus the preceding dimensions, contracts
the successive quotient of this filtration. -/
private def DegenerateExact : Prop := ∀ k : ℕ, 3 ≤ k →
  ∀ x ∈ degenerateChains k, totalDiff x = 0 →
    ∃ y ∈ degenerateChains (k + 1), totalDiff y = x

private def includeCycles (k : ℕ) : totalCycles k →ₗ[ℤ] normalizedCycles k :=
  Submodule.inclusion (by
    intro x hx
    refine ⟨?_, hx.2⟩
    change totalDiff x ∈ degenerateChains (k - 1)
    rw [LinearMap.mem_ker.mp hx.1]
    exact Submodule.zero_mem _)

private def normalize (k : ℕ) : TotalH k →ₗ[ℤ] NormalizedH k :=
  Submodule.mapQ _ _ (includeCycles k) (by
    intro x hx
    exact Submodule.mem_sup_left hx)

private theorem normalize_bijective (square : DifferentialSquares) (acyclic : DegenerateExact) (n : ℕ) (hn : 3 ≤ n) :
    Function.Bijective (normalize (n + 1)) := by
  constructor
  · apply (injective_iff_map_eq_zero (normalize (n + 1))).2
    intro z hz
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (totalBoundaries (n + 1)) z
    change (normalizedBoundaries (n + 1)).mkQ (includeCycles (n + 1) x) = 0 at hz
    have hx := (Submodule.Quotient.mk_eq_zero _).mp hz
    change (x : Chains) ∈ (totalDeg (n + 1 + 1)).map totalDiff ⊔ degenerateChains (n + 1) at hx
    obtain ⟨_, ⟨y, hy, rfl⟩, u, hu, heq⟩ := Submodule.mem_sup.mp hx
    have hu0 : totalDiff u = 0 := by
      have h := congrArg totalDiff heq
      rw [map_add, square, zero_add, LinearMap.mem_ker.mp x.property.1] at h
      exact h
    obtain ⟨v, hv, hvu⟩ := acyclic (n + 1) (by omega) u hu hu0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨y + v, (totalDeg (n + 1 + 1)).add_mem hy (degenerate_le_degree _ hv),
      by rw [Submodule.subtype_apply, map_add, hvu]; exact heq⟩
  · intro z
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (normalizedBoundaries (n + 1)) z
    have hd : totalDiff (x : Chains) ∈ degenerateChains n := by simpa using x.property.1
    obtain ⟨v, hv, hvx⟩ := acyclic n hn _ hd (square x)
    let y : totalCycles (n + 1) := ⟨(x : Chains) - v,
      LinearMap.mem_ker.mpr (by rw [map_sub, hvx, sub_self]),
      (totalDeg (n + 1)).sub_mem x.property.2 (degenerate_le_degree _ hv)⟩
    refine ⟨(totalBoundaries (n + 1)).mkQ y, ?_⟩
    change (normalizedBoundaries (n + 1)).mkQ (includeCycles (n + 1) y) =
      (normalizedBoundaries (n + 1)).mkQ x
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (x : Chains) - v - (x : Chains) ∈
      (totalDeg (n + 1 + 1)).map totalDiff ⊔ degenerateChains (n + 1)
    rw [sub_sub_cancel_left]
    exact Submodule.mem_sup_right ((degenerateChains (n + 1)).neg_mem hv)

def H1 : Prop := DifferentialSquares

def H2 : Prop := DegenerateExact

/-- Compare the total complex modulo degenerate chains with the third reduced bar.
Shuffle the middle positions across outer letters and the inner positions
within and across middle letters. The tensor interchange sign counts each
inner position in an outer letter against the middle positions in later
outer letters. For a bar of length p with letter degrees d_i, the suspension
sign exponent is p plus the sum of (p - 1 - i) times d_i. -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n →
  Nonempty (@AddEquiv (NormalizedH (n + 1)) (tripleGroup.1 (n + 1))
    inferInstance (tripleGroup.2 (n + 1)))

theorem main : H1 → H2 → H3 → OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro square acyclic compare n hn
  obtain ⟨e⟩ := compare n hn
  letI : Add (tripleGroup.1 (n + 1)) := tripleGroup.2 (n + 1)
  have result : Nonempty (@AddEquiv (TotalH (n + 1)) (tripleGroup.1 (n + 1))
      inferInstance (tripleGroup.2 (n + 1))) :=
    ⟨(LinearEquiv.ofBijective (normalize (n + 1))
      (normalize_bijective square acyclic n hn)).toAddEquiv.trans e⟩
  exact result

end

end OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

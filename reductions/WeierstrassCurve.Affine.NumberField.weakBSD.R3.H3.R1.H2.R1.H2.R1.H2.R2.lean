import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1

/-!
# Compare finite torsion counts with half a unit of slope slack

Write A for Sha. Multiplication by q^k maps A[q^(k+1)] onto
the subgroup of A[q] consisting of elements divisible by q^k,
with kernel A[q^k]. If A[q] is finite then each level is finite
by induction. The images decrease and stabilize at exactly the
persistent subgroup. Their cardinalities are powers of q, giving
the eventual first differences in H2.

H3 compares only finite levels. It allows a linear error k/2
and needs to hold only at arbitrarily large common levels.
An integral slope discrepancy of one would eventually exceed
this allowance. No finiteness of the whole group is assumed.
The children remain formal obligations, particularly H3.

Credit: @TheBeems
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1_H2_R2
open WeierstrassCurve

private theorem slope_order (f g : ℕ → ℕ) (u v : ℕ)
    (hf : ∃ N : ℕ, ∀ k ≥ N, f (k+1) = f k + u)
    (hg : ∃ N : ℕ, ∀ k ≥ N, g (k+1) = g k + v)
    (h : ∀ M : ℕ, ∃ k ≥ M, 2*f k ≤ 2*g k + k) : u ≤ v := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  let N := a+b
  by_contra hn
  have grow (k : ℕ) (hk : N ≤ k) : g k + k ≤ f k + g N + N := by
    induction k, hk using Nat.le_induction with
    | base => omega
    | succ k hk ih =>
      change g (k+1) + (k+1) ≤ f (k+1) + g N + N
      have h1 := ha k (by unfold N at hk; omega)
      have h2 := hb k (by unfold N at hk; omega)
      omega
  obtain ⟨k,hk,le⟩ := h (2*g N + 2*N + 1)
  have := grow k (by omega)
  omega

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (q : ℕ), q.Prime →
    Finite {x : E.tateShafarevich // q • x = 0}

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (q : ℕ), q.Prime →
    Finite {x : E.tateShafarevich // q • x = 0} →
    let V := {x : E.tateShafarevich // q • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (q ^ j) • y = x}
    let L (k : ℕ) := Nat.log q (Nat.card {x : E.tateShafarevich // (q^k) • x = 0})
    ∃ N : ℕ, ∀ k ≥ N, L (k+1) = L k + Nat.log q (Nat.card V)

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (p : ℕ), p.Prime →
    let L (q k : ℕ) := Nat.log q (Nat.card {x : E.tateShafarevich // (q^k) • x = 0})
    ∀ M : ℕ, ∃ k ≥ M, 2 * L 2 k ≤ 2 * L p k + k

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1.H2 := by
  intro finiteTorsion increments compareLevels K _ _ _ E _ p hp
  let L (q k : ℕ) := Nat.log q (Nat.card {x : E.tateShafarevich // (q^k) • x = 0})
  exact slope_order (L 2) (L p) _ _
    (increments K E 2 Nat.prime_two (finiteTorsion K E 2 Nat.prime_two))
    (increments K E p hp (finiteTorsion K E p hp))
    (compareLevels K E p hp)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1_H2_R2

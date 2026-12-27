import OMAReductions.R_mo_491716_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_mo_491716_R1_H2_R1

open Polynomial
open Finset Polynomial
open OMA.S_mo_491716
open Polynomial FiniteField
open Finset
open Polynomial OMA.S_mo_491716
open Polynomial Finset OMA.S_mo_491716
open Polynomial
open Polynomial OMA.S_mo_491716
open Polynomial OMA.S_mo_491716
open Polynomial OMA.S_mo_491716
open Polynomial OMA.S_mo_491716 OMA.BellProjective

def H1 : Prop :=
  ∀ p ℓ k u : ℕ, p ≤ 300 → p.Prime → 11<p → ¬(Q p).Prime → ℓ.Prime → p∣ℓ-1 →
    Q p=ℓ^(k+2)*u → ¬ℓ∣u →
    ¬(X^p-X-1 : (ZMod p)[X]) ∣ X^u-1 →
    (p+p-1).choose p≤ℓ^(k+1)*u →
    (∀ t v : ℕ, (p.digits ((ℓ^(k+1)*u)*t+v)).sum<p → (p.digits v).sum<p →
      (p.digits ((ℓ^(k+1)*u)*t+v)).sum=(p.digits v).sum) →
    ¬(X^p-X-1 : (ZMod p)[X]) ∣ X^(ℓ^(k+1)*u)-1

def H2 : Prop :=
  ∀ p ℓ k u : ℕ, 300 < p → p.Prime → 11<p → ¬(Q p).Prime → ℓ.Prime → p∣ℓ-1 →
    Q p=ℓ^(k+2)*u → ¬ℓ∣u →
    ¬(X^p-X-1 : (ZMod p)[X]) ∣ X^u-1 →
    (p+p-1).choose p≤ℓ^(k+1)*u →
    (∀ t v : ℕ, (p.digits ((ℓ^(k+1)*u)*t+v)).sum<p → (p.digits v).sum<p →
      (p.digits ((ℓ^(k+1)*u)*t+v)).sum=(p.digits v).sum) →
    ¬(X^p-X-1 : (ZMod p)[X]) ∣ X^(ℓ^(k+1)*u)-1

theorem main : H1 → H2 → OMA.R_mo_491716_R1.H2 := by
  intro h1 h2 p ℓ k u
  by_cases h : p ≤ 300
  · exact h1 p ℓ k u h
  · exact h2 p ℓ k u (Nat.lt_of_not_ge h)

end OMA.R_mo_491716_R1_H2_R1

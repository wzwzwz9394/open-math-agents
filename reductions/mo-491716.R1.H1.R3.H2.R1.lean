import OMAReductions.R_mo_491716_R1_H1_R3

/-!
Split H2 at p = 300.
-/

namespace OMA.R_mo_491716_R1_H1_R3_H2_R1

open Polynomial OMA.S_mo_491716

def H1 : Prop :=
  ∀ p ℓ k u : ℕ, p ≤ 300 → p.Prime → 11<p → p≠29 → ¬(Q p).Prime → ℓ.Prime → p∣ℓ-1 →
    Q p=ℓ^(k+1)*u → ¬ℓ∣u → (p+p-1).choose p≤u →
    (∀ t v : ℕ, (p.digits (u*t+v)).sum<p → (p.digits v).sum<p →
      (p.digits (u*t+v)).sum=(p.digits v).sum) →
    ¬(X^p-X-1 : (ZMod p)[X]) ∣ X^u-1

def H2 : Prop :=
  ∀ p ℓ k u : ℕ, 300 < p → p.Prime → 11<p → p≠29 → ¬(Q p).Prime → ℓ.Prime → p∣ℓ-1 →
    Q p=ℓ^(k+1)*u → ¬ℓ∣u → (p+p-1).choose p≤u →
    (∀ t v : ℕ, (p.digits (u*t+v)).sum<p → (p.digits v).sum<p →
      (p.digits (u*t+v)).sum=(p.digits v).sum) →
    ¬(X^p-X-1 : (ZMod p)[X]) ∣ X^u-1

theorem main : H1 → H2 → OMA.R_mo_491716_R1_H1_R3.H2 := by
  intro h1 h2 p ℓ k u
  by_cases h : p ≤ 300
  · exact h1 p ℓ k u h
  · exact h2 p ℓ k u (Nat.lt_of_not_ge h)

end OMA.R_mo_491716_R1_H1_R3_H2_R1

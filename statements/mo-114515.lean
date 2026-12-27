import Mathlib

/-!
# Ordinary theta coefficients of Kneser neighbors

Source: https://mathoverflow.net/questions/114515
Credit: @treybeathard-jpg

Use integer coordinates for the starting lattice L, with quadratic form Q
(for an even lattice, half the squared norm) and polarization B. Choose a
lift v of a nonzero isotropic direction modulo p with Q(v) divisible by p².
The Kneser neighbor is M + ℤ(v/p), where M is the hyperplane sublattice
{y ∈ L | B(y,v) = 0 mod p}. We count its vectors after multiplying by p,
so it is represented by pM + ℤv in L. The n-th neighbor coefficient is
the n-th coefficient of M plus the number of vectors of norm p²n in L whose
reduction is a nonzero vector of the specified line.

Summing over one such lift for each isotropic line recovers the ordinary
theta coefficient formula for the Kneser sum in terms of the hyperplane
sublattices and the original theta series. All displayed counts are finite
for positive definite lattices. The counting identity itself works for any
integral quadratic form using extended natural cardinality.
-/

open Set
open scoped ENat BigOperators

namespace OMA.S_mo_114515

abbrev ZVec (d : ℕ) := Fin d → ℤ

def Hypershell {d : ℕ} (Q : QuadraticForm ℤ (ZVec d)) (p : ℤ)
    (v : ZVec d) (n : ℤ) : Set (ZVec d) :=
  {y | Q y = n ∧ p ∣ QuadraticMap.polar Q y v}

def Divisible {d : ℕ} (p : ℤ) (x : ZVec d) : Prop := ∀ i, p ∣ x i

def OnLine {d : ℕ} (p : ℤ) (v x : ZVec d) : Prop :=
  ¬ Divisible p x ∧ ∃ (a : ℤ) (y : ZVec d), x = p • y + a • v

def LineShell {d : ℕ} (Q : QuadraticForm ℤ (ZVec d)) (p : ℤ)
    (v : ZVec d) (n : ℤ) : Set (ZVec d) :=
  {x | Q x = p^2*n ∧ OnLine p v x}

def NeighborShell {d : ℕ} (Q : QuadraticForm ℤ (ZVec d)) (p : ℤ)
    (v : ZVec d) (n : ℤ) : Set (ZVec d) :=
  {x | Q x = p^2*n ∧ ∃ (a : ℤ) (y : ZVec d),
    x = p • y + a • v ∧ p ∣ QuadraticMap.polar Q y v}

def Shell {d : ℕ} (Q : QuadraticForm ℤ (ZVec d)) (n : ℤ) : Set (ZVec d) :=
  {x | Q x = n}

def Directions {d : ℕ} (Q : QuadraticForm ℤ (ZVec d)) (p : ℤ) (D : Finset (ZVec d)) : Prop :=
  (∀ v ∈ D, ¬ Divisible p v ∧ p^2 ∣ Q v) ∧
  (∀ x, ¬ Divisible p x → p ∣ Q x → ∃! v, v ∈ D ∧ OnLine p v x)

theorem main :
    (∀ (d : ℕ) (Q : QuadraticForm ℤ (ZVec d)) (p n : ℤ) (v : ZVec d),
      Prime p → ¬ Divisible p v → p^2 ∣ Q v →
      (NeighborShell Q p v n).encard =
        (Hypershell Q p v n).encard + (LineShell Q p v n).encard) ∧
    (∀ (d : ℕ) (Q : QuadraticForm ℤ (ZVec d)) (p n : ℤ) (D : Finset (ZVec d)),
      Prime p → Directions Q p D →
      (∑ v ∈ D, (NeighborShell Q p v n).encard) + (Shell Q n).encard =
        (∑ v ∈ D, (Hypershell Q p v n).encard) + (Shell Q (p^2*n)).encard) := by
  sorry

end OMA.S_mo_114515

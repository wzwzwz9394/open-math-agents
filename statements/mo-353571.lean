import Mathlib

/-!
# Reading the quantum parameter from Bruhat diamonds

Source https://mathoverflow.net/questions/353571 (Sam Hopkins)
Credit: @asieke

Here is one direct connection. Measure the failure of the spin-half
R-matrix weight to be a multiplicative valuation on the MacNeille
completion. Two diamonds over S₃ recover (q + 1/q)² from these defects.
They have the very same four permutation corners as middle elements
one sees above and below the extra element of this completion.

Conventions. Grid entries are NW corner sums. A permutation has
mixed differences given by its permutation matrix. We use the
entrywise order on sums, i.e. the reverse of strong Bruhat order.
This reversal has no effect on the defect. We use the rank description
of the ASM lattice due to Lascoux and Schützenberger, and verify
the completion property explicitly. Each rank array is a pointwise
meet of permutation corners and a pointwise join of permutation
corners, and meet and join stay in the class. The finite lattice
criterion for MacNeille completion is join and meet density.

For the quantum side use the principal evaluation on the basis
(false,true). At node s the generators E,F,K have matrices
x e(s), e(!s)/x, h(s)/q where h(s) has entries q² and 1 on the diagonal.
See Ikhlef, Weston, Wheeler and Zinn-Justin, doi:10.1088/1751-8113/46/26/265205,
and Kuperberg on domain-wall boundary conditions.
The coproducts are E⊗1 + K⊗E, F⊗K⁻¹ + 1⊗F, K⊗K. To stay polynomial we
clear denominators by q, qxy, q² respectively. The theorem checks
intertwining for both nodes and every pair of evaluation parameters.
R is also polynomially normalized.

At a cell the row bit travels right and the column bit up. Thus
corner sums read out individual matrix entries of R.
Each meet/join defect factors over the cells where the ranks cross
strictly on opposite corners. The formula is valid even at zero
weights and with a different parameter on every line. Finally
specialize to common line parameters. Assuming abc ≠ 0, write A,B for
the two ratios on the diamonds. Then (A+B−1)²/(AB) = (q+1/q)².
-/

namespace OMA.S_mo_353571

open scoped Kronecker

abbrev Grid (n : ℕ) := Fin (n+1) → Fin (n+1) → ℤ
abbrev Pos (n : ℕ) := Fin n × Fin n

variable {n : ℕ}

def Rank (r : Grid n) : Prop :=
  (∀ i, r i 0 = 0 ∧ r 0 i = 0 ∧ r i (Fin.last n) = i.val ∧ r (Fin.last n) i = i.val) ∧
  ∀ i j k, r i j ≤ r k j + max 0 ((i.val : ℤ) - k.val) ∧
    r i j ≤ r i k + max 0 ((j.val : ℤ) - k.val)

def mixed (r : Grid n) (i j : Fin n) : ℤ :=
  r i.succ j.succ - r i.castSucc j.succ - r i.succ j.castSucc + r i.castSucc j.castSucc

def PermCorner (r : Grid n) : Prop :=
  Rank r ∧ ∃ π : Equiv.Perm (Fin n), ∀ i j, mixed r i j = if π i = j then 1 else 0

def Diamond (r s : Grid n) : Prop :=
  PermCorner r ∧ PermCorner s ∧ ¬ r ≤ s ∧ ¬ s ≤ r ∧
    ∀ t, Rank t → r ⊓ s ≤ t → t ≤ r ⊔ s →
      t = r ⊓ s ∨ t = r ∨ t = s ∨ t = r ⊔ s

variable {L : Type} [Field L]

def a (q x y : L) := q^2 * x^2 - y^2
def b (q x y : L) := q * (x^2 - y^2)
def c (q x y : L) := (q^2 - 1) * x * y

abbrev BitOp (L : Type) := Matrix Bool Bool L
abbrev PairOp (L : Type) := Matrix (Bool × Bool) (Bool × Bool) L

def e (L : Type) [Field L] (s : Bool) : BitOp L :=
  Matrix.of fun i j => if i = s ∧ j = !s then 1 else 0

def h (q : L) (s : Bool) : BitOp L :=
  Matrix.of fun i j => if i = j then (if i = s then q^2 else 1) else 0

def R (q x y : L) : PairOp L :=
  Matrix.of fun o i =>
    if o = i then (if i.1 = i.2 then a q x y else b q x y)
    else if o = i.swap then c q x y else 0

def Affine (q x y : L) (T : PairOp L) : Prop :=
  ∀ s : Bool,
    T * (h q s ⊗ₖ h q s) = (h q s ⊗ₖ h q s) * T ∧
    T * ((q*x) • (e L s ⊗ₖ 1) + y • (h q s ⊗ₖ e L s)) =
      ((q*y) • (1 ⊗ₖ e L s) + x • (e L s ⊗ₖ h q s)) * T ∧
    T * (y • (e L (!s) ⊗ₖ h q (!s)) + (q*x) • (1 ⊗ₖ e L (!s))) =
      (x • (h q (!s) ⊗ₖ e L (!s)) + (q*y) • (e L (!s) ⊗ₖ 1)) * T

def entry (q x y : L) (u v w z : ℤ) : L :=
  R q x y (decide (z-v = 1), decide (v-u = 1)) (decide (w-u = 1), decide (z-w = 1))

def wt (q : L) (x y : Fin n → L) (r : Grid n) : L :=
  ∏ p : Pos n, entry q (x p.1) (y p.2)
    (r p.1.castSucc p.2.castSucc) (r p.1.castSucc p.2.succ)
    (r p.1.succ p.2.castSucc) (r p.1.succ p.2.succ)

def opposite (u v w z : ℤ) : Prop := (u < v ∧ z < w) ∨ (v < u ∧ w < z)

def crossA (r s : Grid n) (p : Pos n) : Prop :=
  opposite (r p.1.castSucc p.2.castSucc) (s p.1.castSucc p.2.castSucc)
    (r p.1.succ p.2.succ) (s p.1.succ p.2.succ)

def crossB (r s : Grid n) (p : Pos n) : Prop :=
  opposite (r p.1.castSucc p.2.succ) (s p.1.castSucc p.2.succ)
    (r p.1.succ p.2.castSucc) (s p.1.succ p.2.castSucc)

open scoped Classical in
noncomputable def factors (r s : Grid n) (f g : Pos n → L) : L :=
  ∏ p : Pos n, if crossA r s p then (f p)^2 else if crossB r s p then (g p)^2 else 1

def ratio (q x y : L) (r s : Grid n) : L :=
  let W := wt q (fun _ : Fin n => x) (fun _ => y)
  W r * W s / (W (r ⊓ s) * W (r ⊔ s))

theorem main :
    (∀ (n : ℕ) (r : Grid n), Rank r →
      (∀ s, Rank s → Rank (r ⊓ s) ∧ Rank (r ⊔ s)) ∧
      ∀ i j, (∃ u, PermCorner u ∧ u ≤ r ∧ u i j = r i j) ∧
        (∃ v, PermCorner v ∧ r ≤ v ∧ v i j = r i j)) ∧
    (∀ (L : Type) [Field L] (q x y : L), Affine q x y (R q x y)) ∧
    (∀ (L : Type) [Field L] (q : L) (n : ℕ) (x y : Fin n → L) (r s : Grid n),
      Rank r → Rank s →
      let W := wt q x y
      let atCell := fun (f : L → L → L → L) (p : Pos n) => f q (x p.1) (y p.2)
      W (r ⊓ s) * W (r ⊔ s) * factors r s (atCell a) (atCell b) =
        W r * W s * factors r s (atCell c) (atCell c)) ∧
    ∃ r s u v : Grid 3, Diamond r s ∧ Diamond u v ∧ r ⊓ s = u ⊔ v ∧
      ∀ (L : Type) [Field L] (q x y : L),
        a q x y * b q x y * c q x y ≠ 0 →
        let A := ratio q x y r s
        let B := ratio q x y u v
        A = (a q x y / c q x y)^2 ∧ B = (b q x y / c q x y)^2 ∧
          (A+B-1)^2 / (A*B) = (q+q⁻¹)^2 := by
  sorry

end OMA.S_mo_353571

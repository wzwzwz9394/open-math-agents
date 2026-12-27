import OMAReductions.R_mo_514705_R1_H2_R1_H2_R1_H2_R2
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
At codimension five, the all-coatom case was proved in the preceding R2.
Here one coatom may be absent. On complements, every set containing its
exceptional coordinate a contains a common partner b. Give a and b weight 2
and the other coordinates weight 3. The five-point incidence inequalities
below hold on the linear relaxation of intersection closure and are checked
from their displayed premises. The pair is fixed across all rank-m supports.
This yields the weighted coordinate inequality for arbitrary nonnegative layer
coefficients. For multiplicative weights, seven present coatoms forced by
other coordinates also suffice, by swapping the largest-weight forced point
into a product. The residual cases have exactly two or three missing coatoms,
or at least four missing coatoms and either one or two through six forced
present coatoms. In the larger regime each coordinate forces at most two other
coordinates, and a three-point support consists of mutually forcing twins.
The one-target regime forms a separate finite-window problem.
When there are no forced present coatoms, a sufficiently large maximal core is
pointwise good. Otherwise the active points partition into disjoint atoms.
Counting one representative per atom reduces each window to the
all-singleton inequality on at most five points.
For each forcing pair a,b in the remaining case, count all exchange partners
i≠a of weight at most x_b and count those with a present coatom four more
times. Their total is at most 31. The two nonnegative swap sums prove the
coordinate inequality at a whenever the total reaches 32.
-/

namespace OMA.FivePartner
open Finset
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem local_score (D : Finset (Finset (Fin 5))) (a b : Option (Fin 5))
    (hsep : ∀ k, a=some k → b≠some k) (bot : ∅∈D) (sing : ∀ i, a≠some i → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D) (forces : ∀ X∈D,∀ i, a=some i → i∈X → ∃ j∈X,b=some j) :
    0 ≤ ∑ T∈D, ∑ i : Fin 5, (if a=some i ∨ b=some i then (2:ℤ) else 3)*(if i∈T then -1 else 1) := by
  let mask (s : ℕ) : Finset (Fin 5) := univ.filter (fun i => s.testBit i.val)
  let v (D : Finset (Finset (Fin 5))) (s : ℕ) : ℤ := if mask s∈D then 1 else 0
  let coef (a b : Option (Fin 5)) (s : ℕ) : ℤ :=
    ∑ i : Fin 5, (if a=some i ∨ b=some i then (2:ℤ) else 3)*(if i∈mask s then -1 else 1)
  have expand (D : Finset (Finset (Fin 5))) (a b : Option (Fin 5)) :
      (∑ T∈D, ∑ i : Fin 5, (if a=some i ∨ b=some i then (2:ℤ) else 3)*
            (if i∈T then -1 else 1)) = ∑ s∈range 32, coef a b s*v D s := by
    have bij : ∀ s∈range 32, ∀ t∈range 32, mask s=mask t → s=t := by decide +kernel
    have total : (range 32).image mask = (univ : Finset (Finset (Fin 5))) := by decide +kernel
    let f (T : Finset (Fin 5)) := ∑ i : Fin 5, (if a=some i ∨ b=some i then (2:ℤ) else 3)*
            (if i∈T then -1 else 1)
    change (∑ T∈D, f T) = _
    calc _ = ∑ T : Finset (Fin 5), if T∈D then f T else 0 := by rw [← sum_filter];simp
         _ = ∑ s∈range 32, if mask s∈D then f (mask s) else 0 := by
            rw [←total,sum_image (fun s hs t ht he => bij s hs t ht he)]
         _ = _ := sum_congr rfl fun s _ => by by_cases h : mask s∈D <;> simp [h,v,f,coef]

  have vlo (D : Finset (Finset (Fin 5))) (s : ℕ) : 0 ≤ v D s := by dsimp only [v]; split <;> decide
  have vhi (D : Finset (Finset (Fin 5))) (s : ℕ) : v D s ≤ 1 := by dsimp only [v]; split <;> decide
  have vbot (D : Finset (Finset (Fin 5))) (bot : ∅∈D) : 1 ≤ v D 0 := by
    simp [v,show mask 0=∅ by decide,bot]
  have vsing (D : Finset (Finset (Fin 5))) (a : Option (Fin 5))
      (sing : ∀ i, a≠some i → {i}∈D) (i : Fin 5) (hi : a≠some i) : 1≤v D (2^i.val) := by
    have eq : ∀ j : Fin 5, mask (2^j.val)={j} := by decide +kernel
    simp [v,eq,sing i hi]
  have vzero (D : Finset (Finset (Fin 5))) (a b : Option (Fin 5))
      (forces : ∀ X∈D,∀ i, a=some i → i∈X → ∃ j∈X,b=some j) (s : ℕ)
      (absent : ∃ i, a=some i ∧ i∈mask s ∧ ∀ j∈mask s, b≠some j) : v D s ≤ 0 := by
    obtain ⟨i,hi,hm,hn⟩ := absent
    have h : mask s∉D := by
      intro hc
      obtain ⟨j,hj,e⟩ := forces _ hc i hi hm
      exact hn j hj e
    simp [v,h]
  have vmeet (D : Finset (Finset (Fin 5))) (closed : ∀ X∈D,∀Y∈D,X∩Y∈D) (s t : ℕ) :
      v D s + v D t ≤ 1 + v D (s &&& t) := by
    have e : mask (s &&& t)= mask s ∩ mask t := by
      ext i; simp [mask,Nat.testBit_and]
    by_cases hs : mask s∈D
    · by_cases ht : mask t∈D
      · simp [v,hs,ht,e,closed _ hs _ ht]
      · have := vlo D (s &&& t); simpa [v,hs,ht] using this
    · have h1 := vlo D (s &&& t)
      have h2 := vhi D t
      simp only [v,hs,if_false] at *
      omega
  have case01 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (0:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (0:Fin 5)) (some (1:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 9, 9, 5, 7, 3, 3, -1, 7, 3, 3, -1, 1, -3, -3, -7, 7, 3, 3, -1, 1, -3, -3, -7, 1, -3, -3, -7, -5, -9, -9, -13]
    have co : ∀ s∈range 32, coef (some (0:Fin 5)) (some (1:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (9:ℤ)*v D 2 + (5:ℤ)*v D 3 + (7:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-5:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have lo1 : 0 ≤ v D 1 := vlo D 1
    have yes2 : 1 ≤ v D 2 := vsing D (some (0:Fin 5)) sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D (some (0:Fin 5)) sing 2 (by decide)
    have lo5 : 0 ≤ v D 5 := vlo D 5
    have yes8 : 1 ≤ v D 8 := vsing D (some (0:Fin 5)) sing 3 (by decide)
    have lo9 : 0 ≤ v D 9 := vlo D 9
    have no13 : v D 13 ≤ 0 := vzero D (some (0:Fin 5)) (some (1:Fin 5)) forces 13 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (0:Fin 5)) sing 4 (by decide)
    have lo17 : 0 ≤ v D 17 := vlo D 17
    have no21 : v D 21 ≤ 0 := vzero D (some (0:Fin 5)) (some (1:Fin 5)) forces 21 (by decide +kernel)
    have no25 : v D 25 ≤ 0 := vzero D (some (0:Fin 5)) (some (1:Fin 5)) forces 25 (by decide +kernel)
    have hi28 : v D 28 ≤ 1 := vhi D 28
    have no29 : v D 29 ≤ 0 := vzero D (some (0:Fin 5)) (some (1:Fin 5)) forces 29 (by decide +kernel)
    have hi30 : v D 30 ≤ 1 := vhi D 30
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
    have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
    have cl23_11 : v D 23 + v D 11 ≤ 1 + v D 3 := vmeet D closed 23 11
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl26_23 : v D 26 + v D 23 ≤ 1 + v D 18 := vmeet D closed 26 23
    have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
    have cl27_14 : v D 27 + v D 14 ≤ 1 + v D 10 := vmeet D closed 27 14
    have cl28_15 : v D 28 + v D 15 ≤ 1 + v D 12 := vmeet D closed 28 15
    have cl28_23 : v D 28 + v D 23 ≤ 1 + v D 20 := vmeet D closed 28 23
    have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
    linarith only [yes0, lo1, yes2, yes4, lo5, yes8, lo9, no13, yes16, lo17, no21, no25, hi28, no29, hi30, hi31, cl19_15, cl22_15, cl23_11, cl23_15, cl26_23, cl27_7, cl27_14, cl28_15, cl28_23, cl28_27]

  have case02 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (0:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (0:Fin 5)) (some (2:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 9, 7, 3, 9, 5, 3, -1, 7, 3, 1, -3, 3, -1, -3, -7, 7, 3, 1, -3, 3, -1, -3, -7, 1, -3, -5, -9, -3, -7, -9, -13]
    have co : ∀ s∈range 32, coef (some (0:Fin 5)) (some (2:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (7:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (5:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (3:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (3:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-5:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have lo1 : 0 ≤ v D 1 := vlo D 1
    have yes2 : 1 ≤ v D 2 := vsing D (some (0:Fin 5)) sing 1 (by decide)
    have lo3 : 0 ≤ v D 3 := vlo D 3
    have yes4 : 1 ≤ v D 4 := vsing D (some (0:Fin 5)) sing 2 (by decide)
    have yes8 : 1 ≤ v D 8 := vsing D (some (0:Fin 5)) sing 3 (by decide)
    have lo9 : 0 ≤ v D 9 := vlo D 9
    have no11 : v D 11 ≤ 0 := vzero D (some (0:Fin 5)) (some (2:Fin 5)) forces 11 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (0:Fin 5)) sing 4 (by decide)
    have lo17 : 0 ≤ v D 17 := vlo D 17
    have no19 : v D 19 ≤ 0 := vzero D (some (0:Fin 5)) (some (2:Fin 5)) forces 19 (by decide +kernel)
    have no25 : v D 25 ≤ 0 := vzero D (some (0:Fin 5)) (some (2:Fin 5)) forces 25 (by decide +kernel)
    have hi26 : v D 26 ≤ 1 := vhi D 26
    have no27 : v D 27 ≤ 0 := vzero D (some (0:Fin 5)) (some (2:Fin 5)) forces 27 (by decide +kernel)
    have hi30 : v D 30 ≤ 1 := vhi D 30
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl21_15 : v D 21 + v D 15 ≤ 1 + v D 5 := vmeet D closed 21 15
    have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
    have cl23_13 : v D 23 + v D 13 ≤ 1 + v D 5 := vmeet D closed 23 13
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl26_15 : v D 26 + v D 15 ≤ 1 + v D 10 := vmeet D closed 26 15
    have cl26_23 : v D 26 + v D 23 ≤ 1 + v D 18 := vmeet D closed 26 23
    have cl28_23 : v D 28 + v D 23 ≤ 1 + v D 20 := vmeet D closed 28 23
    have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
    have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
    have cl29_26 : v D 29 + v D 26 ≤ 1 + v D 24 := vmeet D closed 29 26
    linarith only [yes0, lo1, yes2, lo3, yes4, yes8, lo9, no11, yes16, lo17, no19, no25, hi26, no27, hi30, hi31, cl21_15, cl22_15, cl23_13, cl23_15, cl26_15, cl26_23, cl28_23, cl29_7, cl29_14, cl29_26]

  have case03 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (0:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (0:Fin 5)) (some (3:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 9, 7, 3, 7, 3, 1, -3, 9, 5, 3, -1, 3, -1, -3, -7, 7, 3, 1, -3, 1, -3, -5, -9, 3, -1, -3, -7, -3, -7, -9, -13]
    have co : ∀ s∈range 32, coef (some (0:Fin 5)) (some (3:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (7:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (3:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (5:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (3:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-5:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have lo1 : 0 ≤ v D 1 := vlo D 1
    have yes2 : 1 ≤ v D 2 := vsing D (some (0:Fin 5)) sing 1 (by decide)
    have lo3 : 0 ≤ v D 3 := vlo D 3
    have yes4 : 1 ≤ v D 4 := vsing D (some (0:Fin 5)) sing 2 (by decide)
    have lo5 : 0 ≤ v D 5 := vlo D 5
    have no7 : v D 7 ≤ 0 := vzero D (some (0:Fin 5)) (some (3:Fin 5)) forces 7 (by decide +kernel)
    have yes8 : 1 ≤ v D 8 := vsing D (some (0:Fin 5)) sing 3 (by decide)
    have yes16 : 1 ≤ v D 16 := vsing D (some (0:Fin 5)) sing 4 (by decide)
    have lo17 : 0 ≤ v D 17 := vlo D 17
    have no19 : v D 19 ≤ 0 := vzero D (some (0:Fin 5)) (some (3:Fin 5)) forces 19 (by decide +kernel)
    have no21 : v D 21 ≤ 0 := vzero D (some (0:Fin 5)) (some (3:Fin 5)) forces 21 (by decide +kernel)
    have hi22 : v D 22 ≤ 1 := vhi D 22
    have no23 : v D 23 ≤ 0 := vzero D (some (0:Fin 5)) (some (3:Fin 5)) forces 23 (by decide +kernel)
    have hi30 : v D 30 ≤ 1 := vhi D 30
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
    have cl25_15 : v D 25 + v D 15 ≤ 1 + v D 9 := vmeet D closed 25 15
    have cl26_15 : v D 26 + v D 15 ≤ 1 + v D 10 := vmeet D closed 26 15
    have cl27_13 : v D 27 + v D 13 ≤ 1 + v D 9 := vmeet D closed 27 13
    have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
    have cl27_22 : v D 27 + v D 22 ≤ 1 + v D 18 := vmeet D closed 27 22
    have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
    have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
    have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
    have cl29_22 : v D 29 + v D 22 ≤ 1 + v D 20 := vmeet D closed 29 22
    linarith only [yes0, lo1, yes2, lo3, yes4, lo5, no7, yes8, yes16, lo17, no19, no21, hi22, no23, hi30, hi31, cl22_15, cl25_15, cl26_15, cl27_13, cl27_15, cl27_22, cl28_27, cl29_11, cl29_14, cl29_22]

  have case04 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (0:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (0:Fin 5)) (some (4:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 9, 7, 3, 7, 3, 1, -3, 7, 3, 1, -3, 1, -3, -5, -9, 9, 5, 3, -1, 3, -1, -3, -7, 3, -1, -3, -7, -3, -7, -9, -13]
    have co : ∀ s∈range 32, coef (some (0:Fin 5)) (some (4:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (7:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (3:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (7:ℤ)*v D 8 + (3:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-5:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (5:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have lo1 : 0 ≤ v D 1 := vlo D 1
    have yes2 : 1 ≤ v D 2 := vsing D (some (0:Fin 5)) sing 1 (by decide)
    have lo3 : 0 ≤ v D 3 := vlo D 3
    have yes4 : 1 ≤ v D 4 := vsing D (some (0:Fin 5)) sing 2 (by decide)
    have lo5 : 0 ≤ v D 5 := vlo D 5
    have no7 : v D 7 ≤ 0 := vzero D (some (0:Fin 5)) (some (4:Fin 5)) forces 7 (by decide +kernel)
    have yes8 : 1 ≤ v D 8 := vsing D (some (0:Fin 5)) sing 3 (by decide)
    have lo9 : 0 ≤ v D 9 := vlo D 9
    have no11 : v D 11 ≤ 0 := vzero D (some (0:Fin 5)) (some (4:Fin 5)) forces 11 (by decide +kernel)
    have no13 : v D 13 ≤ 0 := vzero D (some (0:Fin 5)) (some (4:Fin 5)) forces 13 (by decide +kernel)
    have hi14 : v D 14 ≤ 1 := vhi D 14
    have no15 : v D 15 ≤ 0 := vzero D (some (0:Fin 5)) (some (4:Fin 5)) forces 15 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (0:Fin 5)) sing 4 (by decide)
    have hi30 : v D 30 ≤ 1 := vhi D 30
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl23_14 : v D 23 + v D 14 ≤ 1 + v D 6 := vmeet D closed 23 14
    have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
    have cl27_14 : v D 27 + v D 14 ≤ 1 + v D 10 := vmeet D closed 27 14
    have cl27_21 : v D 27 + v D 21 ≤ 1 + v D 17 := vmeet D closed 27 21
    have cl27_23 : v D 27 + v D 23 ≤ 1 + v D 19 := vmeet D closed 27 23
    have cl28_26 : v D 28 + v D 26 ≤ 1 + v D 24 := vmeet D closed 28 26
    have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
    have cl29_19 : v D 29 + v D 19 ≤ 1 + v D 17 := vmeet D closed 29 19
    have cl29_22 : v D 29 + v D 22 ≤ 1 + v D 20 := vmeet D closed 29 22
    have cl30_19 : v D 30 + v D 19 ≤ 1 + v D 18 := vmeet D closed 30 19
    linarith only [yes0, lo1, yes2, lo3, yes4, lo5, no7, yes8, lo9, no11, no13, hi14, no15, yes16, hi30, hi31, cl23_14, cl25_23, cl27_14, cl27_21, cl27_23, cl28_26, cl29_14, cl29_19, cl29_22, cl30_19]

  have case05 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (0:Fin 5))≠some i → {i}∈D)
      (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,none=some j) :
      0 ≤ ∑ s∈range 32, coef (some (0:Fin 5)) none s*v D s := by
    let W : List ℤ := [14, 10, 8, 4, 8, 4, 2, -2, 8, 4, 2, -2, 2, -2, -4, -8, 8, 4, 2, -2, 2, -2, -4, -8, 2, -2, -4, -8, -4, -8, -10, -14]
    have co : ∀ s∈range 32, coef (some (0:Fin 5)) none s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (14:ℤ)*v D 0 + (10:ℤ)*v D 1 + (8:ℤ)*v D 2 + (4:ℤ)*v D 3 + (8:ℤ)*v D 4 + (4:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (4:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (4:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-10:ℤ)*v D 30 + (-14:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have lo1 : 0 ≤ v D 1 := vlo D 1
    have yes2 : 1 ≤ v D 2 := vsing D (some (0:Fin 5)) sing 1 (by decide)
    have lo3 : 0 ≤ v D 3 := vlo D 3
    have yes4 : 1 ≤ v D 4 := vsing D (some (0:Fin 5)) sing 2 (by decide)
    have lo5 : 0 ≤ v D 5 := vlo D 5
    have lo6 : 0 ≤ v D 6 := vlo D 6
    have no7 : v D 7 ≤ 0 := vzero D (some (0:Fin 5)) none forces 7 (by decide +kernel)
    have yes8 : 1 ≤ v D 8 := vsing D (some (0:Fin 5)) sing 3 (by decide)
    have lo9 : 0 ≤ v D 9 := vlo D 9
    have lo10 : 0 ≤ v D 10 := vlo D 10
    have no11 : v D 11 ≤ 0 := vzero D (some (0:Fin 5)) none forces 11 (by decide +kernel)
    have lo12 : 0 ≤ v D 12 := vlo D 12
    have no13 : v D 13 ≤ 0 := vzero D (some (0:Fin 5)) none forces 13 (by decide +kernel)
    have hi14 : v D 14 ≤ 1 := vhi D 14
    have no15 : v D 15 ≤ 0 := vzero D (some (0:Fin 5)) none forces 15 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (0:Fin 5)) sing 4 (by decide)
    have lo17 : 0 ≤ v D 17 := vlo D 17
    have lo18 : 0 ≤ v D 18 := vlo D 18
    have no19 : v D 19 ≤ 0 := vzero D (some (0:Fin 5)) none forces 19 (by decide +kernel)
    have lo20 : 0 ≤ v D 20 := vlo D 20
    have no21 : v D 21 ≤ 0 := vzero D (some (0:Fin 5)) none forces 21 (by decide +kernel)
    have hi22 : v D 22 ≤ 1 := vhi D 22
    have no23 : v D 23 ≤ 0 := vzero D (some (0:Fin 5)) none forces 23 (by decide +kernel)
    have lo24 : 0 ≤ v D 24 := vlo D 24
    have no25 : v D 25 ≤ 0 := vzero D (some (0:Fin 5)) none forces 25 (by decide +kernel)
    have hi26 : v D 26 ≤ 1 := vhi D 26
    have no27 : v D 27 ≤ 0 := vzero D (some (0:Fin 5)) none forces 27 (by decide +kernel)
    have hi28 : v D 28 ≤ 1 := vhi D 28
    have no29 : v D 29 ≤ 0 := vzero D (some (0:Fin 5)) none forces 29 (by decide +kernel)
    have hi30 : v D 30 ≤ 1 := vhi D 30
    have no31 : v D 31 ≤ 0 := vzero D (some (0:Fin 5)) none forces 31 (by decide +kernel)
    linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no7, yes8, lo9, lo10, no11, lo12, no13, hi14, no15, yes16, lo17, lo18, no19, lo20, no21, hi22, no23, lo24, no25, hi26, no27, hi28, no29, hi30, no31]

  have case10 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (1:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (1:Fin 5)) (some (0:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 9, 9, 5, 7, 3, 3, -1, 7, 3, 3, -1, 1, -3, -3, -7, 7, 3, 3, -1, 1, -3, -3, -7, 1, -3, -3, -7, -5, -9, -9, -13]
    have co : ∀ s∈range 32, coef (some (1:Fin 5)) (some (0:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (9:ℤ)*v D 2 + (5:ℤ)*v D 3 + (7:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-5:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (1:Fin 5)) sing 0 (by decide)
    have lo2 : 0 ≤ v D 2 := vlo D 2
    have yes4 : 1 ≤ v D 4 := vsing D (some (1:Fin 5)) sing 2 (by decide)
    have lo6 : 0 ≤ v D 6 := vlo D 6
    have yes8 : 1 ≤ v D 8 := vsing D (some (1:Fin 5)) sing 3 (by decide)
    have lo10 : 0 ≤ v D 10 := vlo D 10
    have no14 : v D 14 ≤ 0 := vzero D (some (1:Fin 5)) (some (0:Fin 5)) forces 14 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (1:Fin 5)) sing 4 (by decide)
    have lo18 : 0 ≤ v D 18 := vlo D 18
    have no22 : v D 22 ≤ 0 := vzero D (some (1:Fin 5)) (some (0:Fin 5)) forces 22 (by decide +kernel)
    have no26 : v D 26 ≤ 0 := vzero D (some (1:Fin 5)) (some (0:Fin 5)) forces 26 (by decide +kernel)
    have hi28 : v D 28 ≤ 1 := vhi D 28
    have hi29 : v D 29 ≤ 1 := vhi D 29
    have no30 : v D 30 ≤ 0 := vzero D (some (1:Fin 5)) (some (0:Fin 5)) forces 30 (by decide +kernel)
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
    have cl21_15 : v D 21 + v D 15 ≤ 1 + v D 5 := vmeet D closed 21 15
    have cl23_11 : v D 23 + v D 11 ≤ 1 + v D 3 := vmeet D closed 23 11
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
    have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
    have cl27_13 : v D 27 + v D 13 ≤ 1 + v D 9 := vmeet D closed 27 13
    have cl28_15 : v D 28 + v D 15 ≤ 1 + v D 12 := vmeet D closed 28 15
    have cl28_23 : v D 28 + v D 23 ≤ 1 + v D 20 := vmeet D closed 28 23
    have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
    linarith only [yes0, yes1, lo2, yes4, lo6, yes8, lo10, no14, yes16, lo18, no22, no26, hi28, hi29, no30, hi31, cl19_15, cl21_15, cl23_11, cl23_15, cl25_23, cl27_7, cl27_13, cl28_15, cl28_23, cl28_27]

  have case12 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (1:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (1:Fin 5)) (some (2:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 7, 9, 3, 9, 3, 5, -1, 7, 1, 3, -3, 3, -3, -1, -7, 7, 1, 3, -3, 3, -3, -1, -7, 1, -5, -3, -9, -3, -9, -7, -13]
    have co : ∀ s∈range 32, coef (some (1:Fin 5)) (some (2:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (5:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (1:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (1:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-5:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (1:Fin 5)) sing 0 (by decide)
    have lo2 : 0 ≤ v D 2 := vlo D 2
    have lo3 : 0 ≤ v D 3 := vlo D 3
    have yes4 : 1 ≤ v D 4 := vsing D (some (1:Fin 5)) sing 2 (by decide)
    have yes8 : 1 ≤ v D 8 := vsing D (some (1:Fin 5)) sing 3 (by decide)
    have lo10 : 0 ≤ v D 10 := vlo D 10
    have no11 : v D 11 ≤ 0 := vzero D (some (1:Fin 5)) (some (2:Fin 5)) forces 11 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (1:Fin 5)) sing 4 (by decide)
    have lo18 : 0 ≤ v D 18 := vlo D 18
    have no19 : v D 19 ≤ 0 := vzero D (some (1:Fin 5)) (some (2:Fin 5)) forces 19 (by decide +kernel)
    have hi25 : v D 25 ≤ 1 := vhi D 25
    have no26 : v D 26 ≤ 0 := vzero D (some (1:Fin 5)) (some (2:Fin 5)) forces 26 (by decide +kernel)
    have no27 : v D 27 ≤ 0 := vzero D (some (1:Fin 5)) (some (2:Fin 5)) forces 27 (by decide +kernel)
    have hi29 : v D 29 ≤ 1 := vhi D 29
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl21_15 : v D 21 + v D 15 ≤ 1 + v D 5 := vmeet D closed 21 15
    have cl23_14 : v D 23 + v D 14 ≤ 1 + v D 6 := vmeet D closed 23 14
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl25_15 : v D 25 + v D 15 ≤ 1 + v D 9 := vmeet D closed 25 15
    have cl25_21 : v D 25 + v D 21 ≤ 1 + v D 17 := vmeet D closed 25 21
    have cl28_23 : v D 28 + v D 23 ≤ 1 + v D 20 := vmeet D closed 28 23
    have cl28_25 : v D 28 + v D 25 ≤ 1 + v D 24 := vmeet D closed 28 25
    have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
    have cl29_22 : v D 29 + v D 22 ≤ 1 + v D 20 := vmeet D closed 29 22
    have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
    have cl30_13 : v D 30 + v D 13 ≤ 1 + v D 12 := vmeet D closed 30 13
    linarith only [yes0, yes1, lo2, lo3, yes4, yes8, lo10, no11, yes16, lo18, no19, hi25, no26, no27, hi29, hi31, cl21_15, cl23_14, cl23_15, cl25_15, cl25_21, cl28_23, cl28_25, cl29_7, cl29_22, cl30_7, cl30_13]

  have case13 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (1:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (1:Fin 5)) (some (3:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 7, 9, 3, 7, 1, 3, -3, 9, 3, 5, -1, 3, -3, -1, -7, 7, 1, 3, -3, 1, -5, -3, -9, 3, -3, -1, -7, -3, -9, -7, -13]
    have co : ∀ s∈range 32, coef (some (1:Fin 5)) (some (3:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (1:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (5:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (1:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-5:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (1:Fin 5)) sing 0 (by decide)
    have lo2 : 0 ≤ v D 2 := vlo D 2
    have lo3 : 0 ≤ v D 3 := vlo D 3
    have yes4 : 1 ≤ v D 4 := vsing D (some (1:Fin 5)) sing 2 (by decide)
    have lo6 : 0 ≤ v D 6 := vlo D 6
    have no7 : v D 7 ≤ 0 := vzero D (some (1:Fin 5)) (some (3:Fin 5)) forces 7 (by decide +kernel)
    have yes8 : 1 ≤ v D 8 := vsing D (some (1:Fin 5)) sing 3 (by decide)
    have yes16 : 1 ≤ v D 16 := vsing D (some (1:Fin 5)) sing 4 (by decide)
    have lo18 : 0 ≤ v D 18 := vlo D 18
    have no19 : v D 19 ≤ 0 := vzero D (some (1:Fin 5)) (some (3:Fin 5)) forces 19 (by decide +kernel)
    have hi21 : v D 21 ≤ 1 := vhi D 21
    have no22 : v D 22 ≤ 0 := vzero D (some (1:Fin 5)) (some (3:Fin 5)) forces 22 (by decide +kernel)
    have no23 : v D 23 ≤ 0 := vzero D (some (1:Fin 5)) (some (3:Fin 5)) forces 23 (by decide +kernel)
    have hi29 : v D 29 ≤ 1 := vhi D 29
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl21_13 : v D 21 + v D 13 ≤ 1 + v D 5 := vmeet D closed 21 13
    have cl25_13 : v D 25 + v D 13 ≤ 1 + v D 9 := vmeet D closed 25 13
    have cl27_13 : v D 27 + v D 13 ≤ 1 + v D 9 := vmeet D closed 27 13
    have cl27_14 : v D 27 + v D 14 ≤ 1 + v D 10 := vmeet D closed 27 14
    have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
    have cl27_21 : v D 27 + v D 21 ≤ 1 + v D 17 := vmeet D closed 27 21
    have cl28_21 : v D 28 + v D 21 ≤ 1 + v D 20 := vmeet D closed 28 21
    have cl28_25 : v D 28 + v D 25 ≤ 1 + v D 24 := vmeet D closed 28 25
    have cl29_15 : v D 29 + v D 15 ≤ 1 + v D 13 := vmeet D closed 29 15
    have cl29_26 : v D 29 + v D 26 ≤ 1 + v D 24 := vmeet D closed 29 26
    have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
    have cl30_13 : v D 30 + v D 13 ≤ 1 + v D 12 := vmeet D closed 30 13
    linarith only [yes0, yes1, lo2, lo3, yes4, lo6, no7, yes8, yes16, lo18, no19, hi21, no22, no23, hi29, hi31, cl21_13, cl25_13, cl27_13, cl27_14, cl27_15, cl27_21, cl28_21, cl28_25, cl29_15, cl29_26, cl30_11, cl30_13]

  have case14 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (1:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (1:Fin 5)) (some (4:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 7, 9, 3, 7, 1, 3, -3, 7, 1, 3, -3, 1, -5, -3, -9, 9, 3, 5, -1, 3, -3, -1, -7, 3, -3, -1, -7, -3, -9, -7, -13]
    have co : ∀ s∈range 32, coef (some (1:Fin 5)) (some (4:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (1:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (7:ℤ)*v D 8 + (1:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-5:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (5:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (1:Fin 5)) sing 0 (by decide)
    have lo2 : 0 ≤ v D 2 := vlo D 2
    have lo3 : 0 ≤ v D 3 := vlo D 3
    have yes4 : 1 ≤ v D 4 := vsing D (some (1:Fin 5)) sing 2 (by decide)
    have lo6 : 0 ≤ v D 6 := vlo D 6
    have no7 : v D 7 ≤ 0 := vzero D (some (1:Fin 5)) (some (4:Fin 5)) forces 7 (by decide +kernel)
    have yes8 : 1 ≤ v D 8 := vsing D (some (1:Fin 5)) sing 3 (by decide)
    have lo10 : 0 ≤ v D 10 := vlo D 10
    have no11 : v D 11 ≤ 0 := vzero D (some (1:Fin 5)) (some (4:Fin 5)) forces 11 (by decide +kernel)
    have hi13 : v D 13 ≤ 1 := vhi D 13
    have no14 : v D 14 ≤ 0 := vzero D (some (1:Fin 5)) (some (4:Fin 5)) forces 14 (by decide +kernel)
    have no15 : v D 15 ≤ 0 := vzero D (some (1:Fin 5)) (some (4:Fin 5)) forces 15 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (1:Fin 5)) sing 4 (by decide)
    have hi29 : v D 29 ≤ 1 := vhi D 29
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl23_13 : v D 23 + v D 13 ≤ 1 + v D 5 := vmeet D closed 23 13
    have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
    have cl27_13 : v D 27 + v D 13 ≤ 1 + v D 9 := vmeet D closed 27 13
    have cl27_21 : v D 27 + v D 21 ≤ 1 + v D 17 := vmeet D closed 27 21
    have cl27_23 : v D 27 + v D 23 ≤ 1 + v D 19 := vmeet D closed 27 23
    have cl28_13 : v D 28 + v D 13 ≤ 1 + v D 12 := vmeet D closed 28 13
    have cl28_25 : v D 28 + v D 25 ≤ 1 + v D 24 := vmeet D closed 28 25
    have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
    have cl29_22 : v D 29 + v D 22 ≤ 1 + v D 20 := vmeet D closed 29 22
    have cl29_26 : v D 29 + v D 26 ≤ 1 + v D 24 := vmeet D closed 29 26
    have cl30_19 : v D 30 + v D 19 ≤ 1 + v D 18 := vmeet D closed 30 19
    have cl30_21 : v D 30 + v D 21 ≤ 1 + v D 20 := vmeet D closed 30 21
    linarith only [yes0, yes1, lo2, lo3, yes4, lo6, no7, yes8, lo10, no11, hi13, no14, no15, yes16, hi29, hi31, cl23_13, cl25_23, cl27_13, cl27_21, cl27_23, cl28_13, cl28_25, cl28_27, cl29_22, cl29_26, cl30_19, cl30_21]

  have case15 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (1:Fin 5))≠some i → {i}∈D)
      (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,none=some j) :
      0 ≤ ∑ s∈range 32, coef (some (1:Fin 5)) none s*v D s := by
    let W : List ℤ := [14, 8, 10, 4, 8, 2, 4, -2, 8, 2, 4, -2, 2, -4, -2, -8, 8, 2, 4, -2, 2, -4, -2, -8, 2, -4, -2, -8, -4, -10, -8, -14]
    have co : ∀ s∈range 32, coef (some (1:Fin 5)) none s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (10:ℤ)*v D 2 + (4:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (4:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (4:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-4:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (4:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-4:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-4:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-10:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (1:Fin 5)) sing 0 (by decide)
    have lo2 : 0 ≤ v D 2 := vlo D 2
    have lo3 : 0 ≤ v D 3 := vlo D 3
    have yes4 : 1 ≤ v D 4 := vsing D (some (1:Fin 5)) sing 2 (by decide)
    have lo5 : 0 ≤ v D 5 := vlo D 5
    have lo6 : 0 ≤ v D 6 := vlo D 6
    have no7 : v D 7 ≤ 0 := vzero D (some (1:Fin 5)) none forces 7 (by decide +kernel)
    have yes8 : 1 ≤ v D 8 := vsing D (some (1:Fin 5)) sing 3 (by decide)
    have lo9 : 0 ≤ v D 9 := vlo D 9
    have lo10 : 0 ≤ v D 10 := vlo D 10
    have no11 : v D 11 ≤ 0 := vzero D (some (1:Fin 5)) none forces 11 (by decide +kernel)
    have lo12 : 0 ≤ v D 12 := vlo D 12
    have hi13 : v D 13 ≤ 1 := vhi D 13
    have no14 : v D 14 ≤ 0 := vzero D (some (1:Fin 5)) none forces 14 (by decide +kernel)
    have no15 : v D 15 ≤ 0 := vzero D (some (1:Fin 5)) none forces 15 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (1:Fin 5)) sing 4 (by decide)
    have lo17 : 0 ≤ v D 17 := vlo D 17
    have lo18 : 0 ≤ v D 18 := vlo D 18
    have no19 : v D 19 ≤ 0 := vzero D (some (1:Fin 5)) none forces 19 (by decide +kernel)
    have lo20 : 0 ≤ v D 20 := vlo D 20
    have hi21 : v D 21 ≤ 1 := vhi D 21
    have no22 : v D 22 ≤ 0 := vzero D (some (1:Fin 5)) none forces 22 (by decide +kernel)
    have no23 : v D 23 ≤ 0 := vzero D (some (1:Fin 5)) none forces 23 (by decide +kernel)
    have lo24 : 0 ≤ v D 24 := vlo D 24
    have hi25 : v D 25 ≤ 1 := vhi D 25
    have no26 : v D 26 ≤ 0 := vzero D (some (1:Fin 5)) none forces 26 (by decide +kernel)
    have no27 : v D 27 ≤ 0 := vzero D (some (1:Fin 5)) none forces 27 (by decide +kernel)
    have hi28 : v D 28 ≤ 1 := vhi D 28
    have hi29 : v D 29 ≤ 1 := vhi D 29
    have no30 : v D 30 ≤ 0 := vzero D (some (1:Fin 5)) none forces 30 (by decide +kernel)
    have no31 : v D 31 ≤ 0 := vzero D (some (1:Fin 5)) none forces 31 (by decide +kernel)
    linarith only [yes0, yes1, lo2, lo3, yes4, lo5, lo6, no7, yes8, lo9, lo10, no11, lo12, hi13, no14, no15, yes16, lo17, lo18, no19, lo20, hi21, no22, no23, lo24, hi25, no26, no27, hi28, hi29, no30, no31]

  have case20 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (2:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (2:Fin 5)) (some (0:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 9, 7, 3, 9, 5, 3, -1, 7, 3, 1, -3, 3, -1, -3, -7, 7, 3, 1, -3, 3, -1, -3, -7, 1, -3, -5, -9, -3, -7, -9, -13]
    have co : ∀ s∈range 32, coef (some (2:Fin 5)) (some (0:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (7:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (5:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (3:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (3:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-5:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (2:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (2:Fin 5)) sing 1 (by decide)
    have lo4 : 0 ≤ v D 4 := vlo D 4
    have lo6 : 0 ≤ v D 6 := vlo D 6
    have yes8 : 1 ≤ v D 8 := vsing D (some (2:Fin 5)) sing 3 (by decide)
    have lo12 : 0 ≤ v D 12 := vlo D 12
    have no14 : v D 14 ≤ 0 := vzero D (some (2:Fin 5)) (some (0:Fin 5)) forces 14 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (2:Fin 5)) sing 4 (by decide)
    have lo20 : 0 ≤ v D 20 := vlo D 20
    have no22 : v D 22 ≤ 0 := vzero D (some (2:Fin 5)) (some (0:Fin 5)) forces 22 (by decide +kernel)
    have hi26 : v D 26 ≤ 1 := vhi D 26
    have hi27 : v D 27 ≤ 1 := vhi D 27
    have no28 : v D 28 ≤ 0 := vzero D (some (2:Fin 5)) (some (0:Fin 5)) forces 28 (by decide +kernel)
    have no30 : v D 30 ≤ 0 := vzero D (some (2:Fin 5)) (some (0:Fin 5)) forces 30 (by decide +kernel)
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl21_15 : v D 21 + v D 15 ≤ 1 + v D 5 := vmeet D closed 21 15
    have cl23_11 : v D 23 + v D 11 ≤ 1 + v D 3 := vmeet D closed 23 11
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl25_15 : v D 25 + v D 15 ≤ 1 + v D 9 := vmeet D closed 25 15
    have cl26_11 : v D 26 + v D 11 ≤ 1 + v D 10 := vmeet D closed 26 11
    have cl26_23 : v D 26 + v D 23 ≤ 1 + v D 18 := vmeet D closed 26 23
    have cl26_25 : v D 26 + v D 25 ≤ 1 + v D 24 := vmeet D closed 26 25
    have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
    have cl27_13 : v D 27 + v D 13 ≤ 1 + v D 9 := vmeet D closed 27 13
    have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
    have cl29_19 : v D 29 + v D 19 ≤ 1 + v D 17 := vmeet D closed 29 19
    linarith only [yes0, yes1, yes2, lo4, lo6, yes8, lo12, no14, yes16, lo20, no22, hi26, hi27, no28, no30, hi31, cl21_15, cl23_11, cl23_15, cl25_15, cl26_11, cl26_23, cl26_25, cl27_7, cl27_13, cl29_7, cl29_19]

  have case21 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (2:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (2:Fin 5)) (some (1:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 7, 9, 3, 9, 3, 5, -1, 7, 1, 3, -3, 3, -3, -1, -7, 7, 1, 3, -3, 3, -3, -1, -7, 1, -5, -3, -9, -3, -9, -7, -13]
    have co : ∀ s∈range 32, coef (some (2:Fin 5)) (some (1:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (5:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (1:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (1:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-5:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (2:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (2:Fin 5)) sing 1 (by decide)
    have lo4 : 0 ≤ v D 4 := vlo D 4
    have lo5 : 0 ≤ v D 5 := vlo D 5
    have yes8 : 1 ≤ v D 8 := vsing D (some (2:Fin 5)) sing 3 (by decide)
    have lo12 : 0 ≤ v D 12 := vlo D 12
    have no13 : v D 13 ≤ 0 := vzero D (some (2:Fin 5)) (some (1:Fin 5)) forces 13 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (2:Fin 5)) sing 4 (by decide)
    have lo20 : 0 ≤ v D 20 := vlo D 20
    have no21 : v D 21 ≤ 0 := vzero D (some (2:Fin 5)) (some (1:Fin 5)) forces 21 (by decide +kernel)
    have hi25 : v D 25 ≤ 1 := vhi D 25
    have hi27 : v D 27 ≤ 1 := vhi D 27
    have no28 : v D 28 ≤ 0 := vzero D (some (2:Fin 5)) (some (1:Fin 5)) forces 28 (by decide +kernel)
    have no29 : v D 29 ≤ 0 := vzero D (some (2:Fin 5)) (some (1:Fin 5)) forces 29 (by decide +kernel)
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
    have cl23_11 : v D 23 + v D 11 ≤ 1 + v D 3 := vmeet D closed 23 11
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl25_11 : v D 25 + v D 11 ≤ 1 + v D 9 := vmeet D closed 25 11
    have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
    have cl26_15 : v D 26 + v D 15 ≤ 1 + v D 10 := vmeet D closed 26 15
    have cl26_25 : v D 26 + v D 25 ≤ 1 + v D 24 := vmeet D closed 26 25
    have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
    have cl27_14 : v D 27 + v D 14 ≤ 1 + v D 10 := vmeet D closed 27 14
    have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
    have cl30_19 : v D 30 + v D 19 ≤ 1 + v D 18 := vmeet D closed 30 19
    linarith only [yes0, yes1, yes2, lo4, lo5, yes8, lo12, no13, yes16, lo20, no21, hi25, hi27, no28, no29, hi31, cl22_15, cl23_11, cl23_15, cl25_11, cl25_23, cl26_15, cl26_25, cl27_7, cl27_14, cl30_7, cl30_19]

  have case23 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (2:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (2:Fin 5)) (some (3:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 7, 7, 1, 9, 3, 3, -3, 9, 3, 3, -3, 5, -1, -1, -7, 7, 1, 1, -5, 3, -3, -3, -9, 3, -3, -3, -9, -1, -7, -7, -13]
    have co : ∀ s∈range 32, coef (some (2:Fin 5)) (some (3:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (7:ℤ)*v D 2 + (1:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (5:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (1:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-5:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-1:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (2:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (2:Fin 5)) sing 1 (by decide)
    have lo4 : 0 ≤ v D 4 := vlo D 4
    have lo5 : 0 ≤ v D 5 := vlo D 5
    have lo6 : 0 ≤ v D 6 := vlo D 6
    have no7 : v D 7 ≤ 0 := vzero D (some (2:Fin 5)) (some (3:Fin 5)) forces 7 (by decide +kernel)
    have yes8 : 1 ≤ v D 8 := vsing D (some (2:Fin 5)) sing 3 (by decide)
    have yes16 : 1 ≤ v D 16 := vsing D (some (2:Fin 5)) sing 4 (by decide)
    have hi19 : v D 19 ≤ 1 := vhi D 19
    have lo20 : 0 ≤ v D 20 := vlo D 20
    have no21 : v D 21 ≤ 0 := vzero D (some (2:Fin 5)) (some (3:Fin 5)) forces 21 (by decide +kernel)
    have no22 : v D 22 ≤ 0 := vzero D (some (2:Fin 5)) (some (3:Fin 5)) forces 22 (by decide +kernel)
    have no23 : v D 23 ≤ 0 := vzero D (some (2:Fin 5)) (some (3:Fin 5)) forces 23 (by decide +kernel)
    have hi27 : v D 27 ≤ 1 := vhi D 27
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl19_11 : v D 19 + v D 11 ≤ 1 + v D 3 := vmeet D closed 19 11
    have cl25_11 : v D 25 + v D 11 ≤ 1 + v D 9 := vmeet D closed 25 11
    have cl26_19 : v D 26 + v D 19 ≤ 1 + v D 18 := vmeet D closed 26 19
    have cl26_25 : v D 26 + v D 25 ≤ 1 + v D 24 := vmeet D closed 26 25
    have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
    have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
    have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
    have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
    have cl29_15 : v D 29 + v D 15 ≤ 1 + v D 13 := vmeet D closed 29 15
    have cl29_19 : v D 29 + v D 19 ≤ 1 + v D 17 := vmeet D closed 29 19
    have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
    have cl30_13 : v D 30 + v D 13 ≤ 1 + v D 12 := vmeet D closed 30 13
    linarith only [yes0, yes1, yes2, lo4, lo5, lo6, no7, yes8, yes16, hi19, lo20, no21, no22, no23, hi27, hi31, cl19_11, cl25_11, cl26_19, cl26_25, cl27_15, cl28_27, cl29_11, cl29_14, cl29_15, cl29_19, cl30_11, cl30_13]

  have case24 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (2:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (2:Fin 5)) (some (4:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 7, 7, 1, 9, 3, 3, -3, 7, 1, 1, -5, 3, -3, -3, -9, 9, 3, 3, -3, 5, -1, -1, -7, 3, -3, -3, -9, -1, -7, -7, -13]
    have co : ∀ s∈range 32, coef (some (2:Fin 5)) (some (4:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (7:ℤ)*v D 2 + (1:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (7:ℤ)*v D 8 + (1:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-5:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (5:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-1:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (2:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (2:Fin 5)) sing 1 (by decide)
    have lo4 : 0 ≤ v D 4 := vlo D 4
    have lo5 : 0 ≤ v D 5 := vlo D 5
    have lo6 : 0 ≤ v D 6 := vlo D 6
    have no7 : v D 7 ≤ 0 := vzero D (some (2:Fin 5)) (some (4:Fin 5)) forces 7 (by decide +kernel)
    have yes8 : 1 ≤ v D 8 := vsing D (some (2:Fin 5)) sing 3 (by decide)
    have hi11 : v D 11 ≤ 1 := vhi D 11
    have lo12 : 0 ≤ v D 12 := vlo D 12
    have no13 : v D 13 ≤ 0 := vzero D (some (2:Fin 5)) (some (4:Fin 5)) forces 13 (by decide +kernel)
    have no14 : v D 14 ≤ 0 := vzero D (some (2:Fin 5)) (some (4:Fin 5)) forces 14 (by decide +kernel)
    have no15 : v D 15 ≤ 0 := vzero D (some (2:Fin 5)) (some (4:Fin 5)) forces 15 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (2:Fin 5)) sing 4 (by decide)
    have hi27 : v D 27 ≤ 1 := vhi D 27
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl19_11 : v D 19 + v D 11 ≤ 1 + v D 3 := vmeet D closed 19 11
    have cl25_11 : v D 25 + v D 11 ≤ 1 + v D 9 := vmeet D closed 25 11
    have cl26_11 : v D 26 + v D 11 ≤ 1 + v D 10 := vmeet D closed 26 11
    have cl26_25 : v D 26 + v D 25 ≤ 1 + v D 24 := vmeet D closed 26 25
    have cl27_23 : v D 27 + v D 23 ≤ 1 + v D 19 := vmeet D closed 27 23
    have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
    have cl29_19 : v D 29 + v D 19 ≤ 1 + v D 17 := vmeet D closed 29 19
    have cl29_22 : v D 29 + v D 22 ≤ 1 + v D 20 := vmeet D closed 29 22
    have cl29_23 : v D 29 + v D 23 ≤ 1 + v D 21 := vmeet D closed 29 23
    have cl30_19 : v D 30 + v D 19 ≤ 1 + v D 18 := vmeet D closed 30 19
    have cl30_21 : v D 30 + v D 21 ≤ 1 + v D 20 := vmeet D closed 30 21
    linarith only [yes0, yes1, yes2, lo4, lo5, lo6, no7, yes8, hi11, lo12, no13, no14, no15, yes16, hi27, hi31, cl19_11, cl25_11, cl26_11, cl26_25, cl27_23, cl28_27, cl29_19, cl29_22, cl29_23, cl30_19, cl30_21]

  have case25 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (2:Fin 5))≠some i → {i}∈D)
      (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,none=some j) :
      0 ≤ ∑ s∈range 32, coef (some (2:Fin 5)) none s*v D s := by
    let W : List ℤ := [14, 8, 8, 2, 10, 4, 4, -2, 8, 2, 2, -4, 4, -2, -2, -8, 8, 2, 2, -4, 4, -2, -2, -8, 2, -4, -4, -10, -2, -8, -8, -14]
    have co : ∀ s∈range 32, coef (some (2:Fin 5)) none s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (8:ℤ)*v D 2 + (2:ℤ)*v D 3 + (10:ℤ)*v D 4 + (4:ℤ)*v D 5 + (4:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-4:ℤ)*v D 11 + (4:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-4:ℤ)*v D 19 + (4:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-4:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-10:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (2:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (2:Fin 5)) sing 1 (by decide)
    have lo3 : 0 ≤ v D 3 := vlo D 3
    have lo4 : 0 ≤ v D 4 := vlo D 4
    have lo5 : 0 ≤ v D 5 := vlo D 5
    have lo6 : 0 ≤ v D 6 := vlo D 6
    have no7 : v D 7 ≤ 0 := vzero D (some (2:Fin 5)) none forces 7 (by decide +kernel)
    have yes8 : 1 ≤ v D 8 := vsing D (some (2:Fin 5)) sing 3 (by decide)
    have lo9 : 0 ≤ v D 9 := vlo D 9
    have lo10 : 0 ≤ v D 10 := vlo D 10
    have hi11 : v D 11 ≤ 1 := vhi D 11
    have lo12 : 0 ≤ v D 12 := vlo D 12
    have no13 : v D 13 ≤ 0 := vzero D (some (2:Fin 5)) none forces 13 (by decide +kernel)
    have no14 : v D 14 ≤ 0 := vzero D (some (2:Fin 5)) none forces 14 (by decide +kernel)
    have no15 : v D 15 ≤ 0 := vzero D (some (2:Fin 5)) none forces 15 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (2:Fin 5)) sing 4 (by decide)
    have lo17 : 0 ≤ v D 17 := vlo D 17
    have lo18 : 0 ≤ v D 18 := vlo D 18
    have hi19 : v D 19 ≤ 1 := vhi D 19
    have lo20 : 0 ≤ v D 20 := vlo D 20
    have no21 : v D 21 ≤ 0 := vzero D (some (2:Fin 5)) none forces 21 (by decide +kernel)
    have no22 : v D 22 ≤ 0 := vzero D (some (2:Fin 5)) none forces 22 (by decide +kernel)
    have no23 : v D 23 ≤ 0 := vzero D (some (2:Fin 5)) none forces 23 (by decide +kernel)
    have lo24 : 0 ≤ v D 24 := vlo D 24
    have hi25 : v D 25 ≤ 1 := vhi D 25
    have hi26 : v D 26 ≤ 1 := vhi D 26
    have hi27 : v D 27 ≤ 1 := vhi D 27
    have no28 : v D 28 ≤ 0 := vzero D (some (2:Fin 5)) none forces 28 (by decide +kernel)
    have no29 : v D 29 ≤ 0 := vzero D (some (2:Fin 5)) none forces 29 (by decide +kernel)
    have no30 : v D 30 ≤ 0 := vzero D (some (2:Fin 5)) none forces 30 (by decide +kernel)
    have no31 : v D 31 ≤ 0 := vzero D (some (2:Fin 5)) none forces 31 (by decide +kernel)
    linarith only [yes0, yes1, yes2, lo3, lo4, lo5, lo6, no7, yes8, lo9, lo10, hi11, lo12, no13, no14, no15, yes16, lo17, lo18, hi19, lo20, no21, no22, no23, lo24, hi25, hi26, hi27, no28, no29, no30, no31]

  have case30 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (3:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (3:Fin 5)) (some (0:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 9, 7, 3, 7, 3, 1, -3, 9, 5, 3, -1, 3, -1, -3, -7, 7, 3, 1, -3, 1, -3, -5, -9, 3, -1, -3, -7, -3, -7, -9, -13]
    have co : ∀ s∈range 32, coef (some (3:Fin 5)) (some (0:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (7:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (3:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (5:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (3:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-5:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (3:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (3:Fin 5)) sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D (some (3:Fin 5)) sing 2 (by decide)
    have lo8 : 0 ≤ v D 8 := vlo D 8
    have lo10 : 0 ≤ v D 10 := vlo D 10
    have lo12 : 0 ≤ v D 12 := vlo D 12
    have no14 : v D 14 ≤ 0 := vzero D (some (3:Fin 5)) (some (0:Fin 5)) forces 14 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (3:Fin 5)) sing 4 (by decide)
    have hi22 : v D 22 ≤ 1 := vhi D 22
    have hi23 : v D 23 ≤ 1 := vhi D 23
    have lo24 : 0 ≤ v D 24 := vlo D 24
    have no26 : v D 26 ≤ 0 := vzero D (some (3:Fin 5)) (some (0:Fin 5)) forces 26 (by decide +kernel)
    have no28 : v D 28 ≤ 0 := vzero D (some (3:Fin 5)) (some (0:Fin 5)) forces 28 (by decide +kernel)
    have no30 : v D 30 ≤ 0 := vzero D (some (3:Fin 5)) (some (0:Fin 5)) forces 30 (by decide +kernel)
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl21_19 : v D 21 + v D 19 ≤ 1 + v D 17 := vmeet D closed 21 19
    have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
    have cl22_19 : v D 22 + v D 19 ≤ 1 + v D 18 := vmeet D closed 22 19
    have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
    have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
    have cl27_13 : v D 27 + v D 13 ≤ 1 + v D 9 := vmeet D closed 27 13
    have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
    have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
    have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
    linarith only [yes0, yes1, yes2, yes4, lo8, lo10, lo12, no14, yes16, hi22, hi23, lo24, no26, no28, no30, hi31, cl21_19, cl22_15, cl22_19, cl22_21, cl23_15, cl25_23, cl27_7, cl27_13, cl27_15, cl29_7, cl29_11]

  have case31 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (3:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (3:Fin 5)) (some (1:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 7, 9, 3, 7, 1, 3, -3, 9, 3, 5, -1, 3, -3, -1, -7, 7, 1, 3, -3, 1, -5, -3, -9, 3, -3, -1, -7, -3, -9, -7, -13]
    have co : ∀ s∈range 32, coef (some (3:Fin 5)) (some (1:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (1:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (5:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (1:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-5:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (3:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (3:Fin 5)) sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D (some (3:Fin 5)) sing 2 (by decide)
    have lo8 : 0 ≤ v D 8 := vlo D 8
    have lo9 : 0 ≤ v D 9 := vlo D 9
    have lo12 : 0 ≤ v D 12 := vlo D 12
    have no13 : v D 13 ≤ 0 := vzero D (some (3:Fin 5)) (some (1:Fin 5)) forces 13 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (3:Fin 5)) sing 4 (by decide)
    have hi21 : v D 21 ≤ 1 := vhi D 21
    have hi23 : v D 23 ≤ 1 := vhi D 23
    have lo24 : 0 ≤ v D 24 := vlo D 24
    have no25 : v D 25 ≤ 0 := vzero D (some (3:Fin 5)) (some (1:Fin 5)) forces 25 (by decide +kernel)
    have no28 : v D 28 ≤ 0 := vzero D (some (3:Fin 5)) (some (1:Fin 5)) forces 28 (by decide +kernel)
    have no29 : v D 29 ≤ 0 := vzero D (some (3:Fin 5)) (some (1:Fin 5)) forces 29 (by decide +kernel)
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl21_7 : v D 21 + v D 7 ≤ 1 + v D 5 := vmeet D closed 21 7
    have cl21_19 : v D 21 + v D 19 ≤ 1 + v D 17 := vmeet D closed 21 19
    have cl22_19 : v D 22 + v D 19 ≤ 1 + v D 18 := vmeet D closed 22 19
    have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl26_23 : v D 26 + v D 23 ≤ 1 + v D 18 := vmeet D closed 26 23
    have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
    have cl27_14 : v D 27 + v D 14 ≤ 1 + v D 10 := vmeet D closed 27 14
    have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
    have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
    have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
    linarith only [yes0, yes1, yes2, yes4, lo8, lo9, lo12, no13, yes16, hi21, hi23, lo24, no25, no28, no29, hi31, cl21_7, cl21_19, cl22_19, cl22_21, cl23_15, cl26_23, cl27_7, cl27_14, cl27_15, cl30_7, cl30_11]

  have case32 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (3:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (3:Fin 5)) (some (2:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 7, 7, 1, 9, 3, 3, -3, 9, 3, 3, -3, 5, -1, -1, -7, 7, 1, 1, -5, 3, -3, -3, -9, 3, -3, -3, -9, -1, -7, -7, -13]
    have co : ∀ s∈range 32, coef (some (3:Fin 5)) (some (2:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (7:ℤ)*v D 2 + (1:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (5:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (1:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-5:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-1:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (3:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (3:Fin 5)) sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D (some (3:Fin 5)) sing 2 (by decide)
    have lo8 : 0 ≤ v D 8 := vlo D 8
    have lo9 : 0 ≤ v D 9 := vlo D 9
    have lo10 : 0 ≤ v D 10 := vlo D 10
    have no11 : v D 11 ≤ 0 := vzero D (some (3:Fin 5)) (some (2:Fin 5)) forces 11 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (3:Fin 5)) sing 4 (by decide)
    have hi19 : v D 19 ≤ 1 := vhi D 19
    have hi23 : v D 23 ≤ 1 := vhi D 23
    have lo24 : 0 ≤ v D 24 := vlo D 24
    have no25 : v D 25 ≤ 0 := vzero D (some (3:Fin 5)) (some (2:Fin 5)) forces 25 (by decide +kernel)
    have no26 : v D 26 ≤ 0 := vzero D (some (3:Fin 5)) (some (2:Fin 5)) forces 26 (by decide +kernel)
    have no27 : v D 27 ≤ 0 := vzero D (some (3:Fin 5)) (some (2:Fin 5)) forces 27 (by decide +kernel)
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl19_7 : v D 19 + v D 7 ≤ 1 + v D 3 := vmeet D closed 19 7
    have cl21_7 : v D 21 + v D 7 ≤ 1 + v D 5 := vmeet D closed 21 7
    have cl22_19 : v D 22 + v D 19 ≤ 1 + v D 18 := vmeet D closed 22 19
    have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl28_23 : v D 28 + v D 23 ≤ 1 + v D 20 := vmeet D closed 28 23
    have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
    have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
    have cl29_15 : v D 29 + v D 15 ≤ 1 + v D 13 := vmeet D closed 29 15
    have cl29_19 : v D 29 + v D 19 ≤ 1 + v D 17 := vmeet D closed 29 19
    have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
    have cl30_13 : v D 30 + v D 13 ≤ 1 + v D 12 := vmeet D closed 30 13
    linarith only [yes0, yes1, yes2, yes4, lo8, lo9, lo10, no11, yes16, hi19, hi23, lo24, no25, no26, no27, hi31, cl19_7, cl21_7, cl22_19, cl22_21, cl23_15, cl28_23, cl29_7, cl29_14, cl29_15, cl29_19, cl30_7, cl30_13]

  have case34 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (3:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (3:Fin 5)) (some (4:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 7, 7, 1, 7, 1, 1, -5, 9, 3, 3, -3, 3, -3, -3, -9, 9, 3, 3, -3, 3, -3, -3, -9, 5, -1, -1, -7, -1, -7, -7, -13]
    have co : ∀ s∈range 32, coef (some (3:Fin 5)) (some (4:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (7:ℤ)*v D 2 + (1:ℤ)*v D 3 + (7:ℤ)*v D 4 + (1:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-5:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (5:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-1:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (3:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (3:Fin 5)) sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D (some (3:Fin 5)) sing 2 (by decide)
    have hi7 : v D 7 ≤ 1 := vhi D 7
    have lo8 : 0 ≤ v D 8 := vlo D 8
    have lo9 : 0 ≤ v D 9 := vlo D 9
    have lo10 : 0 ≤ v D 10 := vlo D 10
    have no11 : v D 11 ≤ 0 := vzero D (some (3:Fin 5)) (some (4:Fin 5)) forces 11 (by decide +kernel)
    have lo12 : 0 ≤ v D 12 := vlo D 12
    have no13 : v D 13 ≤ 0 := vzero D (some (3:Fin 5)) (some (4:Fin 5)) forces 13 (by decide +kernel)
    have no14 : v D 14 ≤ 0 := vzero D (some (3:Fin 5)) (some (4:Fin 5)) forces 14 (by decide +kernel)
    have no15 : v D 15 ≤ 0 := vzero D (some (3:Fin 5)) (some (4:Fin 5)) forces 15 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (3:Fin 5)) sing 4 (by decide)
    have hi23 : v D 23 ≤ 1 := vhi D 23
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl19_7 : v D 19 + v D 7 ≤ 1 + v D 3 := vmeet D closed 19 7
    have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
    have cl27_23 : v D 27 + v D 23 ≤ 1 + v D 19 := vmeet D closed 27 23
    have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
    have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
    have cl29_19 : v D 29 + v D 19 ≤ 1 + v D 17 := vmeet D closed 29 19
    have cl29_26 : v D 29 + v D 26 ≤ 1 + v D 24 := vmeet D closed 29 26
    have cl29_27 : v D 29 + v D 27 ≤ 1 + v D 25 := vmeet D closed 29 27
    have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
    have cl30_19 : v D 30 + v D 19 ≤ 1 + v D 18 := vmeet D closed 30 19
    have cl30_25 : v D 30 + v D 25 ≤ 1 + v D 24 := vmeet D closed 30 25
    linarith only [yes0, yes1, yes2, yes4, hi7, lo8, lo9, lo10, no11, lo12, no13, no14, no15, yes16, hi23, hi31, cl19_7, cl22_21, cl27_23, cl28_27, cl29_7, cl29_19, cl29_26, cl29_27, cl30_7, cl30_19, cl30_25]

  have case35 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (3:Fin 5))≠some i → {i}∈D)
      (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,none=some j) :
      0 ≤ ∑ s∈range 32, coef (some (3:Fin 5)) none s*v D s := by
    let W : List ℤ := [14, 8, 8, 2, 8, 2, 2, -4, 10, 4, 4, -2, 4, -2, -2, -8, 8, 2, 2, -4, 2, -4, -4, -10, 4, -2, -2, -8, -2, -8, -8, -14]
    have co : ∀ s∈range 32, coef (some (3:Fin 5)) none s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (8:ℤ)*v D 2 + (2:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-4:ℤ)*v D 7 + (10:ℤ)*v D 8 + (4:ℤ)*v D 9 + (4:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (4:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-4:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-4:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-10:ℤ)*v D 23 + (4:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (3:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (3:Fin 5)) sing 1 (by decide)
    have lo3 : 0 ≤ v D 3 := vlo D 3
    have yes4 : 1 ≤ v D 4 := vsing D (some (3:Fin 5)) sing 2 (by decide)
    have lo5 : 0 ≤ v D 5 := vlo D 5
    have lo6 : 0 ≤ v D 6 := vlo D 6
    have hi7 : v D 7 ≤ 1 := vhi D 7
    have lo8 : 0 ≤ v D 8 := vlo D 8
    have lo9 : 0 ≤ v D 9 := vlo D 9
    have lo10 : 0 ≤ v D 10 := vlo D 10
    have no11 : v D 11 ≤ 0 := vzero D (some (3:Fin 5)) none forces 11 (by decide +kernel)
    have lo12 : 0 ≤ v D 12 := vlo D 12
    have no13 : v D 13 ≤ 0 := vzero D (some (3:Fin 5)) none forces 13 (by decide +kernel)
    have no14 : v D 14 ≤ 0 := vzero D (some (3:Fin 5)) none forces 14 (by decide +kernel)
    have no15 : v D 15 ≤ 0 := vzero D (some (3:Fin 5)) none forces 15 (by decide +kernel)
    have yes16 : 1 ≤ v D 16 := vsing D (some (3:Fin 5)) sing 4 (by decide)
    have lo17 : 0 ≤ v D 17 := vlo D 17
    have lo18 : 0 ≤ v D 18 := vlo D 18
    have hi19 : v D 19 ≤ 1 := vhi D 19
    have lo20 : 0 ≤ v D 20 := vlo D 20
    have hi21 : v D 21 ≤ 1 := vhi D 21
    have hi22 : v D 22 ≤ 1 := vhi D 22
    have hi23 : v D 23 ≤ 1 := vhi D 23
    have lo24 : 0 ≤ v D 24 := vlo D 24
    have no25 : v D 25 ≤ 0 := vzero D (some (3:Fin 5)) none forces 25 (by decide +kernel)
    have no26 : v D 26 ≤ 0 := vzero D (some (3:Fin 5)) none forces 26 (by decide +kernel)
    have no27 : v D 27 ≤ 0 := vzero D (some (3:Fin 5)) none forces 27 (by decide +kernel)
    have no28 : v D 28 ≤ 0 := vzero D (some (3:Fin 5)) none forces 28 (by decide +kernel)
    have no29 : v D 29 ≤ 0 := vzero D (some (3:Fin 5)) none forces 29 (by decide +kernel)
    have no30 : v D 30 ≤ 0 := vzero D (some (3:Fin 5)) none forces 30 (by decide +kernel)
    have no31 : v D 31 ≤ 0 := vzero D (some (3:Fin 5)) none forces 31 (by decide +kernel)
    linarith only [yes0, yes1, yes2, lo3, yes4, lo5, lo6, hi7, lo8, lo9, lo10, no11, lo12, no13, no14, no15, yes16, lo17, lo18, hi19, lo20, hi21, hi22, hi23, lo24, no25, no26, no27, no28, no29, no30, no31]

  have case40 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (4:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (4:Fin 5)) (some (0:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 9, 7, 3, 7, 3, 1, -3, 7, 3, 1, -3, 1, -3, -5, -9, 9, 5, 3, -1, 3, -1, -3, -7, 3, -1, -3, -7, -3, -7, -9, -13]
    have co : ∀ s∈range 32, coef (some (4:Fin 5)) (some (0:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (7:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (3:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (7:ℤ)*v D 8 + (3:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-5:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (5:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (4:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (4:Fin 5)) sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D (some (4:Fin 5)) sing 2 (by decide)
    have yes8 : 1 ≤ v D 8 := vsing D (some (4:Fin 5)) sing 3 (by decide)
    have hi14 : v D 14 ≤ 1 := vhi D 14
    have hi15 : v D 15 ≤ 1 := vhi D 15
    have lo16 : 0 ≤ v D 16 := vlo D 16
    have lo18 : 0 ≤ v D 18 := vlo D 18
    have lo20 : 0 ≤ v D 20 := vlo D 20
    have no22 : v D 22 ≤ 0 := vzero D (some (4:Fin 5)) (some (0:Fin 5)) forces 22 (by decide +kernel)
    have lo24 : 0 ≤ v D 24 := vlo D 24
    have no26 : v D 26 ≤ 0 := vzero D (some (4:Fin 5)) (some (0:Fin 5)) forces 26 (by decide +kernel)
    have no28 : v D 28 ≤ 0 := vzero D (some (4:Fin 5)) (some (0:Fin 5)) forces 28 (by decide +kernel)
    have no30 : v D 30 ≤ 0 := vzero D (some (4:Fin 5)) (some (0:Fin 5)) forces 30 (by decide +kernel)
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl11_7 : v D 11 + v D 7 ≤ 1 + v D 3 := vmeet D closed 11 7
    have cl14_7 : v D 14 + v D 7 ≤ 1 + v D 6 := vmeet D closed 14 7
    have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
    have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
    have cl27_13 : v D 27 + v D 13 ≤ 1 + v D 9 := vmeet D closed 27 13
    have cl27_14 : v D 27 + v D 14 ≤ 1 + v D 10 := vmeet D closed 27 14
    have cl27_21 : v D 27 + v D 21 ≤ 1 + v D 17 := vmeet D closed 27 21
    have cl27_23 : v D 27 + v D 23 ≤ 1 + v D 19 := vmeet D closed 27 23
    have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
    have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
    have cl29_19 : v D 29 + v D 19 ≤ 1 + v D 17 := vmeet D closed 29 19
    linarith only [yes0, yes1, yes2, yes4, yes8, hi14, hi15, lo16, lo18, lo20, no22, lo24, no26, no28, no30, hi31, cl11_7, cl14_7, cl14_13, cl23_15, cl25_23, cl27_7, cl27_13, cl27_14, cl27_21, cl27_23, cl29_7, cl29_11, cl29_19]

  have case41 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (4:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (4:Fin 5)) (some (1:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 7, 9, 3, 7, 1, 3, -3, 7, 1, 3, -3, 1, -5, -3, -9, 9, 3, 5, -1, 3, -3, -1, -7, 3, -3, -1, -7, -3, -9, -7, -13]
    have co : ∀ s∈range 32, coef (some (4:Fin 5)) (some (1:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (1:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (7:ℤ)*v D 8 + (1:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-5:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (5:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (4:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (4:Fin 5)) sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D (some (4:Fin 5)) sing 2 (by decide)
    have yes8 : 1 ≤ v D 8 := vsing D (some (4:Fin 5)) sing 3 (by decide)
    have hi13 : v D 13 ≤ 1 := vhi D 13
    have hi15 : v D 15 ≤ 1 := vhi D 15
    have lo16 : 0 ≤ v D 16 := vlo D 16
    have lo17 : 0 ≤ v D 17 := vlo D 17
    have lo20 : 0 ≤ v D 20 := vlo D 20
    have no21 : v D 21 ≤ 0 := vzero D (some (4:Fin 5)) (some (1:Fin 5)) forces 21 (by decide +kernel)
    have lo24 : 0 ≤ v D 24 := vlo D 24
    have no25 : v D 25 ≤ 0 := vzero D (some (4:Fin 5)) (some (1:Fin 5)) forces 25 (by decide +kernel)
    have no28 : v D 28 ≤ 0 := vzero D (some (4:Fin 5)) (some (1:Fin 5)) forces 28 (by decide +kernel)
    have no29 : v D 29 ≤ 0 := vzero D (some (4:Fin 5)) (some (1:Fin 5)) forces 29 (by decide +kernel)
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl13_11 : v D 13 + v D 11 ≤ 1 + v D 9 := vmeet D closed 13 11
    have cl14_11 : v D 14 + v D 11 ≤ 1 + v D 10 := vmeet D closed 14 11
    have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
    have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
    have cl23_13 : v D 23 + v D 13 ≤ 1 + v D 5 := vmeet D closed 23 13
    have cl26_15 : v D 26 + v D 15 ≤ 1 + v D 10 := vmeet D closed 26 15
    have cl27_22 : v D 27 + v D 22 ≤ 1 + v D 18 := vmeet D closed 27 22
    have cl27_23 : v D 27 + v D 23 ≤ 1 + v D 19 := vmeet D closed 27 23
    have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
    have cl30_19 : v D 30 + v D 19 ≤ 1 + v D 18 := vmeet D closed 30 19
    linarith only [yes0, yes1, yes2, yes4, yes8, hi13, hi15, lo16, lo17, lo20, no21, lo24, no25, no28, no29, hi31, cl13_11, cl14_11, cl14_13, cl19_15, cl23_13, cl26_15, cl27_22, cl27_23, cl30_7, cl30_19]

  have case42 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (4:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (4:Fin 5)) (some (2:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 7, 7, 1, 9, 3, 3, -3, 7, 1, 1, -5, 3, -3, -3, -9, 9, 3, 3, -3, 5, -1, -1, -7, 3, -3, -3, -9, -1, -7, -7, -13]
    have co : ∀ s∈range 32, coef (some (4:Fin 5)) (some (2:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (7:ℤ)*v D 2 + (1:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (7:ℤ)*v D 8 + (1:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-5:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (5:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-1:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (4:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (4:Fin 5)) sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D (some (4:Fin 5)) sing 2 (by decide)
    have yes8 : 1 ≤ v D 8 := vsing D (some (4:Fin 5)) sing 3 (by decide)
    have hi11 : v D 11 ≤ 1 := vhi D 11
    have hi15 : v D 15 ≤ 1 := vhi D 15
    have lo16 : 0 ≤ v D 16 := vlo D 16
    have lo17 : 0 ≤ v D 17 := vlo D 17
    have lo18 : 0 ≤ v D 18 := vlo D 18
    have no19 : v D 19 ≤ 0 := vzero D (some (4:Fin 5)) (some (2:Fin 5)) forces 19 (by decide +kernel)
    have lo24 : 0 ≤ v D 24 := vlo D 24
    have no25 : v D 25 ≤ 0 := vzero D (some (4:Fin 5)) (some (2:Fin 5)) forces 25 (by decide +kernel)
    have no26 : v D 26 ≤ 0 := vzero D (some (4:Fin 5)) (some (2:Fin 5)) forces 26 (by decide +kernel)
    have no27 : v D 27 ≤ 0 := vzero D (some (4:Fin 5)) (some (2:Fin 5)) forces 27 (by decide +kernel)
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl13_11 : v D 13 + v D 11 ≤ 1 + v D 9 := vmeet D closed 13 11
    have cl14_11 : v D 14 + v D 11 ≤ 1 + v D 10 := vmeet D closed 14 11
    have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
    have cl21_15 : v D 21 + v D 15 ≤ 1 + v D 5 := vmeet D closed 21 15
    have cl23_11 : v D 23 + v D 11 ≤ 1 + v D 3 := vmeet D closed 23 11
    have cl28_15 : v D 28 + v D 15 ≤ 1 + v D 12 := vmeet D closed 28 15
    have cl29_22 : v D 29 + v D 22 ≤ 1 + v D 20 := vmeet D closed 29 22
    have cl29_23 : v D 29 + v D 23 ≤ 1 + v D 21 := vmeet D closed 29 23
    have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
    have cl30_21 : v D 30 + v D 21 ≤ 1 + v D 20 := vmeet D closed 30 21
    linarith only [yes0, yes1, yes2, yes4, yes8, hi11, hi15, lo16, lo17, lo18, no19, lo24, no25, no26, no27, hi31, cl13_11, cl14_11, cl14_13, cl21_15, cl23_11, cl28_15, cl29_22, cl29_23, cl30_7, cl30_21]

  have case43 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (4:Fin 5))≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef (some (4:Fin 5)) (some (3:Fin 5)) s*v D s := by
    let W : List ℤ := [13, 7, 7, 1, 7, 1, 1, -5, 9, 3, 3, -3, 3, -3, -3, -9, 9, 3, 3, -3, 3, -3, -3, -9, 5, -1, -1, -7, -1, -7, -7, -13]
    have co : ∀ s∈range 32, coef (some (4:Fin 5)) (some (3:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (7:ℤ)*v D 2 + (1:ℤ)*v D 3 + (7:ℤ)*v D 4 + (1:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-5:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (5:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-1:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (4:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (4:Fin 5)) sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D (some (4:Fin 5)) sing 2 (by decide)
    have hi7 : v D 7 ≤ 1 := vhi D 7
    have yes8 : 1 ≤ v D 8 := vsing D (some (4:Fin 5)) sing 3 (by decide)
    have hi15 : v D 15 ≤ 1 := vhi D 15
    have lo16 : 0 ≤ v D 16 := vlo D 16
    have lo17 : 0 ≤ v D 17 := vlo D 17
    have lo18 : 0 ≤ v D 18 := vlo D 18
    have no19 : v D 19 ≤ 0 := vzero D (some (4:Fin 5)) (some (3:Fin 5)) forces 19 (by decide +kernel)
    have lo20 : 0 ≤ v D 20 := vlo D 20
    have no21 : v D 21 ≤ 0 := vzero D (some (4:Fin 5)) (some (3:Fin 5)) forces 21 (by decide +kernel)
    have no22 : v D 22 ≤ 0 := vzero D (some (4:Fin 5)) (some (3:Fin 5)) forces 22 (by decide +kernel)
    have no23 : v D 23 ≤ 0 := vzero D (some (4:Fin 5)) (some (3:Fin 5)) forces 23 (by decide +kernel)
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl11_7 : v D 11 + v D 7 ≤ 1 + v D 3 := vmeet D closed 11 7
    have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
    have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
    have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
    have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
    have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
    have cl29_26 : v D 29 + v D 26 ≤ 1 + v D 24 := vmeet D closed 29 26
    have cl29_27 : v D 29 + v D 27 ≤ 1 + v D 25 := vmeet D closed 29 27
    have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
    have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
    have cl30_25 : v D 30 + v D 25 ≤ 1 + v D 24 := vmeet D closed 30 25
    linarith only [yes0, yes1, yes2, yes4, hi7, yes8, hi15, lo16, lo17, lo18, no19, lo20, no21, no22, no23, hi31, cl11_7, cl14_13, cl27_15, cl28_27, cl29_7, cl29_11, cl29_26, cl29_27, cl30_7, cl30_11, cl30_25]

  have case45 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, (some (4:Fin 5))≠some i → {i}∈D)
      (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (forces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,none=some j) :
      0 ≤ ∑ s∈range 32, coef (some (4:Fin 5)) none s*v D s := by
    let W : List ℤ := [14, 8, 8, 2, 8, 2, 2, -4, 8, 2, 2, -4, 2, -4, -4, -10, 10, 4, 4, -2, 4, -2, -2, -8, 4, -2, -2, -8, -2, -8, -8, -14]
    have co : ∀ s∈range 32, coef (some (4:Fin 5)) none s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (8:ℤ)*v D 2 + (2:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-4:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-4:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-4:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-10:ℤ)*v D 15 + (10:ℤ)*v D 16 + (4:ℤ)*v D 17 + (4:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (4:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (4:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D (some (4:Fin 5)) sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D (some (4:Fin 5)) sing 1 (by decide)
    have lo3 : 0 ≤ v D 3 := vlo D 3
    have yes4 : 1 ≤ v D 4 := vsing D (some (4:Fin 5)) sing 2 (by decide)
    have lo5 : 0 ≤ v D 5 := vlo D 5
    have lo6 : 0 ≤ v D 6 := vlo D 6
    have hi7 : v D 7 ≤ 1 := vhi D 7
    have yes8 : 1 ≤ v D 8 := vsing D (some (4:Fin 5)) sing 3 (by decide)
    have lo9 : 0 ≤ v D 9 := vlo D 9
    have lo10 : 0 ≤ v D 10 := vlo D 10
    have hi11 : v D 11 ≤ 1 := vhi D 11
    have lo12 : 0 ≤ v D 12 := vlo D 12
    have hi13 : v D 13 ≤ 1 := vhi D 13
    have hi14 : v D 14 ≤ 1 := vhi D 14
    have hi15 : v D 15 ≤ 1 := vhi D 15
    have lo16 : 0 ≤ v D 16 := vlo D 16
    have lo17 : 0 ≤ v D 17 := vlo D 17
    have lo18 : 0 ≤ v D 18 := vlo D 18
    have no19 : v D 19 ≤ 0 := vzero D (some (4:Fin 5)) none forces 19 (by decide +kernel)
    have lo20 : 0 ≤ v D 20 := vlo D 20
    have no21 : v D 21 ≤ 0 := vzero D (some (4:Fin 5)) none forces 21 (by decide +kernel)
    have no22 : v D 22 ≤ 0 := vzero D (some (4:Fin 5)) none forces 22 (by decide +kernel)
    have no23 : v D 23 ≤ 0 := vzero D (some (4:Fin 5)) none forces 23 (by decide +kernel)
    have lo24 : 0 ≤ v D 24 := vlo D 24
    have no25 : v D 25 ≤ 0 := vzero D (some (4:Fin 5)) none forces 25 (by decide +kernel)
    have no26 : v D 26 ≤ 0 := vzero D (some (4:Fin 5)) none forces 26 (by decide +kernel)
    have no27 : v D 27 ≤ 0 := vzero D (some (4:Fin 5)) none forces 27 (by decide +kernel)
    have no28 : v D 28 ≤ 0 := vzero D (some (4:Fin 5)) none forces 28 (by decide +kernel)
    have no29 : v D 29 ≤ 0 := vzero D (some (4:Fin 5)) none forces 29 (by decide +kernel)
    have no30 : v D 30 ≤ 0 := vzero D (some (4:Fin 5)) none forces 30 (by decide +kernel)
    have no31 : v D 31 ≤ 0 := vzero D (some (4:Fin 5)) none forces 31 (by decide +kernel)
    linarith only [yes0, yes1, yes2, lo3, yes4, lo5, lo6, hi7, yes8, lo9, lo10, hi11, lo12, hi13, hi14, hi15, lo16, lo17, lo18, no19, lo20, no21, no22, no23, lo24, no25, no26, no27, no28, no29, no30, no31]

  have case50 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, none≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (_forces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef none (some (0:Fin 5)) s*v D s := by
    let W : List ℤ := [14, 10, 8, 4, 8, 4, 2, -2, 8, 4, 2, -2, 2, -2, -4, -8, 8, 4, 2, -2, 2, -2, -4, -8, 2, -2, -4, -8, -4, -8, -10, -14]
    have co : ∀ s∈range 32, coef none (some (0:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (14:ℤ)*v D 0 + (10:ℤ)*v D 1 + (8:ℤ)*v D 2 + (4:ℤ)*v D 3 + (8:ℤ)*v D 4 + (4:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (4:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (4:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-10:ℤ)*v D 30 + (-14:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D none sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D none sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D none sing 2 (by decide)
    have yes8 : 1 ≤ v D 8 := vsing D none sing 3 (by decide)
    have yes16 : 1 ≤ v D 16 := vsing D none sing 4 (by decide)
    have hi30 : v D 30 ≤ 1 := vhi D 30
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
    have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
    have cl23_13 : v D 23 + v D 13 ≤ 1 + v D 5 := vmeet D closed 23 13
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
    have cl26_23 : v D 26 + v D 23 ≤ 1 + v D 18 := vmeet D closed 26 23
    have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
    have cl27_14 : v D 27 + v D 14 ≤ 1 + v D 10 := vmeet D closed 27 14
    have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
    have cl27_21 : v D 27 + v D 21 ≤ 1 + v D 17 := vmeet D closed 27 21
    have cl28_22 : v D 28 + v D 22 ≤ 1 + v D 20 := vmeet D closed 28 22
    have cl28_26 : v D 28 + v D 26 ≤ 1 + v D 24 := vmeet D closed 28 26
    have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
    have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
    have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
    linarith only [yes0, yes1, yes2, yes4, yes8, yes16, hi30, hi31, cl19_15, cl22_15, cl23_13, cl23_15, cl25_23, cl26_23, cl27_7, cl27_14, cl27_15, cl27_21, cl28_22, cl28_26, cl29_7, cl29_11, cl29_14]

  have case51 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, none≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (_forces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef none (some (1:Fin 5)) s*v D s := by
    let W : List ℤ := [14, 8, 10, 4, 8, 2, 4, -2, 8, 2, 4, -2, 2, -4, -2, -8, 8, 2, 4, -2, 2, -4, -2, -8, 2, -4, -2, -8, -4, -10, -8, -14]
    have co : ∀ s∈range 32, coef none (some (1:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (10:ℤ)*v D 2 + (4:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (4:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (4:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-4:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (4:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-4:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-4:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-10:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D none sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D none sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D none sing 2 (by decide)
    have yes8 : 1 ≤ v D 8 := vsing D none sing 3 (by decide)
    have yes16 : 1 ≤ v D 16 := vsing D none sing 4 (by decide)
    have hi29 : v D 29 ≤ 1 := vhi D 29
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
    have cl21_13 : v D 21 + v D 13 ≤ 1 + v D 5 := vmeet D closed 21 13
    have cl23_11 : v D 23 + v D 11 ≤ 1 + v D 3 := vmeet D closed 23 11
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl25_21 : v D 25 + v D 21 ≤ 1 + v D 17 := vmeet D closed 25 21
    have cl26_23 : v D 26 + v D 23 ≤ 1 + v D 18 := vmeet D closed 26 23
    have cl27_13 : v D 27 + v D 13 ≤ 1 + v D 9 := vmeet D closed 27 13
    have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
    have cl27_22 : v D 27 + v D 22 ≤ 1 + v D 18 := vmeet D closed 27 22
    have cl28_23 : v D 28 + v D 23 ≤ 1 + v D 20 := vmeet D closed 28 23
    have cl28_25 : v D 28 + v D 25 ≤ 1 + v D 24 := vmeet D closed 28 25
    have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
    have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
    have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
    linarith only [yes0, yes1, yes2, yes4, yes8, yes16, hi29, hi31, cl19_15, cl21_13, cl23_11, cl23_15, cl25_21, cl26_23, cl27_13, cl27_15, cl27_22, cl28_23, cl28_25, cl29_14, cl30_7, cl30_11]

  have case52 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, none≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (_forces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef none (some (2:Fin 5)) s*v D s := by
    let W : List ℤ := [14, 8, 8, 2, 10, 4, 4, -2, 8, 2, 2, -4, 4, -2, -2, -8, 8, 2, 2, -4, 4, -2, -2, -8, 2, -4, -4, -10, -2, -8, -8, -14]
    have co : ∀ s∈range 32, coef none (some (2:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (8:ℤ)*v D 2 + (2:ℤ)*v D 3 + (10:ℤ)*v D 4 + (4:ℤ)*v D 5 + (4:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-4:ℤ)*v D 11 + (4:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-4:ℤ)*v D 19 + (4:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-4:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-10:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D none sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D none sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D none sing 2 (by decide)
    have yes8 : 1 ≤ v D 8 := vsing D none sing 3 (by decide)
    have yes16 : 1 ≤ v D 16 := vsing D none sing 4 (by decide)
    have hi27 : v D 27 ≤ 1 := vhi D 27
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
    have cl21_15 : v D 21 + v D 15 ≤ 1 + v D 5 := vmeet D closed 21 15
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
    have cl26_19 : v D 26 + v D 19 ≤ 1 + v D 18 := vmeet D closed 26 19
    have cl26_25 : v D 26 + v D 25 ≤ 1 + v D 24 := vmeet D closed 26 25
    have cl28_23 : v D 28 + v D 23 ≤ 1 + v D 20 := vmeet D closed 28 23
    have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
    have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
    have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
    have cl29_22 : v D 29 + v D 22 ≤ 1 + v D 20 := vmeet D closed 29 22
    have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
    have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
    have cl30_13 : v D 30 + v D 13 ≤ 1 + v D 12 := vmeet D closed 30 13
    linarith only [yes0, yes1, yes2, yes4, yes8, yes16, hi27, hi31, cl19_15, cl21_15, cl23_15, cl25_23, cl26_19, cl26_25, cl28_23, cl29_7, cl29_11, cl29_14, cl29_22, cl30_7, cl30_11, cl30_13]

  have case53 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, none≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (_forces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef none (some (3:Fin 5)) s*v D s := by
    let W : List ℤ := [14, 8, 8, 2, 8, 2, 2, -4, 10, 4, 4, -2, 4, -2, -2, -8, 8, 2, 2, -4, 2, -4, -4, -10, 4, -2, -2, -8, -2, -8, -8, -14]
    have co : ∀ s∈range 32, coef none (some (3:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (8:ℤ)*v D 2 + (2:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-4:ℤ)*v D 7 + (10:ℤ)*v D 8 + (4:ℤ)*v D 9 + (4:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (4:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-4:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-4:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-10:ℤ)*v D 23 + (4:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D none sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D none sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D none sing 2 (by decide)
    have yes8 : 1 ≤ v D 8 := vsing D none sing 3 (by decide)
    have yes16 : 1 ≤ v D 16 := vsing D none sing 4 (by decide)
    have hi23 : v D 23 ≤ 1 := vhi D 23
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl19_7 : v D 19 + v D 7 ≤ 1 + v D 3 := vmeet D closed 19 7
    have cl21_7 : v D 21 + v D 7 ≤ 1 + v D 5 := vmeet D closed 21 7
    have cl22_19 : v D 22 + v D 19 ≤ 1 + v D 18 := vmeet D closed 22 19
    have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
    have cl23_14 : v D 23 + v D 14 ≤ 1 + v D 6 := vmeet D closed 23 14
    have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
    have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
    have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
    have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
    have cl29_15 : v D 29 + v D 15 ≤ 1 + v D 13 := vmeet D closed 29 15
    have cl29_26 : v D 29 + v D 26 ≤ 1 + v D 24 := vmeet D closed 29 26
    have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
    have cl30_13 : v D 30 + v D 13 ≤ 1 + v D 12 := vmeet D closed 30 13
    linarith only [yes0, yes1, yes2, yes4, yes8, yes16, hi23, hi31, cl19_7, cl21_7, cl22_19, cl22_21, cl23_14, cl25_23, cl27_15, cl28_27, cl29_11, cl29_15, cl29_26, cl30_11, cl30_13]

  have case54 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, none≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (_forces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j) :
      0 ≤ ∑ s∈range 32, coef none (some (4:Fin 5)) s*v D s := by
    let W : List ℤ := [14, 8, 8, 2, 8, 2, 2, -4, 8, 2, 2, -4, 2, -4, -4, -10, 10, 4, 4, -2, 4, -2, -2, -8, 4, -2, -2, -8, -2, -8, -8, -14]
    have co : ∀ s∈range 32, coef none (some (4:Fin 5)) s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (8:ℤ)*v D 2 + (2:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-4:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-4:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-4:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-10:ℤ)*v D 15 + (10:ℤ)*v D 16 + (4:ℤ)*v D 17 + (4:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (4:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (4:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D none sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D none sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D none sing 2 (by decide)
    have yes8 : 1 ≤ v D 8 := vsing D none sing 3 (by decide)
    have hi15 : v D 15 ≤ 1 := vhi D 15
    have yes16 : 1 ≤ v D 16 := vsing D none sing 4 (by decide)
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl11_7 : v D 11 + v D 7 ≤ 1 + v D 3 := vmeet D closed 11 7
    have cl14_11 : v D 14 + v D 11 ≤ 1 + v D 10 := vmeet D closed 14 11
    have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
    have cl23_13 : v D 23 + v D 13 ≤ 1 + v D 5 := vmeet D closed 23 13
    have cl25_15 : v D 25 + v D 15 ≤ 1 + v D 9 := vmeet D closed 25 15
    have cl27_23 : v D 27 + v D 23 ≤ 1 + v D 19 := vmeet D closed 27 23
    have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
    have cl29_19 : v D 29 + v D 19 ≤ 1 + v D 17 := vmeet D closed 29 19
    have cl29_22 : v D 29 + v D 22 ≤ 1 + v D 20 := vmeet D closed 29 22
    have cl29_26 : v D 29 + v D 26 ≤ 1 + v D 24 := vmeet D closed 29 26
    have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
    have cl30_19 : v D 30 + v D 19 ≤ 1 + v D 18 := vmeet D closed 30 19
    have cl30_21 : v D 30 + v D 21 ≤ 1 + v D 20 := vmeet D closed 30 21
    linarith only [yes0, yes1, yes2, yes4, yes8, hi15, yes16, hi31, cl11_7, cl14_11, cl14_13, cl23_13, cl25_15, cl27_23, cl28_27, cl29_19, cl29_22, cl29_26, cl30_7, cl30_19, cl30_21]

  have case55 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
      (sing : ∀ i : Fin 5, none≠some i → {i}∈D)
      (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
      (_forces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,none=some j) :
      0 ≤ ∑ s∈range 32, coef none none s*v D s := by
    let W : List ℤ := [15, 9, 9, 3, 9, 3, 3, -3, 9, 3, 3, -3, 3, -3, -3, -9, 9, 3, 3, -3, 3, -3, -3, -9, 3, -3, -3, -9, -3, -9, -9, -15]
    have co : ∀ s∈range 32, coef none none s = W[s]! := by decide +kernel
    rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change 0 ≤ (15:ℤ)*v D 0 + (9:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-15:ℤ)*v D 31
    have yes0 : 1 ≤ v D 0 := vbot D bot
    have yes1 : 1 ≤ v D 1 := vsing D none sing 0 (by decide)
    have yes2 : 1 ≤ v D 2 := vsing D none sing 1 (by decide)
    have yes4 : 1 ≤ v D 4 := vsing D none sing 2 (by decide)
    have yes8 : 1 ≤ v D 8 := vsing D none sing 3 (by decide)
    have yes16 : 1 ≤ v D 16 := vsing D none sing 4 (by decide)
    have hi29 : v D 29 ≤ 1 := vhi D 29
    have hi30 : v D 30 ≤ 1 := vhi D 30
    have hi31 : v D 31 ≤ 1 := vhi D 31
    have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
    have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
    have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
    have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
    have cl26_19 : v D 26 + v D 19 ≤ 1 + v D 18 := vmeet D closed 26 19
    have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
    have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
    have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
    have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
    have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
    have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
    have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
    linarith only [yes0, yes1, yes2, yes4, yes8, yes16, hi29, hi30, hi31, cl14_13, cl22_21, cl23_15, cl25_23, cl26_19, cl27_7, cl27_15, cl28_27, cl29_7, cl29_11, cl30_7, cl30_11]
  rw [expand]
  cases a with
  | none =>
    cases b with
    | none => exact case55 D bot sing closed forces
    | some j =>
      fin_cases j
      · exact case50 D bot sing closed forces
      · exact case51 D bot sing closed forces
      · exact case52 D bot sing closed forces
      · exact case53 D bot sing closed forces
      · exact case54 D bot sing closed forces
  | some i =>
    cases b with
    | none =>
      fin_cases i
      · exact case05 D bot sing closed forces
      · exact case15 D bot sing closed forces
      · exact case25 D bot sing closed forces
      · exact case35 D bot sing closed forces
      · exact case45 D bot sing closed forces
    | some j =>
      fin_cases i <;> fin_cases j
      · exact (hsep 0 rfl rfl).elim
      · exact case01 D bot sing closed forces
      · exact case02 D bot sing closed forces
      · exact case03 D bot sing closed forces
      · exact case04 D bot sing closed forces
      · exact case10 D bot sing closed forces
      · exact (hsep 1 rfl rfl).elim
      · exact case12 D bot sing closed forces
      · exact case13 D bot sing closed forces
      · exact case14 D bot sing closed forces
      · exact case20 D bot sing closed forces
      · exact case21 D bot sing closed forces
      · exact (hsep 2 rfl rfl).elim
      · exact case23 D bot sing closed forces
      · exact case24 D bot sing closed forces
      · exact case30 D bot sing closed forces
      · exact case31 D bot sing closed forces
      · exact case32 D bot sing closed forces
      · exact (hsep 3 rfl rfl).elim
      · exact case34 D bot sing closed forces
      · exact case40 D bot sing closed forces
      · exact case41 D bot sing closed forces
      · exact case42 D bot sing closed forces
      · exact case43 D bot sing closed forces
      · exact (hsep 4 rfl rfl).elim
end OMA.FivePartner

namespace OMA.FiveTransport
open Finset
variable {α β : Type} [DecidableEq α] [DecidableEq β]

private theorem transpose_layer {U : Finset α} (S : Finset (Finset α))
    (f : Finset α → Finset α) (hf : ∀ A ∈ S, f A ⊆ U) (m : ℕ) (c : Finset α → ℝ) :
    (∑ A ∈ S, ∑ B ∈ (f A).powersetCard m, c B) =
      ∑ B ∈ U.powersetCard m, ((S.filter (fun A => B ⊆ f A)).card : ℝ) * c B  := by
  classical
  calc
    _ = ∑ A ∈ S, ∑ B ∈ U.powersetCard m, if B ⊆ f A then c B else 0 := by
      apply sum_congr rfl
      intro A hA
      rw [← sum_filter]
      congr 1
      ext B
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun ⟨h,hm⟩ => ⟨⟨h.trans (hf A hA),hm⟩,h⟩, fun ⟨⟨_,hm⟩,h⟩ => ⟨h,hm⟩⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro B _
      rw [← sum_filter]
      simp

theorem point_excess {U : Finset α} (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U)
    (m : ℕ) (c : Finset α → ℝ) (k : α) :
    (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) -
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) =
    ∑ B ∈ U.powersetCard m, c B * (if k ∈ B then 0 else ((fun {γ : Type} [DecidableEq γ] (F : Finset (Finset γ)) (B : Finset γ) (k : γ) => ((F.filter (B ⊆ ·)).card : ℤ) - 2*((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℤ)) F B k : ℝ))  := by
  let balance {γ : Type} [DecidableEq γ] (F : Finset (Finset γ)) (B : Finset γ) (k : γ) := ((F.filter (B ⊆ ·)).card : ℤ) - 2*((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℤ)
  change (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) -
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) =
      ∑ B ∈ U.powersetCard m, c B * (if k ∈ B then 0 else (balance F B k : ℝ))
  classical
  rw [transpose_layer (F.filter (k ∈ ·)) (fun A => A.erase k)
        (fun A hA => (erase_subset k A).trans (hsub A (mem_filter.mp hA).1)) m c,
      transpose_layer (F.filter (k ∉ ·)) (fun A => A)
        (fun A hA => hsub A (mem_filter.mp hA).1) m c,← sum_sub_distrib]
  apply sum_congr rfl
  intro B _
  by_cases hk : k ∈ B
  · have hl : ((F.filter (k ∈ ·)).filter fun A => B ⊆ A.erase k) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun A ha => notMem_erase k A ((mem_filter.mp ha).2 hk)
    have hr : ((F.filter (k ∉ ·)).filter fun A => B ⊆ A) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun A ha =>
        (mem_filter.mp (mem_filter.mp ha).1).2 ((mem_filter.mp ha).2 hk)
    simp [hl,hr,hk]
  · have cnt := card_filter_add_card_filter_not (s := F.filter (B ⊆ ·)) (fun A => k ∈ A)
    simp only [filter_filter] at cnt
    have ce : (((F.filter (fun A => B ⊆ A ∧ k ∈ A)).card : ℝ) +
                ((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℝ)) =
                ((F.filter (B ⊆ ·)).card : ℝ) := by exact_mod_cast cnt
    simp only [filter_filter,subset_erase,hk,not_false_eq_true,and_true,
      if_false,balance,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    simp only [and_comm (a := k ∈ _) (b := B ⊆ _),and_comm (a := k ∉ _) (b := B ⊆ _)]
    rw [← ce]
    ring

theorem weighted_transfer {U : Finset α} (hu : U.Nonempty)
    (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U) (m : ℕ)
    (w : α → ℕ) (hw : ∀ k ∈ U, 0 < w k)
    (hscore : ∀ B ∈ U.powersetCard m, 0 ≤ ∑ k ∈ U \ B, (w k : ℤ)*(fun {γ : Type} [DecidableEq γ] (F : Finset (Finset γ)) (B : Finset γ) (k : γ) => ((F.filter (B ⊆ ·)).card : ℤ) - 2*((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℤ)) F B k)
    (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B) :
    ∃ k ∈ U, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B  := by
  let balance {γ : Type} [DecidableEq γ] (F : Finset (Finset γ)) (B : Finset γ) (k : γ) := ((F.filter (B ⊆ ·)).card : ℤ) - 2*((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℤ)
  classical
  by_contra! neg
  have bad : ∀ k ∈ U,
      (∑ B ∈ U.powersetCard m, (w k : ℝ)*(c B*(if k ∈ B then 0 else (balance F B k:ℝ)))) < 0 := by
    intro k hk
    rw [← mul_sum,← point_excess F hsub]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hw k hk) (sub_neg.mpr (neg k hk))
  have hneg := sum_neg bad hu
  rw [sum_comm] at hneg
  refine (not_lt_of_ge (sum_nonneg fun B hB => ?_)) hneg
  have eq : (∑ k ∈ U, (w k : ℝ)*(c B*(if k ∈ B then 0 else (balance F B k:ℝ)))) =
       c B * (∑ k ∈ U \ B, (w k : ℝ)*(balance F B k:ℝ)) := by
    rw [mul_sum,sdiff_eq_filter, sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases h : k ∈ B
    · simp [h]
    · simp [h]; ring
  rw [eq]
  apply mul_nonneg (hc B)
  have hb : 0 ≤ ∑ k∈U \ B, (w k : ℤ)*balance F B k := hscore B hB
  exact_mod_cast hb

lemma column_map (f : α ↪ β) (D : Finset (Finset α)) (i : α) :
    (fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) => D.filter (i ∈ ·)) (D.map (mapEmbedding f).toEmbedding) (f i) =
    ((fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) => D.filter (i ∈ ·)) D i).map (mapEmbedding f).toEmbedding  := by
  let column {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) := D.filter (i ∈ ·)
  change column (D.map (mapEmbedding f).toEmbedding) (f i) =
      (column D i).map (mapEmbedding f).toEmbedding
  simp [column, filter_map, Function.comp_def]

lemma score_map (f : α ↪ β) (D : Finset (Finset α)) (i : α) :
    (fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) => (D.card : ℤ) - 2*(((fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) => D.filter (i ∈ ·)) D i).card : ℤ)) (D.map (mapEmbedding f).toEmbedding) (f i) = (fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) => (D.card : ℤ) - 2*(((fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) => D.filter (i ∈ ·)) D i).card : ℤ)) D i  := by
  let column {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) := D.filter (i ∈ ·)
  let score {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) := (D.card : ℤ) - 2*((column D i).card : ℤ)
  change score (D.map (mapEmbedding f).toEmbedding) (f i) = score D i
  have cols : column (D.map (mapEmbedding f).toEmbedding) (f i) = (column D i).map (mapEmbedding f).toEmbedding := column_map f D i
  simp [score,cols]

theorem window_labels (D : Finset (Finset α)) (C : Finset α) {k : ℕ} (size : C.card=k) :
    ∃ (f : Fin k ↪ α) (L : Finset (Finset (Fin k))),
      (univ : Finset (Fin k)).map f=C ∧ L.map (mapEmbedding f).toEmbedding=(fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (C : Finset γ) => D.filter (· ⊆ C)) D C ∧
      ∀ A, A∈L ↔ A.map f ∈ D  := by
  let trace {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (C : Finset γ) := D.filter (· ⊆ C)
  change ∃ (f : Fin k ↪ α) (L : Finset (Finset (Fin k))),
        (univ : Finset (Fin k)).map f=C ∧ L.map (mapEmbedding f).toEmbedding=trace D C ∧
        ∀ A, A∈L ↔ A.map f ∈ D
  classical
  let e : Fin k ≃ C := Fintype.equivOfCardEq (by simp [size])
  let f : Fin k ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  have vals : (univ:Finset (Fin k)).map f = C := by
    ext v
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (e i).property
    · intro h
      obtain ⟨i,eq⟩ := e.surjective ⟨v,h⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val eq⟩
  let L := (univ : Finset (Fin k)).powerset.filter (fun A => A.map f ∈ D)
  have lm (A : Finset (Fin k)) : A ∈ L ↔ A.map f ∈ D := by simp [L]
  refine ⟨f,L,vals,?_,lm⟩
  ext A
  constructor
  · intro h
    obtain ⟨X,hX,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨(lm _).mp hX,(map_subset_map.mpr (subset_univ X)).trans_eq vals⟩
  · intro h
    obtain ⟨hD,hC⟩ := mem_filter.mp h
    let X := univ.filter (fun i => f i ∈ A)
    have eq : X.map f = A := by
      ext a
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hi).2
      · intro ha
        obtain ⟨i,_,rfl⟩ := mem_map.mp (vals ▸ hC ha)
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
    exact mem_map.mpr ⟨X,(lm _).mpr (eq ▸ hD),eq⟩

private theorem mark_some {k : ℕ} (f : Fin k ↪ α) (a : α) (i : Fin k) :
    (fun {γ : Type} [DecidableEq γ] {k : ℕ} (f : Fin k ↪ γ) (a : γ) => (if h : ∃ i, f i=a then some h.choose else (none : Option (Fin k)))) f a = some i ↔ f i = a  := by
  let mark {γ : Type} [DecidableEq γ] {k : ℕ} (f : Fin k ↪ γ) (a : γ) := (if h : ∃ i, f i=a then some h.choose else (none : Option (Fin k)))
  change mark f a = some i ↔ f i = a
  classical
  unfold mark
  split
  next h =>
    simp only [Option.some.injEq]
    constructor
    · exact fun eq => eq ▸ h.choose_spec
    · intro eq
      exact f.injective (h.choose_spec.trans eq.symm)
  next h =>
    simp
    exact fun eq => h ⟨i,eq⟩

theorem score_as_sum (D : Finset (Finset α)) (i : α) :
  (fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) => (D.card : ℤ) - 2*(((fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) => D.filter (i ∈ ·)) D i).card : ℤ)) D i = ∑ T∈D, (if i∈T then (-1:ℤ) else 1)  := by
  let column {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) := D.filter (i ∈ ·)
  let score {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) := (D.card : ℤ) - 2*((column D i).card : ℤ)
  change score D i = ∑ T∈D, (if i∈T then (-1:ℤ) else 1)
  have signed (T : Finset α) : (if i∈T then (-1:ℤ) else 1) = 1 - 2*(if i∈T then 1 else 0) := by
    split <;> decide
  simp_rw [signed]
  rw [sum_sub_distrib,←mul_sum]
  simp [score,column]

theorem five_partner_window
    (localFive : ∀ (L : Finset (Finset (Fin 5))) (a b : Option (Fin 5)),
      (∀ i, a=some i → b≠some i) → ∅∈L → (∀ i, a≠some i → {i}∈L) →
      (∀ X∈L,∀ Y∈L,X∩Y∈L) → (∀ X∈L, ∀ i, a=some i → i∈X → ∃ j∈X, b=some j) →
      0 ≤ ∑ T∈L, ∑ i : Fin 5, (if a=some i ∨ b=some i then (2:ℤ) else 3)*
          (if i∈T then -1 else 1))
    (D : Finset (Finset α)) (U C : Finset α) (a b : α) (hab : a≠b)
    (sub : C⊆U) (size : C.card=5) (bot : ∅∈D)
    (sing : ∀ i∈U, i≠a → {i}∈D) (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D, a∈X → b∈X) :
    0 ≤ ∑ i∈C, (if i=a ∨ i=b then (2:ℤ) else 3)*(fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) => (D.card : ℤ) - 2*(((fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) => D.filter (i ∈ ·)) D i).card : ℤ)) ((fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (C : Finset γ) => D.filter (· ⊆ C)) D C) i  := by
  let column {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) := D.filter (i ∈ ·)
  let trace {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (C : Finset γ) := D.filter (· ⊆ C)
  let score {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) := (D.card : ℤ) - 2*((column D i).card : ℤ)
  let mark {γ : Type} [DecidableEq γ] {k : ℕ} (f : Fin k ↪ γ) (a : γ) := (if h : ∃ i, f i=a then some h.choose else (none : Option (Fin k)))
  change 0 ≤ ∑ i∈C, (if i=a ∨ i=b then (2:ℤ) else 3)*score (trace D C) i
  classical
  obtain ⟨f,L,vals,same,lm⟩ := window_labels D C size
  have fIn (i) : f i ∈ C := vals ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have zero : ∅∈L := (lm _).mpr (by simpa using bot)
  have one (i) (hi : mark f a ≠ some i) : {i}∈L := by
    apply (lm _).mpr
    rw [map_singleton]
    exact sing _ (sub (fIn _)) (fun eq => hi ((mark_some ..).mpr eq))
  have two (X) (hX : X∈L) (Y) (hY : Y∈L) : X∩Y∈L := by
    apply (lm _).mpr
    rw [map_inter]
    exact closed _ ((lm _).mp hX) _ ((lm _).mp hY)
  have imp (X) (hX : X∈L) (i) (ai : mark f a = some i) (ix : i∈X) :
      ∃ j∈X, mark f b=some j := by
    have inm : a ∈ X.map f := mem_map.mpr ⟨i,ix,(mark_some ..).mp ai⟩
    obtain ⟨j,jx,eq⟩ := mem_map.mp (forces _ ((lm _).mp hX) inm)
    exact ⟨j,jx,(mark_some ..).mpr eq⟩
  have sep (i) (ai : mark f a=some i) (bi : mark f b=some i) : False :=
    hab (((mark_some ..).mp ai).symm.trans ((mark_some ..).mp bi))
  have h := localFive L (mark f a) (mark f b) sep zero one two imp
  have markEq (x : α) (i : Fin 5) : mark f x=some i ↔ f i=x := mark_some f x i
  simp only [markEq] at h
  rw [sum_comm] at h
  have es : L.map (mapEmbedding f).toEmbedding = trace D C := same
  rw [←es,←vals,sum_map]
  have sm (i : Fin 5) : score (L.map (mapEmbedding f).toEmbedding) (f i) = score L i := score_map f L i
  have sa (i : Fin 5) : score L i = ∑ T∈L, (if i∈T then (-1:ℤ) else 1) := score_as_sum L i
  simpa only [sm,sa,mul_sum] using h

theorem complement_empty {U : Finset α} {F : Finset (Finset α)} (hU : U ∈ F) :
    ∅ ∈ (fun {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) => F.image (fun A => U \ A)) U F  := by
  let complementFamily {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) := F.image (fun A => U \ A)
  change ∅ ∈ complementFamily U F
  exact mem_image.mpr ⟨U,hU,by simp⟩

theorem complement_closed {U : Finset α} {F : Finset (Finset α)}
    (union : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∀ A ∈ (fun {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) => F.image (fun A => U \ A)) U F, ∀ B ∈ (fun {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) => F.image (fun A => U \ A)) U F, A ∩ B ∈ (fun {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) => F.image (fun A => U \ A)) U F  := by
  let complementFamily {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) := F.image (fun A => U \ A)
  change ∀ A ∈ complementFamily U F, ∀ B ∈ complementFamily U F, A ∩ B ∈ complementFamily U F
  intro A ha B hb
  obtain ⟨X,hX,rfl⟩ := mem_image.mp ha
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨X∪Y,union _ hX _ hY,sdiff_union_distrib _ _ _⟩

private theorem reverse_subset {U B A : Finset α} (hb : B ⊆ U) :
    U \ A ⊆ U \ B ↔ B ⊆ A  := by
  constructor
  · intro h x hx
    by_contra n
    exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hb hx,n⟩))).2 hx
  · intro h x hx
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hu,fun hx => hn (h hx)⟩

private theorem comp_card (U : Finset α) (S : Finset (Finset α))
    (hs : ∀ A ∈ S, A ⊆ U) : ((fun {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) => F.image (fun A => U \ A)) U S).card = S.card  := by
  let complementFamily {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) := F.image (fun A => U \ A)
  change (complementFamily U S).card = S.card
  apply card_image_of_injOn
  intro A ha B hb h
  have eq := congrArg (fun X : Finset α => U \ X) h
  simpa [sdiff_sdiff_eq_sdiff_union (hs A ha),sdiff_sdiff_eq_sdiff_union (hs B hb)] using eq

private theorem trace_complement {U B : Finset α} {F : Finset (Finset α)} (hb : B ⊆ U) :
    (fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (C : Finset γ) => D.filter (· ⊆ C)) ((fun {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) => F.image (fun A => U \ A)) U F) (U \ B) = (fun {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) => F.image (fun A => U \ A)) U (F.filter (B ⊆ ·))  := by
  let trace {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (C : Finset γ) := D.filter (· ⊆ C)
  let complementFamily {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) := F.image (fun A => U \ A)
  change trace (complementFamily U F) (U \ B) = complementFamily U (F.filter (B ⊆ ·))
  ext Y
  simp only [trace,complementFamily,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨A,hA,rfl⟩,hY⟩
    exact ⟨A,⟨hA,(reverse_subset hb).mp hY⟩,rfl⟩
  · rintro ⟨A,⟨hA,hY⟩,rfl⟩
    exact ⟨⟨A,hA,rfl⟩,(reverse_subset hb).mpr hY⟩

private theorem column_complement {U : Finset α} {F : Finset (Finset α)} {i : α} (hi : i∈U) :
    (fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) => D.filter (i ∈ ·)) ((fun {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) => F.image (fun A => U \ A)) U F) i = (fun {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) => F.image (fun A => U \ A)) U (F.filter (i ∉ ·))  := by
  let column {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) := D.filter (i ∈ ·)
  let complementFamily {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) := F.image (fun A => U \ A)
  change column (complementFamily U F) i = complementFamily U (F.filter (i ∉ ·))
  ext Y
  simp only [column,complementFamily,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨A,hA,rfl⟩,hY⟩
    exact ⟨A,⟨hA,(mem_sdiff.mp hY).2⟩,rfl⟩
  · rintro ⟨A,⟨hA,hY⟩,rfl⟩
    exact ⟨⟨A,hA,rfl⟩,mem_sdiff.mpr ⟨hi,hY⟩⟩

theorem complement_score {U B : Finset α} {F : Finset (Finset α)} {i : α}
    (hsub : ∀ A ∈ F, A ⊆ U) (hB : B ⊆ U) (hi : i ∈ U) :
    (fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) => (D.card : ℤ) - 2*(((fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) => D.filter (i ∈ ·)) D i).card : ℤ)) ((fun {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (C : Finset γ) => D.filter (· ⊆ C)) ((fun {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) => F.image (fun A => U \ A)) U F) (U \ B)) i = (fun {γ : Type} [DecidableEq γ] (F : Finset (Finset γ)) (B : Finset γ) (k : γ) => ((F.filter (B ⊆ ·)).card : ℤ) - 2*((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℤ)) F B i  := by
  let column {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) := D.filter (i ∈ ·)
  let trace {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (C : Finset γ) := D.filter (· ⊆ C)
  let score {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) := (D.card : ℤ) - 2*((column D i).card : ℤ)
  let balance {γ : Type} [DecidableEq γ] (F : Finset (Finset γ)) (B : Finset γ) (k : γ) := ((F.filter (B ⊆ ·)).card : ℤ) - 2*((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℤ)
  let complementFamily {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) := F.image (fun A => U \ A)
  change score (trace (complementFamily U F) (U \ B)) i = balance F B i
  let S := F.filter (B ⊆ ·)
  have et : trace (complementFamily U F) (U \ B) = complementFamily U S := trace_complement hB
  have ec : column (complementFamily U S) i = complementFamily U (S.filter (i ∉ ·)) := column_complement hi
  change ((trace (complementFamily U F) (U \ B)).card : ℤ) - 2*((column (trace (complementFamily U F) (U \ B)) i).card : ℤ) = balance F B i
  rw [et,ec]
  have h₁ : ∀ A ∈ F.filter (B ⊆ ·), A ⊆ U := fun A h => hsub A (mem_filter.mp h).1
  have c₁ : (complementFamily U S).card = S.card := comp_card U S h₁
  have c₂ : (complementFamily U (S.filter (i ∉ ·))).card = (S.filter (i ∉ ·)).card := comp_card U _ (fun A h => h₁ A (mem_filter.mp h).1)
  rw [c₁,c₂]
  dsimp only [S]
  simp [balance,filter_filter]

theorem missing_singleton_forces (D : Finset (Finset α)) (U : Finset α) (a : α)
    (size : 1 < U.card) (missing : {a}∉D) (sub : ∀ X∈D, X⊆U)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D) :
    ∃ b∈U, a≠b ∧ ∀ X∈D, a∈X → b∈X  := by
  let column {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) := D.filter (i ∈ ·)
  by_cases active : (column D a).Nonempty
  · obtain ⟨S,hS,minimal⟩ := (column D a).exists_min_image Finset.card active
    obtain ⟨sD,aS⟩ := mem_filter.mp hS
    have big : 1 < S.card := by
      by_contra! small
      have same : {a}=S := eq_of_subset_of_card_le (singleton_subset_iff.mpr aS) (by simpa using small)
      exact missing (same ▸ sD)
    obtain ⟨b,bS,ne⟩ := exists_mem_ne big a
    refine ⟨b,sub _ sD bS,ne.symm,fun X xD aX => ?_⟩
    have hXS : S∩X ∈ column D a := mem_filter.mpr ⟨closed _ sD _ xD,mem_inter.mpr ⟨aS,aX⟩⟩
    have eq := eq_of_subset_of_card_le (inter_subset_left (s₂:=X)) (minimal _ hXS)
    exact (mem_inter.mp (eq ▸ bS)).2
  · obtain ⟨b,bU,ne⟩ := exists_mem_ne size a
    exact ⟨b,bU,ne.symm,fun X xD aX => (active ⟨X,mem_filter.mpr ⟨xD,aX⟩⟩).elim⟩

theorem one_missing_weights
    (localFive : ∀ (L : Finset (Finset (Fin 5))) (a b : Option (Fin 5)),
      (∀ i, a=some i → b≠some i) → ∅∈L → (∀ i, a≠some i → {i}∈L) →
      (∀ X∈L,∀ Y∈L,X∩Y∈L) → (∀ X∈L, ∀ i, a=some i → i∈X → ∃ j∈X, b=some j) →
      0 ≤ ∑ T∈L, ∑ i : Fin 5, (if a=some i ∨ b=some i then (2:ℤ) else 3)*
        (if i∈T then -1 else 1))
    (U : Finset α) (F : Finset (Finset α)) (hU : U∈F) (hsub : ∀ X∈F,X⊆U)
    (union : ∀ X∈F,∀ Y∈F,X∪Y∈F) (m : ℕ) (size : U.card=m+5)
    (a : α) (aU : a∈U) (miss : U.erase a∉F) (others : ∀ i∈U, i≠a → U.erase i∈F) :
    ∃ b∈U, a≠b ∧ ∀ B∈U.powersetCard m,
      0 ≤ ∑ i∈U \ B, (if i=a ∨ i=b then (2:ℤ) else 3)*(fun {γ : Type} [DecidableEq γ] (F : Finset (Finset γ)) (B : Finset γ) (k : γ) => ((F.filter (B ⊆ ·)).card : ℤ) - 2*((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℤ)) F B i  := by
  let column {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) := D.filter (i ∈ ·)
  let trace {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (C : Finset γ) := D.filter (· ⊆ C)
  let score {γ : Type} [DecidableEq γ] (D : Finset (Finset γ)) (i : γ) := (D.card : ℤ) - 2*((column D i).card : ℤ)
  let balance {γ : Type} [DecidableEq γ] (F : Finset (Finset γ)) (B : Finset γ) (k : γ) := ((F.filter (B ⊆ ·)).card : ℤ) - 2*((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℤ)
  let complementFamily {γ : Type} [DecidableEq γ] (U : Finset γ) (F : Finset (Finset γ)) := F.image (fun A => U \ A)
  change ∃ b∈U, a≠b ∧ ∀ B∈U.powersetCard m,
        0 ≤ ∑ i∈U \ B, (if i=a ∨ i=b then (2:ℤ) else 3)*balance F B i
  classical
  let D := complementFamily U F
  have sub (X) (xD : X∈D) : X⊆U := by
    obtain ⟨Y,_,rfl⟩ := mem_image.mp xD
    exact sdiff_subset
  have sing_iff (i) (hu : i∈U) : {i}∈D ↔ U.erase i∈F := by
    have top : U \ (U.erase i) = {i} := by
      ext x
      by_cases eq : x=i
      · subst x; simp [hu]
      · simp [eq]
    constructor
    · intro hx
      obtain ⟨Y,YF,eq⟩ := mem_image.mp hx
      have recover : Y = U.erase i := by
        ext x
        have iff := Finset.ext_iff.mp eq x
        simp only [mem_sdiff,mem_singleton] at iff
        simp only [mem_erase]
        constructor
        · intro xy
          exact ⟨fun e => ((iff.mpr e).2 xy),hsub _ YF xy⟩
        · intro hx
          by_contra absent
          exact hx.1 (iff.mp ⟨hx.2,absent⟩)
      exact recover ▸ YF
    · intro h
      exact mem_image.mpr ⟨U.erase i,h,top⟩
  have closed := complement_closed (U:=U) union
  obtain ⟨b,bU,ab,forces⟩ := missing_singleton_forces D U a (by omega)
    (fun h => miss ((sing_iff _ aU).mp h)) sub closed
  refine ⟨b,bU,ab,fun B hB => ?_⟩
  obtain ⟨bSub,bSize⟩ := mem_powersetCard.mp hB
  have five : (U \ B).card=5 := by rw [card_sdiff_of_subset bSub,size,bSize]; omega
  have hs := five_partner_window localFive D U (U \ B) a b ab sdiff_subset five
    (complement_empty hU) (fun i iU ne => (sing_iff _ iU).mpr (others _ iU ne)) closed forces
  apply hs.trans_eq
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun z : ℤ => (if i=a ∨ i=b then (2:ℤ) else 3)*z) (complement_score hsub bSub (mem_sdiff.mp hi).1)

theorem one_missing_coordinate
    (localFive : ∀ (L : Finset (Finset (Fin 5))) (a b : Option (Fin 5)),
      (∀ i, a=some i → b≠some i) → ∅∈L → (∀ i, a≠some i → {i}∈L) →
      (∀ X∈L,∀ Y∈L,X∩Y∈L) → (∀ X∈L, ∀ i, a=some i → i∈X → ∃ j∈X, b=some j) →
      0 ≤ ∑ T∈L, ∑ i : Fin 5, (if a=some i ∨ b=some i then (2:ℤ) else 3)*
        (if i∈T then -1 else 1))
    (U : Finset α) (F : Finset (Finset α)) (hU : U∈F) (hsub : ∀ X∈F,X⊆U)
    (union : ∀ X∈F,∀ Y∈F,X∪Y∈F) (m : ℕ) (size : U.card=m+5)
    (a : α) (aU : a∈U) (miss : U.erase a∉F) (others : ∀ i∈U, i≠a → U.erase i∈F)
    (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B) :
    ∃ k∈U, (∑ A∈F.filter (k ∉ ·), ∑ B∈A.powersetCard m, c B) ≤
      ∑ A∈F.filter (k ∈ ·), ∑ B∈(A.erase k).powersetCard m, c B  := by
  obtain ⟨b,_,_,bound⟩ := one_missing_weights localFive U F hU hsub union m size a aU miss others
  let w (i : α) : ℕ := if i=a ∨ i=b then 2 else 3
  have pos (i : α) (_ : i∈U) : 0 < w i := by dsimp [w]; split <;> decide
  apply weighted_transfer ⟨a,aU⟩ F hsub m w pos _ c hc
  intro B hB
  simpa [w,apply_ite] using bound B hB

end OMA.FiveTransport


namespace OMA.SevenSinks
open Finset OMA.FiveTransport
variable {α : Type} [DecidableEq α]

/--Cardinal costs for exchanging a member of the seven-point set with the forced point. -/
theorem local_bound (D : Finset (Finset α)) (W S : Finset α) (a b : α)
    (size : W.card=5) (sinks : S.card=7) (aW : a∈W) (aS : a∉S) (bS : b∈S)
    (empty : ∅∈D) (sing : ∀ j∈S,{j}∈D) (force : ∀X∈D,a∈X → b∈X) :
    (if b∈W then -((S \ W).card:ℤ) else ((S ∩ W).card:ℤ)) ≤ (((D.filter (· ⊆ W)).card:ℤ)-2*(((D.filter (· ⊆ W)).filter (a∈·)).card:ℤ)) := by
  let trace (E : Finset (Finset α)) (C : Finset α) := E.filter (· ⊆ C)
  let score (E : Finset (Finset α)) (i : α) := (E.card:ℤ)-2*((E.filter (i∈·)).card:ℤ)
  change _ ≤ score (trace D W) a
  classical
  let L := trace D W
  let hi := L.filter (a∈·)
  let lo := L.filter (a∉·)
  have htot : hi.card + lo.card=L.card := card_filter_add_card_filter_not (fun A => a∈A)
  have sc : score L a = (lo.card:ℤ)-(hi.card:ℤ) := by
    change (L.card:ℤ)-2*(hi.card:ℤ)=_
    omega
  have ca : 1+(S∩W).card≤lo.card := by
    let N := (S∩W).image (fun j => ({j}:Finset α))
    have zero : (∅:Finset α)∉N := by simp [N]
    have inj : Function.Injective (fun j:α => ({j}:Finset α)) := by intro j k h;simpa using h
    have c : (insert ∅ N).card=1+(S∩W).card := by
      rw [card_insert_of_notMem zero,show N.card=(S∩W).card from card_image_of_injective _ inj,Nat.add_comm]
    rw [←c]
    apply card_le_card
    intro A h
    rcases mem_insert.mp h with rfl|h
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨empty,empty_subset _⟩,notMem_empty _⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨jS,jW⟩ := mem_inter.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨sing j jS,singleton_subset_iff.mpr jW⟩,
        fun eq => aS (mem_singleton.mp eq ▸ jS)⟩
  change _ ≤ score L a
  rw [sc]
  by_cases bw : b∈W
  · rw [if_pos bw]
    have ab : a≠b := fun eq => aS (eq ▸ bS)
    let K : Finset α := {a,b}
    have kW : K⊆W := insert_subset_iff.mpr ⟨aW,singleton_subset_iff.mpr bw⟩
    have tw : K.card=2 := by simp [K,ab]
    have kk (X) (hx : X∈hi) : K⊆X := by
      obtain ⟨hL,ax⟩ := mem_filter.mp hx
      have xD := (mem_filter.mp hL).1
      exact insert_subset_iff.mpr ⟨ax,singleton_subset_iff.mpr (force X xD ax)⟩
    have bound : hi.card≤((W\K).powerset).card := by
      apply card_le_card_of_injOn (fun X => X\K)
      · intro X hx
        exact mem_powerset.mpr (sdiff_subset_sdiff_left K ((mem_filter.mp (mem_filter.mp hx).1).2))
      · intro X hx Y hy eq
        change X\K=Y\K at eq
        rw [← union_sdiff_of_subset (kk X hx),← union_sdiff_of_subset (kk Y hy),eq]
    rw [card_powerset,card_sdiff_of_subset kW,size,tw] at bound
    have part := card_sdiff_add_card_inter S W
    omega
  · rw [if_neg bw]
    have zero : hi=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      obtain ⟨xl,ax⟩ := mem_filter.mp hx
      obtain ⟨xd,xw⟩ := mem_filter.mp xl
      exact bw (xw (force _ xd ax))
    rw [zero,card_empty,Nat.cast_zero,sub_zero]
    omega

theorem swap_mass (U : Finset α) (m : ℕ) (a b j : α) (ab : a≠b) (bU : b∈U)
    (x : α→ℝ) (hx : ∀ k,0≤x k) (less : x j≤x b) :
    (∑ B∈(U.powersetCard m).filter (fun B => a∉B ∧ j∈B ∧ b∉B), ∏i∈B,x i) ≤
      ∑ B∈(U.powersetCard m).filter (fun B => a∉B ∧ b∈B ∧ j∉B), ∏i∈B,x i := by
  classical
  by_cases same : j=b
  · subst j;simp
  let L := (U.powersetCard m).filter (fun B => a∉B ∧ j∈B ∧ b∉B)
  let R := (U.powersetCard m).filter (fun B => a∉B ∧ b∈B ∧ j∉B)
  let f (B : Finset α) := insert b (B.erase j)
  have props (B) (h : B∈L) : B⊆U ∧ B.card=m ∧ a∉B ∧ j∈B ∧ b∉B :=
    ⟨(mem_powersetCard.mp (mem_filter.mp h).1).1,(mem_powersetCard.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have recover (B) (h : B∈L) : insert j ((f B).erase b)=B := by
    obtain ⟨_,_,_,hj,hb⟩ := props _ h
    have hb' : b∉B.erase j := fun y => hb (mem_of_mem_erase y)
    simp [f,hb',hj]
  have inj : Set.InjOn f ↑L := by
    intro B hb C hc eq
    rw [←recover B hb,←recover C hc,eq]
  have sub : L.image f ⊆ R := by
    intro C hC
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hC
    obtain ⟨bu,bs,ba,bj,bb⟩ := props _ hB
    have hb' : b∉B.erase j := fun y => bb (mem_of_mem_erase y)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨bU,(erase_subset _ _).trans bu⟩,?_⟩,?_⟩
    · change (insert b (B.erase j)).card=m
      rw [card_insert_of_notMem hb',card_erase_of_mem bj]
      have := card_pos.mpr ⟨j,bj⟩;omega
    · exact ⟨fun ha => (mem_insert.mp ha).elim ab (fun y => ba (mem_of_mem_erase y)),mem_insert_self _ _,
        fun hj => (mem_insert.mp hj).elim same (notMem_erase j B)⟩
  have mono (B) (hB : B∈L) : (∏i∈B,x i) ≤ ∏i∈f B,x i := by
    obtain ⟨_,_,_,bj,bb⟩ := props _ hB
    have hb' : b∉B.erase j := fun y => bb (mem_of_mem_erase y)
    change (∏ i∈B,x i) ≤ ∏ i∈insert b (B.erase j),x i
    rw [prod_insert hb']
    calc _ = x j * ∏i∈B.erase j,x i := (mul_prod_erase B x bj).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right less (prod_nonneg (fun i _ => hx i))
  calc
    _ ≤ ∑ B∈L,∏i∈f B,x i := sum_le_sum mono
    _ = ∑ C∈L.image f,∏i∈C,x i := (sum_image (f:=fun C : Finset α => ∏ i∈C,x i) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun C _ _ => prod_nonneg (fun i _ => hx i))

theorem flow (U S : Finset α) (m : ℕ) (a b : α) (ab : a≠b) (bU : b∈U)
    (x : α→ℝ) (hx : ∀k,0≤x k) (great : ∀j∈S,x j≤x b) :
    0 ≤ ∑ B∈(U.powersetCard m).filter (a ∉ ·), (∏i∈B,x i)*
      (if b∈B then ((S\B).card:ℝ) else -((S∩B).card:ℝ)) := by
  classical
  let Q := (U.powersetCard m).filter (a∉·)
  let w (B : Finset α) := ∏ i∈B,x i
  let pos (j : α) (B : Finset α) : ℝ := if b∈B ∧ j∉B then w B else 0
  let neg (j : α) (B : Finset α) : ℝ := if j∈B ∧ b∉B then w B else 0
  have marg (j) (jS : j∈S) : (∑ B∈Q,neg j B) ≤ ∑ B∈Q,pos j B := by
    dsimp only [pos,neg]
    rw [← sum_filter,← sum_filter]
    simp only [Q,filter_filter]
    apply swap_mass U m a b j ab bU x hx (great j jS)
  have point (B : Finset α) : (∑ j∈S,(pos j B-neg j B))=
      w B*(if b∈B then ((S\B).card:ℝ) else -((S∩B).card:ℝ)) := by
    by_cases bB : b∈B
    · simp only [pos,neg,bB,true_and,not_true_eq_false,and_false,if_false,sub_zero,if_true]
      rw [←sum_filter]
      simp [mul_comm, filter_notMem_eq_sdiff]
    · simp only [pos,neg,bB,false_and,not_false_eq_true,and_true,if_false,zero_sub]
      rw [sum_neg_distrib,←sum_filter]
      simp [mul_comm,filter_mem_eq_inter]
  have all := sum_le_sum marg
  rw [sum_comm, sum_comm (s:=S)] at all
  change 0 ≤ ∑ B∈Q, w B*(if b∈B then ((S\B).card:ℝ) else -((S∩B).card:ℝ))
  simp_rw [← point]
  simp only [sum_sub_distrib]
  linarith

/--Seven distinct present coatoms, each with a different forcing coordinate,
suffice for Phan's original product inequality in codimension five. The forcing
coordinates need not be pairwise distinct as a hypothesis. -/
theorem seven_coatoms (U : Finset α) (F : Finset (Finset α)) (hsub : ∀A∈F,A⊆U)
    (top : U∈F) (m : ℕ) (size : U.card=m+5) (S : Finset α) (sU : S⊆U)
    (seven : S.card=7) (coat : ∀b∈S,U.erase b∈F)
    (links : ∀b∈S,∃a∈U,a≠b ∧ ∀X∈F,a∉X → b∉X)
    (x : α→ℝ) (hx : ∀i,0≤x i) :
    ∃ k∈U, (∑ A∈F.filter (k∉·), ∑ B∈A.powersetCard m, ∏i∈B,x i) ≤
      ∑ A∈F.filter (k∈·), ∑ B∈(A.erase k).powersetCard m, ∏ i∈B,x i := by
  let balance (G : Finset (Finset α)) (C : Finset α) (i : α) :=
    ((G.filter (C⊆·)).card:ℤ)-2*((G.filter (fun X => C⊆X ∧ i∉X)).card:ℤ)
  let complementFamily (V : Finset α) (G : Finset (Finset α)) := G.image (fun A => V \ A)
  let trace (E : Finset (Finset α)) (C : Finset α) := E.filter (· ⊆ C)
  let score (E : Finset (Finset α)) (i : α) := (E.card:ℤ)-2*((E.filter (i∈·)).card:ℤ)
  classical
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨b,bS,great⟩ := S.exists_max_image x ne
  obtain ⟨a,aU,ab,link⟩ := links b bS
  have bU := sU bS
  let D := complementFamily U F
  have sing (j) (jS : j∈S) : {j}∈D := by
    refine mem_image.mpr ⟨U.erase j,coat j jS,?_⟩
    ext i
    by_cases ij : i=j
    · subst i;simp [sU jS]
    · simp [ij]
  have force (X) (hX : X∈D) (ha : a∈X) : b∈X := by
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    exact mem_sdiff.mpr ⟨bU,link _ hY (mem_sdiff.mp ha).2⟩
  have aS : a∉S := fun ha => ab (mem_singleton.mp (force {a} (sing a ha) (mem_singleton_self a))).symm
  let w (B : Finset α) := ∏ i∈B,x i
  let Q := (U.powersetCard m).filter (a∉·)
  have est (B) (hB : B∈Q) :
      (if b∈B then ((S\B).card:ℝ) else -((S∩B).card:ℝ)) ≤ (balance F B a : ℝ) := by
    obtain ⟨hB,aB⟩ := mem_filter.mp hB
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hB
    have z : (U\B).card=5 := by rw [card_sdiff_of_subset sub,size,sz];omega
    have h := local_bound D (U\B) S a b z seven (mem_sdiff.mpr ⟨aU,aB⟩) aS bS
      (complement_empty top) sing force
    change _ ≤ score (trace (complementFamily U F) (U\B)) a at h
    have cs : score (trace (complementFamily U F) (U\B)) a=balance F B a :=
      complement_score hsub sub aU
    rw [cs] at h
    have l : S\(U\B)=S∩B := by
      ext i
      simp only [mem_sdiff,mem_inter]
      constructor
      · rintro ⟨is,hn⟩
        exact ⟨is,by by_contra n;exact hn ⟨sU is,n⟩⟩
      · rintro ⟨is,ib⟩
        exact ⟨is,fun h => h.2 ib⟩
    have r : S∩(U\B)=S\B := by
      ext i
      simp only [mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sU h.1,h.2⟩⟩
    rw [l,r] at h
    by_cases bb : b∈B <;> simp [bU,bb] at h ⊢ <;> exact_mod_cast h
  refine ⟨a,aU,sub_nonneg.mp ?_⟩
  rw [point_excess F hsub m w a]
  have ft : ∑ B∈U.powersetCard m, w B*(if a∈B then 0 else (balance F B a:ℝ)) =
      ∑ B∈Q, w B*(balance F B a:ℝ) := by
    dsimp only [Q]
    rw [sum_filter]
    apply sum_congr rfl
    intro B _
    by_cases ha : a∈B <;> simp [ha]
  rw [ft]
  exact (flow U S m a b ab bU x hx great).trans
    (sum_le_sum (fun B hB => mul_le_mul_of_nonneg_left (est B hB) (prod_nonneg (fun i _ => hx i))))


lemma present_score (D : Finset (Finset α)) (W P : Finset α) (a b : α) (ab : a≠b)
    (aP : a∉P) (sing : ∀i∈P,{i}∈D) (size : W.card=5) (aW : a∈W) (bot : ∅∈D) (force : ∀X∈D,a∈X→b∈X) :
    (if b∈W then ((P∩W).card:ℤ)-7 else ((P∩W).card:ℤ)+1) ≤ (((D.filter (·⊆W)).card:ℤ)-2*(((D.filter (·⊆W)).filter (a∈·)).card:ℤ)) := by
  let trace (E : Finset (Finset α)) (C : Finset α) := E.filter (· ⊆ C)
  let score (E : Finset (Finset α)) (i : α) := (E.card:ℤ)-2*((E.filter (i∈·)).card:ℤ)
  change _ ≤ score (trace D W) a
  classical
  let L := trace D W
  let hi := L.filter (a∈·)
  let lo := L.filter (a∉·)
  have ct : hi.card+lo.card=L.card := card_filter_add_card_filter_not _
  have sc : score L a=(lo.card:ℤ)-(hi.card:ℤ) := by change (L.card:ℤ)-2*(hi.card:ℤ)=_;omega
  have ca : 1+(P∩W).card≤lo.card := by
    let N := (P∩W).image (fun j => ({j}:Finset α))
    have zero : (∅:Finset α)∉N := by simp [N]
    have inj : Function.Injective (fun j:α => ({j}:Finset α)) := by intro j k h;simpa using h
    have c : (insert ∅ N).card=1+(P∩W).card := by
      rw [card_insert_of_notMem zero,show N.card=(P∩W).card from card_image_of_injective _ inj,Nat.add_comm]
    rw [←c]
    apply card_le_card
    intro A h
    rcases mem_insert.mp h with rfl|h
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨bot,empty_subset _⟩,notMem_empty _⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨jP,jW⟩ := mem_inter.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨sing j jP,singleton_subset_iff.mpr jW⟩,
        fun eq => aP (mem_singleton.mp eq ▸ jP)⟩
  change _ ≤ score L a
  rw [sc]
  by_cases bw : b∈W
  · rw [if_pos bw]
    let K : Finset α := {a,b}
    have kw : K⊆W := insert_subset_iff.mpr ⟨aW,singleton_subset_iff.mpr bw⟩
    have kd : K.card=2 := by simp [K,ab]
    have contains (X) (hx : X∈hi) : K⊆X := by
      obtain ⟨hL,ax⟩ := mem_filter.mp hx
      exact insert_subset_iff.mpr ⟨ax,singleton_subset_iff.mpr (force _ (mem_filter.mp hL).1 ax)⟩
    have cnt : hi.card≤(W\K).powerset.card := by
      apply card_le_card_of_injOn (fun X => X\K)
      · intro X hx
        exact mem_powerset.mpr (sdiff_subset_sdiff_left K (mem_filter.mp (mem_filter.mp hx).1).2)
      · intro X hx Y hy eq
        change X\K=Y\K at eq
        rw [←union_sdiff_of_subset (contains _ hx),←union_sdiff_of_subset (contains _ hy),eq]
    rw [card_powerset,card_sdiff_of_subset kw,size,kd] at cnt
    omega
  · rw [if_neg bw]
    have e : hi=∅ := eq_empty_iff_forall_notMem.mpr (fun X hx =>
      bw ((mem_filter.mp (mem_filter.mp hx).1).2 (force X (mem_filter.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2)))
    rw [e,card_empty,Nat.cast_zero,sub_zero];omega

/-- All coordinates are eligible exchange partners, independently of their coatoms. -/
theorem combined_rank (U : Finset α) (F : Finset (Finset α)) (top : U∈F)
    (sub : ∀A∈F,A⊆U) (m : ℕ) (size : U.card=m+5) (a b : α) (aU : a∈U) (bU : b∈U)
    (ab : a≠b) (link : ∀A∈F,a∉A→b∉A) (x : α→ℝ) (hx : ∀i,0≤x i)
    (rank : 32≤((U.erase a).filter (fun i => x i≤x b)).card+
      4*((U.erase a).filter (fun i => x i≤x b ∧ U.erase i∈F)).card) :
    (∑A∈F.filter (a∉·),∑B∈A.powersetCard m,∏i∈B,x i) ≤
      ∑A∈F.filter (a∈·),∑B∈(A.erase a).powersetCard m,∏i∈B,x i := by
  let balance (G : Finset (Finset α)) (C : Finset α) (i : α) :=
    ((G.filter (C⊆·)).card:ℤ)-2*((G.filter (fun X => C⊆X ∧ i∉X)).card:ℤ)
  let complementFamily (V : Finset α) (G : Finset (Finset α)) := G.image (fun A => V \ A)
  let trace (E : Finset (Finset α)) (C : Finset α) := E.filter (· ⊆ C)
  let score (E : Finset (Finset α)) (i : α) := (E.card:ℤ)-2*((E.filter (i∈·)).card:ℤ)
  classical
  let S := (U.erase a).filter (fun i => x i≤x b)
  let P := (U.erase a).filter (fun i => x i≤x b ∧ U.erase i∈F)
  let w (B : Finset α) := ∏i∈B,x i
  let Q := (U.powersetCard m).filter (a∉·)
  let D := complementFamily U F
  have force (X) (hX:X∈D) (ax:a∈X) : b∈X := by
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    exact mem_sdiff.mpr ⟨bU,link _ hY (mem_sdiff.mp ax).2⟩
  have pU : P⊆U := (filter_subset _ _).trans (erase_subset _ _)
  have aP : a∉P := fun h => notMem_erase a U (mem_filter.mp h).1
  have sg (j) (h:j∈P) : {j}∈D := by
    refine mem_image.mpr ⟨_,(mem_filter.mp h).2.2,?_⟩
    ext i
    by_cases eq:i=j <;> simp [eq,pU h]
  let term (G B : Finset α) := if b∈B then ((G\B).card:ℤ) else -((G∩B).card:ℤ)
  have split (B) (hB:B∈Q) : term S B+4*term P B≤4*balance F B a := by
    obtain ⟨hB,aB⟩:=mem_filter.mp hB
    obtain ⟨bs,bc⟩:=mem_powersetCard.mp hB
    have nw : (U\B).card=5 := by rw [card_sdiff_of_subset bs,size,bc];omega
    have aw : a∈U\B := mem_sdiff.mpr ⟨aU,aB⟩
    have s4 : (S\B).card≤4 := by
      have h : S\B ⊆ (U\B).erase a := by
        intro j hj
        obtain ⟨jS,jB⟩:=mem_sdiff.mp hj
        obtain ⟨ja,jU⟩:=mem_erase.mp (mem_filter.mp jS).1
        exact mem_erase.mpr ⟨ja,mem_sdiff.mpr ⟨jU,jB⟩⟩
      have bound:=card_le_card h
      rwa [card_erase_of_mem aw,nw] at bound
    have eq : P∩(U\B)=P\B := by
      ext i
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,pU h.1,h.2⟩⟩
    have hr : 32≤S.card+4*P.card := rank
    have part := card_sdiff_add_card_inter S B
    have part' := card_sdiff_add_card_inter P B
    have est := present_score D (U\B) P a b ab aP sg nw aw (complement_empty top) force
    change _ ≤ score (trace D (U\B)) a at est
    rw [show score (trace D (U\B)) a=balance F B a from complement_score sub bs aU,eq] at est
    by_cases hit : b∈B <;> simp only [term,mem_sdiff,bU,true_and,hit,not_true_eq_false,not_false_eq_true,if_true,if_false] at est ⊢ <;> omega
  have flowG (G : Finset α) (less : ∀i∈G,x i≤x b) : 0≤∑B∈Q,w B*(term G B:ℝ) := by
    simpa only [term,apply_ite,Int.cast_natCast,Int.cast_neg] using OMA.SevenSinks.flow U G m a b ab bU x hx less
  have hs := flowG S (fun _ h => (mem_filter.mp h).2)
  have hp := flowG P (fun _ h => (mem_filter.mp h).2.1)
  have tot : 0≤∑B∈Q,w B*(4*(balance F B a:ℝ)) := calc
    0 ≤ (∑B∈Q,w B*(term S B:ℝ))+4*(∑B∈Q,w B*(term P B:ℝ)) := by linarith
    _ = ∑B∈Q,w B*((term S B:ℝ)+4*(term P B:ℝ)) := by
      rw [mul_sum,←sum_add_distrib];apply sum_congr rfl;intro B _;ring
    _ ≤ _ := sum_le_sum (fun B hB => mul_le_mul_of_nonneg_left (by exact_mod_cast split B hB)
      (show 0≤w B from prod_nonneg (fun i _ => hx i)))
  change 0≤∑B∈Q,w B*(4*(balance F B a:ℝ)) at tot
  simp_rw [show ∀B, w B*(4*(balance F B a:ℝ))=4*(w B*(balance F B a:ℝ)) from fun B => by ring] at tot
  rw [←mul_sum] at tot
  apply sub_nonneg.mp
  rw [point_excess F sub m w a]
  have cut : (∑B∈U.powersetCard m,w B*(if a∈B then 0 else (balance F B a:ℝ))) =
      ∑B∈Q,w B*(balance F B a:ℝ) := by
    dsimp only [Q];rw [sum_filter];apply sum_congr rfl;intro B _
    by_cases h:a∈B <;> simp [h]
  rw [cut];linarith

end OMA.SevenSinks

-- Reduction mo-514705.R1.H2.R1.H2.R1.H2.R2 of step mo-514705.R1.H2.R1.H2.R1.H2
-- Credit: @JJYYY-JJY

/-! The codimension-five case of the weighted union-closed inequality when all coatoms occur. -/

namespace OMA.ZeroSinks.Previous

open Finset

private theorem rank_subset {α : Type*} [DecidableEq α] {T : Finset α}
    {G : Finset (Finset α)} (hG : ∀ D ∈ G, D ⊆ T) (r : ℕ) :
    G.filter (fun D => D.card = r) ⊆ T.powersetCard r := by
  intro D hD
  obtain ⟨hD, hr⟩ := Finset.mem_filter.mp hD
  exact Finset.mem_powersetCard.mpr ⟨hG D hD, hr⟩

private theorem triple_extensions {α : Type*} [DecidableEq α] {T : Finset α}
    {G : Finset (Finset α)} (hT : T.card = 5) (hG : ∀ D ∈ G, D ⊆ T)
    (hclosed : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G) {P : Finset α} (hP : P ∈ T.powersetCard 2) :
    ((G.filter fun D => D.card = 3).filter (fun D => P ⊆ D)).card ≤
      if P ∈ G then 3 else 1 := by
  obtain ⟨hPT, hp⟩ := Finset.mem_powersetCard.mp hP
  let E := (G.filter fun D => D.card = 3).filter (fun D => P ⊆ D)
  have hD (D : Finset α) (h : D ∈ E) : D ∈ G ∧ D.card = 3 ∧ P ⊆ D := by
    simpa [E, Finset.mem_filter, and_assoc] using h
  by_cases hg : P ∈ G
  · rw [if_pos hg]
    calc E.card ≤ ((T \ P).powersetCard 1).card := by
          refine Finset.card_le_card_of_injOn (fun D => D \ P) ?_ ?_
          · intro D hd
            obtain ⟨hdG, hdc, hpd⟩ := hD D hd
            exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff_left P (hG D hdG), by
              rw [Finset.card_sdiff_of_subset hpd, hdc, hp]⟩
          · intro D hd D' hd' he
            change D \ P = D' \ P at he
            rw [← Finset.union_sdiff_of_subset (hD D hd).2.2,
              ← Finset.union_sdiff_of_subset (hD D' hd').2.2, he]
      _ = 3 := by rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hPT, hT, hp]; decide
  · rw [if_neg hg]
    by_contra! hbig
    obtain ⟨D, hd, D', hd', hneq⟩ := Finset.one_lt_card.mp hbig
    obtain ⟨hdG, hdc, hpd⟩ := hD D hd
    obtain ⟨hdG', hdc', hpd'⟩ := hD D' hd'
    have hlt : (D ∩ D').card < 3 := by
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₂ := D') (s₁ := D))
      by_contra! hge
      have heq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₂ := D') (s₁ := D)) (by omega)
      have hsub : D ⊆ D' := heq ▸ Finset.inter_subset_right
      exact hneq (Finset.eq_of_subset_of_card_le hsub (by omega))
    have he := Finset.eq_of_subset_of_card_le (Finset.subset_inter hpd hpd') (by omega)
    exact hg (he ▸ hclosed D hdG D' hdG')

private theorem triple_pair_bound {α : Type*} [DecidableEq α] {T : Finset α}
    {G : Finset (Finset α)} (hT : T.card = 5) (hG : ∀ D ∈ G, D ⊆ T)
    (hclosed : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G) :
    3 * (G.filter (fun D => D.card = 3)).card ≤
      10 + 2 * (G.filter (fun D => D.card = 2)).card := by
  classical
  let Tr := G.filter (fun D => D.card = 3)
  let Pairs := T.powersetCard 2
  have hpairs : Pairs.card = 10 := by simp [Pairs, Finset.card_powersetCard, hT]; decide
  have hin (P : Finset α) :
      (P ∈ Pairs.filter (· ∈ G)) ↔ P ∈ G.filter (fun D => D.card = 2) := by
    simp only [Pairs, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hG P h.1, h.2⟩, h.1⟩⟩
  have hcount (D : Finset α) (hD : D ∈ Tr) :
      (Pairs.filter fun P => P ⊆ D).card = 3 := by
    obtain ⟨hdG, hdc⟩ := Finset.mem_filter.mp hD
    have he : (Pairs.filter fun P => P ⊆ D) = D.powersetCard 2 := by
      ext P
      simp only [Pairs, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hG D hdG), h.2⟩, h.1⟩⟩
    rw [he, Finset.card_powersetCard, hdc]
    decide
  calc
    3 * Tr.card = (∑ D ∈ Tr, ∑ P ∈ Pairs, (if P ⊆ D then 1 else 0)) := by
      simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      rw [Finset.sum_congr rfl hcount]
      simp [mul_comm]
    _ = (∑ P ∈ Pairs, (Tr.filter fun D => P ⊆ D).card) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    _ ≤ (∑ P ∈ Pairs, (if P ∈ G then 3 else 1)) :=
      Finset.sum_le_sum (fun P hP => triple_extensions hT hG hclosed hP)
    _ = 10 + 2 * (G.filter (fun D => D.card = 2)).card := by
      have hsum : (∑ P ∈ Pairs, if P ∈ G then 3 else 1) =
          ∑ P ∈ Pairs, (1 + (if P ∈ G then 2 else 0)) := by
        apply Finset.sum_congr rfl
        intro P _
        split <;> simp_all
      rw [hsum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, mul_one, hpairs, Finset.ext hin, mul_comm]
      simp

theorem five_point_complement_average {α : Type*} [DecidableEq α] {T : Finset α}
    (G : Finset (Finset α)) (hT : T.card = 5) (hG : ∀ D ∈ G, D ⊆ T)
    (hclosed : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G) (h0 : ∅ ∈ G)
    (h1 : ∀ i ∈ T, ({i} : Finset α) ∈ G) :
    0 ≤ ∑ D ∈ G, ((5 : ℤ) - 2 * (D.card : ℤ)) := by
  classical
  let L (r : ℕ) := G.filter (fun D => D.card = r)
  have hk (r : ℕ) : (L r).card ≤ (5 : ℕ).choose r := by
    simpa [Finset.card_powersetCard, hT] using Finset.card_le_card (rank_subset hG r)
  have hc0 : (L 0).card = 1 := by
    have hzero : L 0 = {∅} := by
      ext D
      rcases eq_or_ne D ∅ with rfl | hn
      · simp [L, h0]
      · simp [L, hn, Finset.card_eq_zero]
    simp [hzero]
  have hc1 : (L 1).card = 5 := by
    have hL1 : L 1 = T.powersetCard 1 := by
      refine le_antisymm (rank_subset hG 1) ?_
      intro D hD
      obtain ⟨hDT, hd⟩ := Finset.mem_powersetCard.mp hD
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hd
      exact Finset.mem_filter.mpr ⟨h1 i (hDT (Finset.mem_singleton_self i)), by simp⟩
    simp [hL1, Finset.card_powersetCard, hT]
  have hc5 : (L 5).card ≤ 1 := by simpa using hk 5
  have hc4 : (L 4).card ≤ 5 := by simpa using hk 4
  have hc3 : (L 3).card ≤ 10 := (hk 3).trans (by decide)
  have h23 : 3 * (L 3).card ≤ 10 + 2 * (L 2).card := triple_pair_bound hT hG hclosed
  have h6 : ∀ D ∈ G, D.card ∈ Finset.range 6 := by
    intro D hD
    have := Finset.card_le_card (hG D hD)
    rw [hT] at this
    exact Finset.mem_range.mpr (by omega)
  have hexpand : (∑ D ∈ G, ((5 : ℤ) - 2 * (D.card : ℤ))) =
      ∑ r ∈ Finset.range 6, ((L r).card : ℤ) * (5 - 2 * (r : ℤ)) := by
    symm
    calc _ = ∑ r ∈ Finset.range 6, ∑ D ∈ G with D.card = r, (5 - 2 * (r : ℤ)) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ r ∈ Finset.range 6, ∑ D ∈ G with D.card = r, (5 - 2 * (D.card : ℤ)) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun D hD => ?_
        rw [(Finset.mem_filter.mp hD).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to h6 _
  rw [hexpand]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc0, hc1]
  push_cast
  norm_num
  by_cases heq : (L 4).card = 5
  · have hfull : L 4 = T.powersetCard 4 :=
      Finset.eq_of_subset_of_card_le (rank_subset hG 4) (by simp [heq, Finset.card_powersetCard, hT])
    have hdel : ∀ i ∈ T, T.erase i ∈ G := by
      intro i hi
      have hm : T.erase i ∈ T.powersetCard 4 := by
        exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset i T, by rw [Finset.card_erase_of_mem hi, hT]⟩
      exact (Finset.mem_filter.mp (hfull ▸ hm)).1
    have hcomp : ∀ E ⊆ T, E.Nonempty → T \ E ∈ G := by
      intro E
      induction E using Finset.induction_on with
      | empty => simp
      | @insert i E hi ih =>
        intro hET _
        have hiT := hET (Finset.mem_insert_self i E)
        by_cases hn : E.Nonempty
        · have hE := ih ((Finset.subset_insert i E).trans hET) hn
          have he : T \ insert i E = T.erase i ∩ (T \ E) := by
            ext x
            simp [and_left_comm]
          rw [he]
          exact hclosed _ (hdel i hiT) _ hE
        · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
          simpa [Finset.sdiff_singleton_eq_erase] using hdel i hiT
    have hL2 : T.powersetCard 2 ⊆ L 2 := by
      intro D hD
      obtain ⟨hd, hdc⟩ := Finset.mem_powersetCard.mp hD
      have hDcomp : (T \ D).card = 3 := by rw [Finset.card_sdiff_of_subset hd, hT, hdc]
      have hg := hcomp (T \ D) Finset.sdiff_subset (Finset.card_pos.mp (by omega))
      rw [Finset.sdiff_sdiff_eq_self hd] at hg
      exact Finset.mem_filter.mpr ⟨hg, hdc⟩
    have hc2 : 10 ≤ (L 2).card := by
      have hle := Finset.card_le_card hL2
      rwa [Finset.card_powersetCard, hT, show (5 : ℕ).choose 2 = 10 by decide] at hle
    omega
  · omega

end OMA.ZeroSinks.Previous
namespace OMA.ZeroSinks
open Finset OMA.FiveTransport
variable {α : Type} [DecidableEq α]

theorem weighted_transfer_nonzero {U : Finset α}
    (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U) (m : ℕ)
    (w : α → ℕ) (hw : ∃ k∈U,0<w k)
    (hscore : ∀ B ∈ U.powersetCard m, 0 ≤ ∑ k ∈ U \ B, (w k : ℤ)*(fun (F : Finset (Finset α)) (B : Finset α) (k : α) => ((F.filter (B⊆·)).card:ℤ)-2*((F.filter (fun A => B⊆A ∧ k∉A)).card:ℤ)) F B k)
    (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B) :
    ∃ k ∈ U, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  let balance (F : Finset (Finset α)) (B : Finset α) (k : α) := ((F.filter (B⊆·)).card:ℤ)-2*((F.filter (fun A => B⊆A ∧ k∉A)).card:ℤ)
  by_contra! neg
  let f (k : α) := (∑ B ∈ U.powersetCard m, (w k : ℝ)*(c B*(if k ∈ B then 0 else (balance F B k:ℝ))))
  have bad (k) (hk : k∈U) : f k≤0 := by
    dsimp only [f];rw [←mul_sum,←point_excess F hsub];exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_neg.mpr (neg k hk)).le
  have serious : ∃ k ∈ U,
      (∑ B ∈ U.powersetCard m, (w k : ℝ)*(c B*(if k ∈ B then 0 else (balance F B k:ℝ)))) < 0 := by
    obtain ⟨k,hk,pos⟩ := hw
    refine ⟨k,hk,?_⟩
    rw [← mul_sum,← point_excess F hsub]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast pos) (sub_neg.mpr (neg k hk))
  have hneg := sum_neg' bad serious
  dsimp only [f] at hneg
  rw [sum_comm] at hneg
  refine (not_lt_of_ge (sum_nonneg fun B hB => ?_)) hneg
  have eq : (∑ k ∈ U, (w k : ℝ)*(c B*(if k ∈ B then 0 else (balance F B k:ℝ)))) =
       c B * (∑ k ∈ U \ B, (w k : ℝ)*(balance F B k:ℝ)) := by
    rw [mul_sum,sdiff_eq_filter, sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases h : k ∈ B
    · simp [h]
    · simp [h]; ring
  rw [eq]
  apply mul_nonneg (hc B)
  have h : 0≤∑k∈U \ B,(w k:ℤ)*balance F B k := hscore B hB
  exact_mod_cast h

theorem core_count (D : Finset (Finset α)) (W : Finset α) (a : α) (K : α→Finset α)
    (extensive : ∀z,z∈K z) (least : ∀X∈D,∀z∈X,K z⊆X)
    (realized : ∀X∈D,∀z∈X,K z∈D) (maximal : ∀X∈D,∀z∈X,K a⊆K z → K z=K a)
    (base : Finset (Finset α)) (hb : ∀Y∈base,Y∈D ∧ Y⊆K a ∧ a∉Y)
    (active : ((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) ((fun (E : Finset (Finset α)) (C : Finset α) => E.filter (·⊆C)) D W) a).Nonempty) :
    ∃t≤(W\K a).card, ((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) ((fun (E : Finset (Finset α)) (C : Finset α) => E.filter (·⊆C)) D W) a).card≤2^t ∧
      base.card+t≤(((fun (E : Finset (Finset α)) (C : Finset α) => E.filter (·⊆C)) D W).filter (a∉·)).card := by
  classical
  let column (E : Finset (Finset α)) (i : α) := E.filter (i∈·)
  let trace (E : Finset (Finset α)) (C : Finset α) := E.filter (·⊆C)
  change ∃t≤(W\K a).card, (column (trace D W) a).card≤2^t ∧
        base.card+t≤((trace D W).filter (a∉·)).card
  let H := column (trace D W) a
  let L := (trace D W).filter (a∉·)
  let V := (W\K a).filter (fun i => ∃X∈H,i∈X)
  let T := V.image K
  have hsub (X) (hX:X∈H) : X⊆W := (mem_filter.mp (mem_filter.mp hX).1).2
  have hD (X) (hX:X∈H) : X∈D := (mem_filter.mp (mem_filter.mp hX).1).1
  have contains (X) (hX:X∈H) : K a⊆X := least X (hD _ hX) a (mem_filter.mp hX).2
  obtain ⟨X₀,h₀⟩ := active
  have kw : K a⊆W := (contains X₀ h₀).trans (hsub X₀ h₀)
  have tv : T.card≤(W\K a).card := card_image_le.trans (card_le_card (filter_subset _ _))
  have inT (X) (hx:X∈H) : (X\K a).image K⊆T := by
    apply image_subset_image
    intro i hi
    obtain ⟨ix,nk⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hsub _ hx ix,nk⟩,X,hx,ix⟩
  have incl (X) (hx:X∈H) (Y) (hy:Y∈H) (eq : (X\K a).image K=(Y\K a).image K) : X⊆Y := by
    intro i ix
    by_cases ik : i∈K a
    · exact contains _ hy ik
    · have hit : K i∈(Y\K a).image K := eq ▸ mem_image_of_mem _ (mem_sdiff.mpr ⟨ix,ik⟩)
      obtain ⟨j,jy,e⟩ := mem_image.mp hit
      exact (least Y (hD _ hy) j (mem_sdiff.mp jy).1) (e ▸ extensive i)
  have hc : H.card≤T.powerset.card := by
    apply card_le_card_of_injOn (fun X => (X\K a).image K)
    · exact fun X hx => mem_powerset.mpr (inT _ hx)
    · intro X hx Y hy h
      exact Subset.antisymm (incl _ hx _ hy h) (incl _ hy _ hx h.symm)
  rw [card_powerset] at hc
  have outside (Y) (hy:Y∈T) : ∃i∈Y,i∉K a := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
    exact ⟨i,extensive i,(mem_sdiff.mp (mem_filter.mp hi).1).2⟩
  have lowT : T⊆L := by
    intro Y hy
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
    obtain ⟨outside,⟨X,hX,ix⟩⟩:=mem_filter.mp hi
    have d := realized X (hD _ hX) i ix
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨d,(least X (hD _ hX) i ix).trans (hsub _ hX)⟩,?_⟩
    intro ak
    have same := maximal X (hD _ hX) i ix (least _ d a ak)
    exact (mem_sdiff.mp outside).2 (same ▸ extensive i)
  have lowB : base⊆L := fun Y hy => mem_filter.mpr ⟨mem_filter.mpr ⟨(hb Y hy).1,(hb Y hy).2.1.trans kw⟩,(hb Y hy).2.2⟩
  have dis : Disjoint base T := disjoint_left.mpr (by
    intro Y hY yT
    obtain ⟨i,iy,no⟩:=outside Y yT
    exact no ((hb _ hY).2.1 iy))
  have lo := card_le_card (union_subset lowB lowT)
  rw [card_union_of_disjoint dis] at lo
  exact ⟨T.card,tv,hc,lo⟩

lemma properties (D : Finset (Finset α)) (meet : ∀X∈D,∀Y∈D,X∩Y∈D) (a : α) :
    a∈(fun (D : Finset (Finset α)) (a : α) => (if h : ((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).Nonempty then Classical.choose (((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).exists_min_image Finset.card h) else {a})) D a ∧ ∀X∈D,a∈X → (fun (D : Finset (Finset α)) (a : α) => (if h : ((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).Nonempty then Classical.choose (((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).exists_min_image Finset.card h) else {a})) D a∈D ∧ (fun (D : Finset (Finset α)) (a : α) => (if h : ((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).Nonempty then Classical.choose (((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).exists_min_image Finset.card h) else {a})) D a⊆X := by
  classical
  let column (E : Finset (Finset α)) (i : α) := E.filter (i∈·)
  let principal (D : Finset (Finset α)) (a : α) := (if h : (column D a).Nonempty then Classical.choose ((column D a).exists_min_image Finset.card h) else {a})
  change a∈principal D a ∧ ∀X∈D,a∈X → principal D a∈D ∧ principal D a⊆X
  by_cases hit : (column D a).Nonempty
  · let E := (column D a).exists_min_image Finset.card hit
    have min := Classical.choose_spec E
    have p : principal D a=Classical.choose E := dif_pos hit
    rw [p]
    obtain ⟨eD,ae⟩ := mem_filter.mp min.1
    refine ⟨ae,?_⟩
    intro X hX ax
    have h : Classical.choose E ∩ X∈column D a := mem_filter.mpr ⟨meet _ eD _ hX,mem_inter.mpr ⟨ae,ax⟩⟩
    have eq := eq_of_subset_of_card_le inter_subset_left (min.2 _ h)
    exact ⟨eD,eq ▸ inter_subset_right⟩
  · rw [show principal D a={a} from dif_neg hit]
    exact ⟨mem_singleton_self _,fun X hX ax => (hit ⟨X,mem_filter.mpr ⟨hX,ax⟩⟩).elim⟩

theorem maximal_core_score (D : Finset (Finset α)) (meet : ∀X∈D,∀Y∈D,X∩Y∈D) (bot : ∅∈D)
    (a : α) (maximal : ∀X∈D,∀z∈X,(fun (D : Finset (Finset α)) (a : α) => (if h : ((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).Nonempty then Classical.choose (((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).exists_min_image Finset.card h) else {a})) D a⊆(fun (D : Finset (Finset α)) (a : α) => (if h : ((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).Nonempty then Classical.choose (((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).exists_min_image Finset.card h) else {a})) D z → (fun (D : Finset (Finset α)) (a : α) => (if h : ((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).Nonempty then Classical.choose (((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).exists_min_image Finset.card h) else {a})) D z=(fun (D : Finset (Finset α)) (a : α) => (if h : ((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).Nonempty then Classical.choose (((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).exists_min_image Finset.card h) else {a})) D a)
    (shape : 4≤((fun (D : Finset (Finset α)) (a : α) => (if h : ((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).Nonempty then Classical.choose (((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).exists_min_image Finset.card h) else {a})) D a).card ∨ 3≤((fun (D : Finset (Finset α)) (a : α) => (if h : ((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).Nonempty then Classical.choose (((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).exists_min_image Finset.card h) else {a})) D a).card ∧ ∃Y∈D,Y.Nonempty ∧ Y⊂(fun (D : Finset (Finset α)) (a : α) => (if h : ((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).Nonempty then Classical.choose (((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) D a).exists_min_image Finset.card h) else {a})) D a)
    (W : Finset α) (size : W.card=5) : 0≤(fun (E : Finset (Finset α)) (i : α) => (E.card:ℤ)-2*(((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) E i).card:ℤ)) ((fun (E : Finset (Finset α)) (C : Finset α) => E.filter (·⊆C)) D W) a := by
  classical
  let column (E : Finset (Finset α)) (i : α) := E.filter (i∈·)
  let trace (E : Finset (Finset α)) (C : Finset α) := E.filter (·⊆C)
  let score (E : Finset (Finset α)) (i : α) := (E.card:ℤ)-2*((column E i).card:ℤ)
  let principal (D : Finset (Finset α)) (a : α) := (if h : (column D a).Nonempty then Classical.choose ((column D a).exists_min_image Finset.card h) else {a})
  change 0 ≤ score (trace D W) a
  let K := principal D
  let H := column (trace D W) a
  let L := (trace D W).filter (a∉·)
  have tot : H.card+L.card=(trace D W).card := card_filter_add_card_filter_not _
  change 0≤((trace D W).card:ℤ)-2*(H.card:ℤ)
  by_cases nh : H.Nonempty
  · obtain ⟨X,hX⟩:=nh
    have nh : H.Nonempty := ⟨X,hX⟩
    obtain ⟨xl,xin⟩ := mem_filter.mp hX
    obtain ⟨xd,xw⟩ := mem_filter.mp xl
    have least (Y) (hy:Y∈D) (i) (iy:i∈Y) : K i⊆Y := ((properties D meet i).2 Y hy iy).2
    have real (Y) (hy:Y∈D) (i) (iy:i∈Y) : K i∈D := ((properties D meet i).2 Y hy iy).1
    have eng := core_count D W a K (fun z => (properties D meet z).1) least real maximal
    have c : (W\K a).card=5-(K a).card := by rw [card_sdiff_of_subset ((least _ xd _ xin).trans xw),size]
    rcases shape with large|⟨medium,Y,yD,yne,ss⟩
    · obtain ⟨t,ht,hp,hl⟩ := eng {∅} (fun T h => by
        obtain rfl:=mem_singleton.mp h;exact ⟨bot,empty_subset _,notMem_empty _⟩) nh
      change 4≤(K a).card at large
      rw [c] at ht; simp only [card_singleton] at hl
      change H.card≤2^t at hp;change 1+t≤L.card at hl
      have small : t≤1 := by omega
      interval_cases t <;> omega
    · have away : a∉Y := fun ay => (ss.not_ge (least Y yD a ay))
      obtain ⟨t,ht,hp,hl⟩ := eng {∅,Y} (fun T h => by
        rcases mem_insert.mp h with e|e
        · subst T;exact ⟨bot,empty_subset _,notMem_empty _⟩
        · obtain rfl := mem_singleton.mp e;exact ⟨yD,ss.le,away⟩) nh
      change 3≤(K a).card at medium
      have two : ({∅,Y}:Finset (Finset α)).card=2 := by simp [yne.ne_empty.symm]
      rw [c] at ht;rw [two] at hl
      change H.card≤2^t at hp;change 2+t≤L.card at hl
      have small : t≤2 := by omega
      interval_cases t <;> omega
  · have cz : H.card=0 := by simp [Finset.not_nonempty_iff_eq_empty.mp nh]
    omega

private theorem mass_by_level (W : Finset α) (G : Finset (Finset α)) (wu : W.card ≤4)
    (sub : ∀X∈G,X⊆W) (bot : ∅∈G) (sing : ∀i∈W,{i}∈G) :
    0 ≤ ∑X∈G,((W.card:ℤ)-2*(X.card:ℤ)) := by
  classical
  let lvl (k:ℕ) := G.filter (fun X => X.card=k)
  have hk (k) : (lvl k).card≤W.card.choose k := by
    rw [←card_powersetCard]
    refine card_le_card (fun X hx => mem_powersetCard.mpr ⟨sub X (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  have z : lvl 0={∅} := by ext X;by_cases e:X=∅ <;> simp [lvl,e,bot]
  have o : lvl 1=W.powersetCard 1 := by
    ext X;constructor
    · intro h;exact mem_powersetCard.mpr ⟨sub X (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    · intro h
      obtain ⟨xw,xd⟩:=mem_powersetCard.mp h
      obtain ⟨i,rfl⟩:=card_eq_one.mp xd
      exact mem_filter.mpr ⟨sing _ (xw (mem_singleton_self _)),card_singleton _⟩
  have sum := sum_fiberwise_of_maps_to (s:=G) (g:=fun X:Finset α => X.card)
    (f:=fun X:Finset α => (W.card:ℤ)-2*(X.card:ℤ)) (t:=range 5)
    (fun X hX => mem_range.mpr (by have := card_le_card (sub _ hX);omega))
  have eq : ∑ X∈G,((W.card:ℤ)-2*(X.card:ℤ)) =
      ∑k∈range 5,((lvl k).card:ℤ)*((W.card:ℤ)-2*(k:ℤ)) := by
    rw [←sum]
    apply sum_congr rfl;intro k _
    trans ∑ _X∈lvl k, ((W.card:ℤ)-2*(k:ℤ))
    · apply sum_congr rfl;intro X hx;rw [(mem_filter.mp hx).2]
    · simp [mul_sub]
  rw [eq]
  have zero : (lvl 0).card=1 := by rw [z,card_singleton]
  have one : (lvl 1).card=W.card := by rw [o,card_powersetCard,Nat.choose_one_right]
  have two:=hk 2;have three:=hk 3;have four:=hk 4
  simp only [sum_range_succ,sum_range_zero,zero_add,zero,one]
  generalize hw : W.card=t at wu two three four ⊢
  interval_cases t
  · change (lvl 2).card≤0 at two
    change (lvl 3).card≤0 at three
    change (lvl 4).card≤0 at four
    norm_num;omega
  · change (lvl 2).card≤0 at two
    change (lvl 3).card≤0 at three
    change (lvl 4).card≤0 at four
    norm_num;omega
  · change (lvl 2).card≤1 at two
    change (lvl 3).card≤0 at three
    change (lvl 4).card≤0 at four
    norm_num;omega
  · change (lvl 2).card≤3 at two
    change (lvl 3).card≤1 at three
    change (lvl 4).card≤0 at four
    norm_num;omega
  · change (lvl 2).card≤6 at two
    change (lvl 3).card≤4 at three
    change (lvl 4).card≤1 at four
    norm_num;omega

theorem small_scores (W : Finset α) (G : Finset (Finset α)) (wc : W.card≤5)
    (sub : ∀X∈G,X⊆W) (bot : ∅∈G) (sing : ∀i∈W,{i}∈G)
    (meet : ∀X∈G,∀Y∈G,X∩Y∈G) :
    0≤∑i∈W, (fun (E : Finset (Finset α)) (i : α) => (E.card:ℤ)-2*(((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) E i).card:ℤ)) G i := by
  classical
  let column (E : Finset (Finset α)) (i : α) := E.filter (i∈·)
  let score (E : Finset (Finset α)) (i : α) := (E.card:ℤ)-2*((column E i).card:ℤ)
  change 0≤∑i∈W, score G i
  have row (i) : ((column G i).card:ℤ) = ∑X∈G,(if i∈X then (1:ℤ) else 0) := by rw [←sum_filter];simp [column]
  have col (X) (hX:X∈G) : (∑i∈W,(if i∈X then (1:ℤ) else 0))=(X.card:ℤ) := by
    rw [←sum_filter]
    have eq : W.filter (·∈X)=X := by ext j;simp only [mem_filter];exact ⟨And.right,fun h=>⟨sub _ hX h,h⟩⟩
    simp [eq]
  simp_rw [score,row]
  rw [sum_sub_distrib,←mul_sum,sum_comm]
  simp only [sum_const,nsmul_eq_mul]
  have mass : 0≤∑X∈G,((W.card:ℤ)-2*(X.card:ℤ)) := by
    by_cases five : W.card=5
    · simpa [five] using Previous.five_point_complement_average G five sub meet bot sing
    · exact mass_by_level W G (by omega) sub bot sing
  rw [sum_sub_distrib,←mul_sum] at mass
  simp only [sum_const,nsmul_eq_mul] at mass
  rwa [sum_congr rfl col,mul_comm (W.card:ℤ)]

theorem atom_window (U : Finset α) (D : Finset (Finset α)) (r : α→α)
    (rep : ∀i∈U,r i∈U ∧ r (r i)=r i)
    (saturated : ∀X∈D,∀i∈U,i∈X ↔ r i∈X)
    (atoms : ∀i∈U,U.filter (fun j => r j=r i)∈D)
    (bot : ∅∈D) (meet : ∀X∈D,∀Y∈D,X∩Y∈D)
    (W : Finset α) (wu : W⊆U) (wc : W.card≤5) :
    0≤∑i∈W, (if r i=i then (1:ℤ) else 0)*(fun (E : Finset (Finset α)) (i : α) => (E.card:ℤ)-2*(((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) E i).card:ℤ)) ((fun (E : Finset (Finset α)) (C : Finset α) => E.filter (·⊆C)) D W) i := by
  classical
  let column (E : Finset (Finset α)) (i : α) := E.filter (i∈·)
  let trace (E : Finset (Finset α)) (C : Finset α) := E.filter (·⊆C)
  let score (E : Finset (Finset α)) (i : α) := (E.card:ℤ)-2*((column E i).card:ℤ)
  change 0≤∑i∈W, (if r i=i then (1:ℤ) else 0)*score (trace D W) i
  let G := trace D W
  let L := G.image (fun X => X.image r)
  let J := W.filter (fun i => r i=i)
  let T := J.filter (fun i => ∃X∈G,i∈X)
  have gu (X) (hx:X∈G) : X⊆U := (mem_filter.mp hx).2.trans wu
  have member (X) (hx:X∈G) (i) (iu:i∈U) : r i∈X.image r ↔ i∈X := by
    constructor
    · intro h;obtain ⟨j,jx,eq⟩:=mem_image.mp h
      exact (saturated _ (mem_filter.mp hx).1 _ iu).mpr (eq ▸ (saturated _ (mem_filter.mp hx).1 _ (gu X hx jx)).mp jx)
    · exact mem_image_of_mem _
  have inj : Set.InjOn (fun X : Finset α => X.image r) ↑G := by
    intro X hx Y hy eq
    change X.image r=Y.image r at eq
    ext i
    by_cases iu : i∈U
    · rw [←member X hx i iu,←member Y hy i iu,eq]
    · exact ⟨fun h => (iu (gu _ hx h)).elim,fun h => (iu (gu _ hy h)).elim⟩
  have su (A) (ha:A∈L) : A⊆T := by
    obtain ⟨X,hX,rfl⟩:=mem_image.mp ha
    intro i hi
    obtain ⟨j,jx,rfl⟩:=mem_image.mp hi
    have ju := gu X hX jx
    have x := (saturated _ (mem_filter.mp hX).1 _ ju).mp jx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hX).2 x,(rep _ ju).2⟩,X,hX,x⟩
  have tl : T.card≤5 := (card_le_card ((filter_subset _ _).trans (filter_subset _ _):T⊆W)).trans wc
  have zero : ∅∈G := mem_filter.mpr ⟨bot,empty_subset _⟩
  have zero' : ∅∈L := mem_image.mpr ⟨∅,zero,image_empty _⟩
  have sing (i) (it:i∈T) : {i}∈L := by
    obtain ⟨ij,⟨X,hX,ix⟩⟩:=mem_filter.mp it
    obtain ⟨iw,ri⟩:=mem_filter.mp ij
    let A := U.filter (fun j => r j=r i)
    have hit : A⊆X := by
      intro j hj
      obtain ⟨ju,e⟩:=mem_filter.mp hj
      exact (saturated _ (mem_filter.mp hX).1 _ ju).mpr (e ▸ ri.symm ▸ ix)
    refine mem_image.mpr ⟨A,mem_filter.mpr ⟨atoms i (wu iw),hit.trans (mem_filter.mp hX).2⟩,?_⟩
    ext j;constructor
    · intro h;obtain ⟨y,hy,rfl⟩:=mem_image.mp h
      exact mem_singleton.mpr ((mem_filter.mp hy).2.trans ri)
    · intro h
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨wu iw,rfl⟩,ri.trans (mem_singleton.mp h).symm⟩
  have closed (A) (ha:A∈L) (B) (hb:B∈L) : A∩B∈L := by
    obtain ⟨X,hX,rfl⟩:=mem_image.mp ha
    obtain ⟨Y,hY,rfl⟩:=mem_image.mp hb
    refine mem_image.mpr ⟨X∩Y,mem_filter.mpr ⟨meet _ (mem_filter.mp hX).1 _ (mem_filter.mp hY).1,
      inter_subset_left.trans (mem_filter.mp hX).2⟩,?_⟩
    ext j;constructor
    · intro h;obtain ⟨y,hy,rfl⟩:=mem_image.mp h
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hy).1,mem_image_of_mem _ (mem_inter.mp hy).2⟩
    · intro h;obtain ⟨y,yx,rfl⟩:=mem_image.mp (mem_inter.mp h).1
      exact mem_image_of_mem _ (mem_inter.mpr ⟨yx,(member Y hY y (gu X hX yx)).mp (mem_inter.mp h).2⟩)
  have sc (i) (it:i∈T) : score L i=score G i := by
    obtain ⟨iw,ri⟩:=mem_filter.mp (mem_filter.mp it).1
    have sl : score L i=∑ X∈L,if i∈X then (-1:ℤ) else 1 := score_as_sum L i
    have sg : score G i=∑ X∈G,if i∈X then (-1:ℤ) else 1 := score_as_sum G i
    rw [sl,sg]
    dsimp only [L]
    rw [sum_image inj]
    apply sum_congr rfl;intro X hX
    have e : i∈X.image r ↔ i∈X := by simpa only [ri] using member X hX i (wu iw)
    simp only [e]
  have good := small_scores T L tl su zero' sing closed
  have trg : ∑i∈W,(if r i=i then (1:ℤ) else 0)*score (trace D W) i=∑i∈J,score G i := by
    dsimp only [J];rw [sum_filter];apply sum_congr rfl;intro i _;by_cases e:r i=i <;> simp [e,G]
  rw [trg]
  apply good.trans
  rw [sum_congr rfl sc]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro i ij no
  have zeroCol : column G i=∅ := eq_empty_iff_forall_notMem.mpr
    (fun X h => no (mem_filter.mpr ⟨ij,X,(mem_filter.mp h).1,(mem_filter.mp h).2⟩))
  change 0 ≤ score G i
  simp [score,zeroCol]

end OMA.ZeroSinks
namespace OMA.ZeroSinks
open Finset OMA.FiveTransport
variable {α : Type} [LinearOrder α]

theorem no_sink_weights (U : Finset α) (D : Finset (Finset α)) (ne : U.Nonempty)
    (sub : ∀X∈D,X⊆U) (bot : ∅∈D) (meet : ∀X∈D,∀Y∈D,X∩Y∈D)
    (free : ∀i∈U,∀j∈U,i≠j → {j}∈D → ¬(∀X∈D,i∈X → j∈X)) :
    ∃w:α→ℕ,(∃i∈U,0<w i) ∧ ∀W⊆U,W.card=5 →
      0≤∑i∈W,(w i:ℤ)*(fun (E : Finset (Finset α)) (i : α) => (E.card:ℤ)-2*(((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) E i).card:ℤ)) ((fun (E : Finset (Finset α)) (C : Finset α) => E.filter (·⊆C)) D W) i := by
  classical
  let column (E : Finset (Finset α)) (i : α) := E.filter (i∈·)
  let trace (E : Finset (Finset α)) (C : Finset α) := E.filter (·⊆C)
  let score (E : Finset (Finset α)) (i : α) := (E.card:ℤ)-2*((column E i).card:ℤ)
  let principal (D : Finset (Finset α)) (a : α) := (if h : (column D a).Nonempty then Classical.choose ((column D a).exists_min_image Finset.card h) else {a})
  change ∃w:α→ℕ,(∃i∈U,0<w i) ∧ ∀W⊆U,W.card=5 →
        0≤∑i∈W,(w i:ℤ)*score (trace D W) i
  let K := principal D
  have ext' (i) : i∈K i := (properties D meet i).1
  have least (X) (hx:X∈D) (i) (ix:i∈X) : K i⊆X := ((properties D meet i).2 X hx ix).2
  have realized (X) (hx:X∈D) (i) (ix:i∈X) : K i∈D := ((properties D meet i).2 X hx ix).1
  have singleWeight (i) (iu:i∈U) (win : ∀W⊆U,W.card=5 → 0 ≤ score (trace D W) i) :
      ∃w:α→ℕ,(∃i∈U,0<w i) ∧ ∀W⊆U,W.card=5 → 0≤∑i∈W,(w i:ℤ)*score (trace D W) i := by
    refine ⟨fun j => if j=i then 1 else 0,⟨i,iu,by simp⟩,?_⟩
    intro W wu wc
    by_cases iw:i∈W <;> simp [Nat.cast_ite,ite_mul,iw,win W wu wc]
  by_cases full : ∀i∈U,∃X∈D,i∈X
  swap
  · push Not at full
    obtain ⟨i,iu,abs⟩:=full
    apply singleWeight i iu
    intro W _ _
    have col : column (trace D W) i=∅ := eq_empty_iff_forall_notMem.mpr
      (fun X h => abs X (mem_filter.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2)
    simp [score,col]
  have kd (i) (iu:i∈U) : K i∈D := by obtain ⟨X,xd,ix⟩:=full i iu;exact realized _ xd _ ix
  let Max (i:α) := ∀X∈D,∀z∈X,K i⊆K z → K z=K i
  let Shape (i:α) := 4≤(K i).card ∨ 3≤(K i).card ∧ ∃Y∈D,Y.Nonempty ∧ Y⊂K i
  by_cases ready : ∃i∈U,Max i ∧ Shape i
  · obtain ⟨i,iu,mx,sh⟩:=ready
    exact singleWeight i iu (fun W _ wc => maximal_core_score D meet bot i mx sh W wc)
  have atom (i) (iu:i∈U) (Y) (yD:Y∈D) (ypos:Y.Nonempty) (yk:Y⊆K i) : Y=K i := by
    let A := U.filter (fun j => K i⊆K j)
    have ai : i∈A := mem_filter.mpr ⟨iu,Subset.rfl⟩
    obtain ⟨z,za,big⟩ := A.exists_max_image (fun j => (K j).card) ⟨i,ai⟩
    obtain ⟨zu,iz⟩ := mem_filter.mp za
    have mz : Max z := by
      intro X xd j jx zj
      exact eq_of_subset_of_card_le zj (big j (mem_filter.mpr ⟨sub X xd jx,iz.trans zj⟩)) |>.symm
    have no : ¬Shape z := fun sh => ready ⟨z,zu,mz,sh⟩
    have yz := yk.trans iz
    by_contra neq
    have yz' : Y⊂K z := ssubset_of_subset_of_ne yz (fun eq => neq (Subset.antisymm yk (eq.symm ▸ iz)))
    have small : (K z).card≤2 := by
      by_contra! hi
      exact no (Or.inr ⟨hi,Y,yD,ypos,yz'⟩)
    have ones : Y.card=1 := by have := card_lt_card yz';have := card_pos.mpr ypos;omega
    obtain ⟨j,rfl⟩:=card_eq_one.mp ones
    have jz : j∈K z := yz (mem_singleton_self _)
    have zj : z≠j := by
      intro e;subst z
      exact yz'.not_ge (least _ yD _ (mem_singleton_self _))
    exact (free z zu j (sub _ (kd _ zu) jz) zj yD) (fun X xd zx => least _ xd _ zx jz)
  have same (i) (iu:i∈U) (j) (ji:j∈K i) : K j=K i :=
    atom i iu (K j) (kd _ (sub _ (kd i iu) ji)) ⟨j,ext' j⟩ (least _ (kd i iu) _ ji)
  let r (i:α) := (K i).min' ⟨i,ext' i⟩
  have inK (i) : r i∈K i := min'_mem _ _
  have congrK (i j) (h:K i=K j) : r i=r j := by dsimp [r];congr 1
  have repr (i) (iu:i∈U) : r i∈U ∧ r (r i)=r i :=
    ⟨sub _ (kd i iu) (inK i),congrK _ _ (same _ iu _ (inK i))⟩
  have eqcore (i j) (iu:i∈U) (ju:j∈U) : r i=r j ↔ K i=K j := by
    refine ⟨?_,congrK i j⟩
    intro e
    exact (same _ iu _ (inK i)).symm.trans ((congrArg K e).trans (same _ ju _ (inK j)))
  have sat (X) (xD:X∈D) (i) (iu:i∈U) : i∈X ↔ r i∈X := by
    refine ⟨fun h => least _ xD _ h (inK i),?_⟩
    intro h
    exact least _ xD _ h ((same i iu _ (inK i)).symm ▸ ext' i)
  have atomD (i) (iu:i∈U) : U.filter (fun j => r j=r i)∈D := by
    have eq : U.filter (fun j => r j=r i)=K i := by
      ext j;constructor
      · intro h;obtain ⟨ju,e⟩:=mem_filter.mp h;exact (eqcore j i ju iu).mp e ▸ ext' j
      · intro h;exact mem_filter.mpr ⟨sub _ (kd i iu) h,congrK _ _ (same _ iu _ h)⟩
    exact eq ▸ kd _ iu
  obtain ⟨i,iu⟩:=ne
  refine ⟨fun j => if r j=j then 1 else 0,⟨r i,(repr i iu).1,by simp [(repr i iu).2]⟩,?_⟩
  intro W wu wc
  simpa only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
    atom_window U D r repr sat atomD bot meet W wu wc.le

theorem no_forced_coatom (U : Finset α) (F : Finset (Finset α)) (m : ℕ)
    (size : U.card=m+5) (top : U∈F) (sub : ∀A∈F,A⊆U)
    (union : ∀A∈F,∀B∈F,A∪B∈F)
    (free : ∀i∈U,∀j∈U,i≠j → U.erase j∈F → ¬(∀A∈F,i∉A → j∉A))
    (c : Finset α→ℝ) (hc : ∀B,0≤c B) :
    ∃k∈U,(∑A∈F.filter (k∉·),∑B∈A.powersetCard m,c B) ≤
      ∑A∈F.filter (k∈·),∑B∈(A.erase k).powersetCard m,c B := by
  classical
  let column (E : Finset (Finset α)) (i : α) := E.filter (i∈·)
  let score (E : Finset (Finset α)) (i : α) := (E.card:ℤ)-2*((column E i).card:ℤ)
  let complementFamily (U : Finset α) (F : Finset (Finset α)) := F.image (fun A => U \ A)
  let D := complementFamily U F
  have dd (X) (hX:X∈D) : X⊆U := by obtain ⟨A,_,rfl⟩:=mem_image.mp hX;exact sdiff_subset
  have dn (i) (iu:i∈U) (j) (ju:j∈U) (ij:i≠j) (sg:{j}∈D) :
      ¬(∀X∈D,i∈X→j∈X) := by
    intro link
    obtain ⟨A,hA,eq⟩:=mem_image.mp sg
    have r := congrArg (fun T:Finset α => U\T) eq
    simp [sdiff_sdiff_eq_sdiff_union (sub A hA),sdiff_singleton_eq_erase] at r
    exact free i iu j ju ij (r ▸ hA) (fun A hA ai =>
      (mem_sdiff.mp (link (U\A) (mem_image.mpr ⟨_,hA,rfl⟩) (mem_sdiff.mpr ⟨iu,ai⟩))).2)
  obtain ⟨w,pos,score⟩ := no_sink_weights U D (card_pos.mp (by omega)) dd (complement_empty top) (complement_closed union) dn
  apply weighted_transfer_nonzero F sub m w pos _ c hc
  intro B hB
  obtain ⟨bu,bc⟩:=mem_powersetCard.mp hB
  apply (score (U\B) sdiff_subset (by rw [card_sdiff_of_subset bu,size,bc];omega)).trans_eq
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun z:ℤ => (w i:ℤ)*z) (complement_score sub bu (mem_sdiff.mp hi).1)

end OMA.ZeroSinks

namespace OMA.ZeroSinks
open Finset OMA.FiveTransport
variable {α : Type} [DecidableEq α]
theorem forced_support (U : Finset α) (D : Finset (Finset α)) (sub : ∀X∈D,X⊆U)
    (bot : ∅∈D) (meet : ∀X∈D,∀Y∈D,X∩Y∈D) :
    (∃i∈U,∀W:Finset α,W.card=5 → 0≤(fun (E : Finset (Finset α)) (i : α) => (E.card:ℤ)-2*(((fun (E : Finset (Finset α)) (i : α) => E.filter (i∈·)) E i).card:ℤ)) ((fun (E : Finset (Finset α)) (C : Finset α) => E.filter (·⊆C)) D W) i) ∨
      ∀i∈U, let A:=U.filter (fun j=>∀X∈D,i∈X→j∈X)
            A.card≤3 ∧ (3≤A.card → ∀j∈A,∀X∈D,j∈X→i∈X) := by
  classical
  let column (E : Finset (Finset α)) (i : α) := E.filter (i∈·)
  let trace (E : Finset (Finset α)) (C : Finset α) := E.filter (·⊆C)
  let score (E : Finset (Finset α)) (i : α) := (E.card:ℤ)-2*((column E i).card:ℤ)
  let principal (D : Finset (Finset α)) (a : α) := (if h : (column D a).Nonempty then Classical.choose ((column D a).exists_min_image Finset.card h) else {a})
  change (∃i∈U,∀W:Finset α,W.card=5 → 0 ≤ score (trace D W) i) ∨
        ∀i∈U, let A:=U.filter (fun j=>∀X∈D,i∈X→j∈X)
              A.card≤3 ∧ (3≤A.card → ∀j∈A,∀X∈D,j∈X→i∈X)
  by_cases ready:∃i∈U,∀W:Finset α,W.card=5 → 0 ≤ score (trace D W) i
  · exact Or.inl ready
  right
  have full (i) (iu:i∈U): ∃X∈D,i∈X := by
    by_contra! abs
    apply ready;refine ⟨i,iu,fun W _=>?_⟩
    have none: column (trace D W) i=∅ := eq_empty_iff_forall_notMem.mpr
      (fun X h=>abs X (mem_filter.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2)
    simp [score,none]
  let K:=principal D
  have self (i):i∈K i:=(properties D meet i).1
  have real (i) (iu:i∈U): K i∈D := by
    obtain ⟨X,hX,ix⟩:=full i iu;exact ((properties D meet i).2 X hX ix).1
  have least (X) (xd:X∈D) (i) (ix:i∈X) : K i⊆X := ((properties D meet i).2 _ xd ix).2
  intro i iu
  have eq : U.filter (fun j=>∀X∈D,i∈X→j∈X)=K i := by
    ext j;constructor
    · intro h;exact (mem_filter.mp h).2 _ (real _ iu) (self _)
    · intro h;exact mem_filter.mpr ⟨sub _ (real _ iu) h,fun X xd ix =>least _ xd _ ix h⟩
  dsimp only;rw [eq]
  let C:=U.filter (fun j=>K i⊆K j)
  obtain ⟨z,hz,mx⟩:=C.exists_max_image (fun a=>(K a).card) ⟨i,mem_filter.mpr ⟨iu,Subset.rfl⟩⟩
  obtain ⟨zu,iz⟩:=mem_filter.mp hz
  have bound (j) (ju:j∈U) (incl:K z⊆K j) : K j=K z :=
    (eq_of_subset_of_card_le incl (mx j (mem_filter.mpr ⟨ju,iz.trans incl⟩))).symm
  have no : ¬(4≤(K z).card ∨ 3≤(K z).card ∧ ∃Y∈D,Y.Nonempty ∧ Y⊂K z) :=
    fun h=>ready ⟨z,zu,maximal_core_score D meet bot z (fun X xd j jx=>bound j (sub _ xd jx)) h⟩
  have izc:=card_le_card iz
  constructor
  · by_contra! large;exact no (Or.inl (by omega))
  · intro three j jk X xd jx
    by_contra absent
    have jd:=real j (sub _ (real _ iu) jk)
    have jz:K j⊂K z:=ssubset_of_subset_of_ne ((least _ (real _ iu) _ jk).trans iz)
      (fun e=>absent (least _ xd _ jx (e ▸ iz (self i))))
    exact no (Or.inr ⟨by omega,K j,jd,⟨j,self j⟩,jz⟩)

theorem forcing_forest_alternative (U : Finset α) (F : Finset (Finset α)) (m:ℕ)
    (size:U.card=m+5) (top:U∈F) (sub:∀X∈F,X⊆U) (union:∀X∈F,∀Y∈F,X∪Y∈F) :
  (∃i∈U,∀ c:Finset α→ℝ,(∀B,0≤c B) →
    (∑X∈F.filter (i∉·),∑B∈X.powersetCard m,c B) ≤
    ∑X∈F.filter (i∈·),∑B∈(X.erase i).powersetCard m,c B) ∨
  (∀i∈U,let A:=U.filter (fun j=>∀X∈F,i∉X→j∉X)
        A.card≤3 ∧ (3≤A.card → ∀j∈A,∀X∈F,j∉X→i∉X)) := by
  classical
  let column (E : Finset (Finset α)) (i : α) := E.filter (i∈·)
  let trace (E : Finset (Finset α)) (C : Finset α) := E.filter (·⊆C)
  let score (E : Finset (Finset α)) (i : α) := (E.card:ℤ)-2*((column E i).card:ℤ)
  let balance (F : Finset (Finset α)) (B : Finset α) (k : α) := ((F.filter (B⊆·)).card:ℤ)-2*((F.filter (fun A => B⊆A ∧ k∉A)).card:ℤ)
  let complementFamily (U : Finset α) (F : Finset (Finset α)) := F.image (fun A => U \ A)
  let D:=complementFamily U F
  have du (X) (xd:X∈D): X⊆U:=by obtain ⟨A,_,rfl⟩:=mem_image.mp xd;exact sdiff_subset
  rcases forced_support U D du (complement_empty top) (complement_closed union) with ⟨i,iu,win⟩|shape
  · left;refine ⟨i,iu,?_⟩;intro c hc
    have nonneg (B) (hb:B∈U.powersetCard m) : 0≤((if i∈B then 0 else balance F B i):ℤ) := by
      split <;> rename_i ib
      · exact le_rfl
      · obtain ⟨bu,bc⟩:=mem_powersetCard.mp hb
        rw [←show score (trace (complementFamily U F) (U\B)) i=balance F B i from complement_score sub bu iu]
        exact win _ (by rw [card_sdiff_of_subset bu,size,bc];omega)
    apply sub_nonneg.mp
    rw [point_excess F sub m c i]
    apply sum_nonneg;intro B hb
    apply mul_nonneg (hc B)
    by_cases ib:i∈B
    · simp [ib]
    · have v:=nonneg B hb;rw [if_neg ib] at v ⊢
      change 0≤(balance F B i:ℝ)
      exact_mod_cast v
  · right
    have flip (i j) (iu:i∈U) (ju:j∈U) : (∀X∈D,i∈X→j∈X) ↔ (∀X∈F,i∉X→j∉X) := by
      constructor
      · intro h X xd ix
        exact (mem_sdiff.mp (h (U\X) (mem_image.mpr ⟨_,xd,rfl⟩) (mem_sdiff.mpr ⟨iu,ix⟩))).2
      · intro h X xd ix;obtain ⟨A,aF,rfl⟩:=mem_image.mp xd
        exact mem_sdiff.mpr ⟨ju,h _ aF (mem_sdiff.mp ix).2⟩
    intro i iu
    have eq : U.filter (fun j=>∀X∈D,i∈X→j∈X)=U.filter (fun j=>∀X∈F,i∉X→j∉X) :=
      filter_congr (fun j ju=>flip i j iu ju)
    have ht:=shape i iu
    dsimp only at ht ⊢
    rw [eq] at ht
    exact ⟨ht.1,fun n j hj=>(flip j i (mem_filter.mp hj).1 iu).mp (ht.2 n j hj)⟩

end OMA.ZeroSinks

namespace OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1
open Finset

def H1 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    0 < m →
    (∃ U ∈ F, U.card = m + 5 ∧ (∀ A ∈ F, A ⊆ U) ∧ (U.filter (fun i => U.erase i ∉ F)).card = 2) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ i, 0 ≤ x i) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

def H2 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    0 < m →
    (∃ U ∈ F, U.card = m + 5 ∧ (∀ A ∈ F, A ⊆ U) ∧ 4 ≤ (U.filter (fun i => U.erase i ∉ F)).card ∧
      2 ≤ (U.filter (fun b => U.erase b ∈ F ∧ ∃ a ∈ U, a ≠ b ∧ ∀ X ∈ F, a ∉ X → b ∉ X)).card ∧
      (U.filter (fun b => U.erase b ∈ F ∧ ∃ a ∈ U, a ≠ b ∧ ∀ X ∈ F, a ∉ X → b ∉ X)).card ≤ 6 ∧
      (∀ a ∈ U, let A := U.filter (fun j => ∀ X ∈ F, a ∉ X → j ∉ X)
                A.card ≤ 3 ∧ (3 ≤ A.card → ∀ j ∈ A, ∀ X ∈ F, j ∉ X → a ∉ X)) ∧
      ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (∀ X ∈ F, a ∉ X → b ∉ X) →
        ((U.erase a).filter (fun i => x i ≤ x b)).card +
        4 * ((U.erase a).filter (fun i => x i ≤ x b ∧ U.erase i ∈ F)).card ≤ 31) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ i, 0 ≤ x i) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

def H3 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    0 < m →
    (∃ U ∈ F, U.card = m + 5 ∧ (∀ A ∈ F, A ⊆ U) ∧ (U.filter (fun i => U.erase i ∉ F)).card = 3) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ i, 0 ≤ x i) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

def H4 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    0 < m →
    (∃ U ∈ F, U.card = m + 5 ∧ (∀ A ∈ F, A ⊆ U) ∧ 4 ≤ (U.filter (fun i => U.erase i ∉ F)).card ∧
      (U.filter (fun b => U.erase b ∈ F ∧ ∃ a ∈ U, a ≠ b ∧ ∀ X ∈ F, a ∉ X → b ∉ X)).card = 1) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ i, 0 ≤ x i) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro two four three one n m F x hm hU closed small hx
  obtain ⟨U,top,size,sub,a,aU,miss⟩ := hU
  let holes := U.filter (fun i => U.erase i ∉ F)
  have aH : a ∈ holes := mem_filter.mpr ⟨aU,miss⟩
  by_cases htwo : holes.card=2
  · exact two n m F x hm ⟨U,top,size,sub,htwo⟩ closed small hx
  by_cases hfour : 4≤holes.card
  · classical
    let sinks := U.filter (fun b => U.erase b ∈ F ∧ ∃ a ∈ U, a ≠ b ∧ ∀ X ∈ F, a ∉ X → b ∉ X)
    by_cases many : 7 ≤ sinks.card
    · obtain ⟨S,hS,sz⟩ := exists_subset_card_eq many
      obtain ⟨k,_,bound⟩ := OMA.SevenSinks.seven_coatoms U F sub top m size S
        (hS.trans (filter_subset _ _)) sz
        (fun b hb => (mem_filter.mp (hS hb)).2.1)
        (fun b hb => (mem_filter.mp (hS hb)).2.2) x hx
      exact ⟨k,bound⟩
    · by_contra! bad
      have ranks : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (∀ X ∈ F, a ∉ X → b ∉ X) →
        ((U.erase a).filter (fun i => x i ≤ x b)).card +
        4 * ((U.erase a).filter (fun i => x i ≤ x b ∧ U.erase i ∈ F)).card ≤ 31 := by
        intro i iu j ju ij force
        by_contra! high
        exact (bad i).not_ge (OMA.SevenSinks.combined_rank U F top sub m size i j iu ju ij
          force x hx high)
      have present : 1 ≤ sinks.card := by
        by_contra! zero
        have fr (i) (iu:i∈U) (j) (ju:j∈U) (ij:i≠j) (yj:U.erase j∈F) :
            ¬(∀A∈F,i∉A → j∉A) := by
          intro edge
          have high : 0 < sinks.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨ju,yj,i,iu,ij,edge⟩⟩
          omega
        obtain ⟨i,_,good⟩ := OMA.ZeroSinks.no_forced_coatom U F m size top sub closed fr
          (fun B => ∏j∈B,x j) (fun _ => prod_nonneg (fun i _ => hx i))
        exact (bad i).not_ge good
      have several : 2 ≤ sinks.card := by
        by_contra! few
        obtain ⟨i,good⟩ := one n m F x hm
          ⟨U,top,size,sub,hfour,show sinks.card=1 by omega⟩ closed small hx
        exact (bad i).not_ge good
      rcases OMA.ZeroSinks.forcing_forest_alternative U F m size top sub closed with
        ⟨i,_,allCoefficients⟩ | forest
      · exact (bad i).not_ge (allCoefficients (fun B => ∏ j ∈ B, x j)
          (fun _ => prod_nonneg (fun j _ => hx j)))
      obtain ⟨i,good⟩ := four n m F x hm
        ⟨U,top,size,sub,hfour,several,show sinks.card ≤ 6 by omega,(by
          intro i iu
          let P (A : Finset (Fin n)) := A.card ≤ 3 ∧
            (3 ≤ A.card → ∀ j ∈ A, ∀ X ∈ F, j ∉ X → i ∉ X)
          have move (s t : Finset (Fin n)) (e:s=t) (h:P s) : P t := e ▸ h
          exact move _ _ (by ext j; simp only [mem_filter]) (forest i iu)),ranks⟩ closed small hx
      exact (bad i).not_ge good
  by_cases hthree : holes.card=3
  · exact three n m F x hm ⟨U,top,size,sub,hthree⟩ closed small hx
  have unique := card_le_one.mp (show holes.card≤1 by omega)
  have others (k) (hk : k∈U) (ne : k≠a) : U.erase k∈F := by
    by_contra abs
    exact ne (unique k (show k∈holes from mem_filter.mpr ⟨hk,abs⟩) a aH)
  obtain ⟨k,_,bound⟩ := OMA.FiveTransport.one_missing_coordinate OMA.FivePartner.local_score
    U F top sub closed m size a aU miss others
    (fun B => ∏ i ∈ B, x i) (fun B => prod_nonneg (fun i _ => hx i))
  exact ⟨k,bound⟩

end OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1

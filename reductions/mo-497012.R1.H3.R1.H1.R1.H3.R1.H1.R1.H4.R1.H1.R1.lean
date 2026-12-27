import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012
open LaurentPolynomial (T C)
open scoped BigOperators

namespace OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1

private abbrev L := LaurentPolynomial ℤ

private def finiteLength (d : AffineType) : ℕ :=
  match d with
  | .A k => (k + 1) * (k + 2) / 2
  | .B k => (k + 3) ^ 2
  | .C k => (k + 2) ^ 2
  | .D k => (k + 4) * (k + 3)
  | .E6 => 36
  | .E7 => 63
  | .E8 => 120
  | .F4 => 24
  | .G2 => 6

private def isShort (d : AffineType) (i : ℕ) : Bool :=
  match d with
  | .B k => i == k + 3
  | .C k => decide (0 < i ∧ i < k + 2)
  | .F4 => decide (3 ≤ i)
  | .G2 => i == 1
  | _ => false

private def cartan (d : AffineType) (i j : Fin (d.rank + 1)) : ℤ :=
  match d.exponent i j with
  | 1 => 2
  | 3 => -1
  | 4 => if isShort d i then -2 else -1
  | 6 => if isShort d i then -3 else -1
  | _ => 0

/-- The positive null vector of the affine Cartan matrix, with affine entry one. -/
private def mark (d : AffineType) (i : ℕ) : ℤ :=
  match d with
  | .A _ => 1
  | .B _ => if i ≤ 1 then 1 else 2
  | .C k => if i = 0 ∨ i = k + 2 then 1 else 2
  | .D k => if i ≤ 1 ∨ k + 3 ≤ i then 1 else 2
  | .E6 => [1, 1, 2, 2, 3, 2, 1][i]?.getD 0
  | .E7 => [1, 2, 2, 3, 4, 3, 2, 1][i]?.getD 0
  | .E8 => [1, 2, 3, 4, 6, 5, 4, 3, 2][i]?.getD 0
  | .F4 => [1, 2, 3, 4, 2][i]?.getD 0
  | .G2 => [1, 3, 2][i]?.getD 0

private noncomputable def row {r : ℕ} {M : CoxeterMatrix (Fin (r + 1))}
    (b : ℕ) (c : M.Group →₀ L) (u : M.Group) : L :=
  T (-(b : ℤ)) * c u

private def level (d : AffineType) : ℤ :=
  ∑ j : Fin (d.rank + 1), mark d j.val

private noncomputable def coords (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (x : M.Group) : Fin (d.rank + 1) → ℤ :=
  let w := Classical.choose (M.toCoxeterSystem.exists_isReduced x)
  w.foldr (fun s (v : Fin (d.rank + 1) → ℤ) i => v i - cartan d s i * v s) (fun _ => 1)

/-- The finite diagram involution induced by the longest element. -/
private def opposite (d : AffineType) (i : Fin (d.rank + 1)) : Fin (d.rank + 1) :=
  Fin.ofNat (d.rank + 1) (match d with
    | .A k => k + 2 - i.val
    | .D k => if k % 2 = 1 ∧ i.val = k + 3 then k + 4
              else if k % 2 = 1 ∧ i.val = k + 4 then k + 3 else i.val
    | .E6 => if i.val = 1 then 6 else if i.val = 6 then 1
              else if i.val = 3 then 5 else if i.val = 5 then 3 else i.val
    | _ => i.val)

/-- Reflection in the upper corner of the box containing the first alcove. -/
private def Reflected (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (y z : M.Group) : Prop :=
  ∀ i, i.val ≠ 0 →
    0 ≤ coords d M y i ∧
    coords d M z i =
      (coords d M y i / level d + 2) * level d - coords d M y (opposite d i) % level d

open Classical in
private noncomputable def finiteAtMost {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) :
    ℕ → Finset M.Group
  | 0 => {1}
  | k + 1 => finiteAtMost M k ∪
      (Finset.univ.filter (fun s : Fin (r + 1) => s.val ≠ 0)).biUnion
        (fun s => (finiteAtMost M k).image (fun g => g * M.simple s))

private theorem one_mem_finiteAtMost {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (k : ℕ) :
    (1 : M.Group) ∈ finiteAtMost M k := by
  classical
  induction k with
  | zero => simp [finiteAtMost]
  | succ k ih => exact Finset.mem_union_left _ ih

theorem finite_word {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (k : ℕ)
    (g : M.Group) (hg : g ∈ finiteAtMost M k) :
    ∃ w : List (Fin (r + 1)), (∀ i ∈ w, i.val ≠ 0) ∧ M.toCoxeterSystem.wordProd w = g := by
  classical
  induction k generalizing g with
  | zero =>
    have he : g = 1 := by simpa [finiteAtMost] using hg
    exact ⟨[], by simp, by simp [he]⟩
  | succ k ih =>
    rw [finiteAtMost] at hg
    rcases Finset.mem_union.mp hg with hp | hp
    · exact ih g hp
    · obtain ⟨i, hi, hmul⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hmul
      obtain ⟨w, hw, hp⟩ := ih x hx
      refine ⟨w ++ [i], ?_, ?_⟩
      · intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · exact hw j hj
        · obtain rfl : j = i := by simpa using hj
          exact (Finset.mem_filter.mp hi).2
      · simp [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons, hp]

private noncomputable def boxFloor (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (z : M.Group) (i : Fin (d.rank + 1)) : ℤ :=
  if i.val = 0 then 0 else (coords d M z i - 1) / level d

private noncomputable def finiteAction (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (g : M.Group) (v : Fin (d.rank + 1) → ℤ) : Fin (d.rank + 1) → ℤ :=
  let w := Classical.choose (M.toCoxeterSystem.exists_isReduced g)
  w.foldr (fun s (v : Fin (d.rank + 1) → ℤ) i => v i - cartan d s i * v s) v

private theorem finiteAction_one (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (v : Fin (d.rank + 1) → ℤ) : finiteAction d M 1 v = v := by
  let h := M.toCoxeterSystem.exists_isReduced (1 : M.Group)
  have hw := Classical.choose_spec h
  have hwlen := hw.1.eq
  rw [← hw.2, M.toCoxeterSystem.length_one] at hwlen
  have hn := List.eq_nil_of_length_eq_zero hwlen.symm
  unfold finiteAction
  change (Classical.choose h).foldr _ v = v
  simp [hn]

/-- The leading alcove of the periodic column when the lower box corner of z is acted on by g.
Use residues in the interval from one through the level, so the division works at endpoints. -/
private def AtCorner (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (g z u : M.Group) : Prop :=
  ∀ i, i.val ≠ 0 →
    coords d M u (opposite d i) =
      finiteAction d M g (boxFloor d M z) (opposite d i) * level d -
        ((coords d M z i - 1) % level d + 1)

/-- Coordinate arithmetic for the upper and lower box reflections. -/
def H1 : Prop :=
  ∀ (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1))) (y z : M.Group),
    Reflected d M y z →
      (∀ i, i.val ≠ 0 → level d < coords d M z i) ∧ AtCorner d M 1 z y

/-- The affine alcove coordinates separate dominant alcoves. A nonidentity finite Weyl
element sends a strictly dominant lower box corner outside the dominant chamber. -/
def H2 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Fin (d.rank + 1))), (∀ i j, M.M i j = d.exponent i j) →
      (∀ u v : M.Group, IsDominant M u → IsDominant M v →
        (∀ i, i.val ≠ 0 → coords d M u (opposite d i) = coords d M v (opposite d i)) → u = v) ∧
      ∀ z, IsDominant M z → (∀ i, i.val ≠ 0 → level d < coords d M z i) →
        ∀ g ∈ finiteAtMost M (finiteLength d), g ≠ 1 →
          ∀ u, IsDominant M u → ¬ AtCorner d M g z u

private noncomputable def relativePoint (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (g z u : M.Group) (i : Fin (d.rank + 1)) : ℤ :=
  if i.val = 0 then 0 else
    coords d M u (opposite d i) -
      finiteAction d M g (boxFloor d M z) (opposite d i) * level d

private noncomputable def leadingPoint (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (z : M.Group) (i : Fin (d.rank + 1)) : ℤ :=
  if i.val = 0 then 0 else -((coords d M z i - 1) % level d + 1)

private theorem relative_eq_leading {d : AffineType} {M : CoxeterMatrix (Fin (d.rank + 1))}
    (g z u : M.Group) : relativePoint d M g z u = leadingPoint d M z ↔ AtCorner d M g z u := by
  constructor
  · intro h i hi
    have he := congrFun h i
    simp only [relativePoint, leadingPoint, if_neg hi] at he
    omega
  · intro h
    funext i
    by_cases hi : i.val = 0
    · simp [relativePoint, leadingPoint, hi]
    · have he := h i hi
      simp only [relativePoint, leadingPoint, if_neg hi]
      omega

/-- The triangular bar-invariant vectors have unique normalization. -/
def H3 : Prop :=
  ∀ (r : ℕ) (M : CoxeterMatrix (Fin (r + 1))) (z : M.Group), IsDominant M z →
    ∀ c c' : M.Group →₀ L, IsCanonical M z c → IsCanonical M z c' → c = c'

open Classical in
/-- A single periodic column in box coordinates has the leading term of Lusztig's
Lemma 4.21. The signed sum over finite Weyl translates of this column restricts
to the deep canonical column by Soergel's Theorem 5.3. -/
def H4 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Fin (d.rank + 1))), (∀ i j, M.M i j = d.exponent i j) →
      ∀ z, IsDominant M z → (∀ i, i.val ≠ 0 → level d < coords d M z i) →
        ∃ P : (Fin (d.rank + 1) → ℤ) →₀ L,
          (∀ p n, 0 ≤ n →
            (T (-(finiteLength d : ℤ)) * P p).coeff n =
              if n = 0 ∧ p = leadingPoint d M z then 1 else 0) ∧
          ∃ c, IsCanonical M z c ∧ ∀ u, IsDominant M u →
            c u = ∑ g ∈ finiteAtMost M (finiteLength d),
              C ((-1 : ℤ) ^ M.toCoxeterSystem.length g) * P (relativePoint d M g z u)

private theorem coeff_constant_mul (a : ℤ) (q : L) (n : ℤ) :
    (C a * q).coeff n = a * q.coeff n := by
  rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  classical
  intro h1 h2 h3 h4 d hd M hm y z hy hz href c hc
  dsimp only
  intro u n hn
  change Reflected d M y z at href
  change (row (finiteLength d) c u).coeff n = _
  obtain ⟨hdeep, hyCorner⟩ := h1 d M y z href
  obtain ⟨hinj, hsep⟩ := h2 d hd M hm
  by_cases hu : IsDominant M u
  · obtain ⟨P, htop, c', hc', halt⟩ := h4 d hd M hm z hz hdeep
    have hcc' := h3 _ M z hz c c' hc hc'
    have hcoeff (g : M.Group) :
        (T (-(finiteLength d : ℤ)) * P (relativePoint d M g z u)).coeff n =
          if n = 0 ∧ AtCorner d M g z u then 1 else 0 := by
      rw [htop _ _ hn]
      by_cases h : AtCorner d M g z u
      · simp [h, (relative_eq_leading g z u).2 h]
      · simp [h, mt (relative_eq_leading g z u).1 h]
    have hcorner : AtCorner d M 1 z u ↔ u = y := by
      constructor
      · intro h
        exact hinj u y hu hy fun i hi => (h i hi).trans (hyCorner i hi).symm
      · rintro rfl
        exact hyCorner
    let S := finiteAtMost M (finiteLength d)
    let a := fun g : M.Group => (-1 : ℤ) ^ M.toCoxeterSystem.length g
    let t : L := T (-(finiteLength d : ℤ))
    have hsum : row (finiteLength d) c u = ∑ g ∈ S, C (a g) * (t * P (relativePoint d M g z u)) := by
      unfold row
      rw [hcc', halt u hu, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      change t * (C (a g) * P (relativePoint d M g z u)) = C (a g) * (t * P (relativePoint d M g z u))
      ac_rfl
    rw [hsum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single_of_mem 1 (one_mem_finiteAtMost M (finiteLength d))]
    · rw [coeff_constant_mul, hcoeff 1]
      change a 1 * (if n = 0 ∧ AtCorner d M 1 z u then 1 else 0) = _
      by_cases he : u = y
      · simp [a, he, hyCorner, ← LaurentPolynomial.T_zero, eq_comm]
      · simp [a, hcorner, he]
    · intro g hg hg1
      rw [coeff_constant_mul, hcoeff g]
      simp [hsep z hz hdeep g hg hg1 u hu]
  · have huy : u ≠ y := fun h => hu (h.symm ▸ hy)
    have huz : u ≠ z := fun h => hu (h.symm ▸ hz)
    have hzero : c u = 0 := by simpa [hu] using hc.2.1 u huz
    simp [row, hzero, huy]

end OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1

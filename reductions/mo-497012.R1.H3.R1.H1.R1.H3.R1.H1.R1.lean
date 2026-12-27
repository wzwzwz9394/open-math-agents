import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012
open LaurentPolynomial (T)
open scoped BigOperators

namespace OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1

private abbrev L := LaurentPolynomial ℤ

section

variable {G : Type*}

private theorem linear_apply {V : Type*} [AddCommMonoid V] [Module L V] (A : G → V) (f : G →₀ L) :
    Finsupp.linearCombination L A f = ∑ x ∈ f.support, f x • A x := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]

private def degreeAtMost (p : L) (d : ℤ) : Prop :=
  ∀ n ∈ p.coeff.support, n ≤ d

private noncomputable def diff (A : G → G →₀ L) : Module.End L (G →₀ L) :=
  Finsupp.linearCombination L (fun x => Finsupp.single x 1 - A x)

/-- The finite geometric sum for the inverse column at a generator of length `len x`. -/
private noncomputable def inverseColumn (len : G → ℕ) (A : G → G →₀ L) (x : G) : G →₀ L :=
  ∑ k ∈ Finset.range (len x + 1), (diff A ^ k) (Finsupp.single x 1)

private def Strict (dom : G → Prop) (len : G → ℕ) (A : G → G →₀ L) : Prop :=
  ∀ x, dom x → ∀ y, (Finsupp.single x (1 : L) - A x) y ≠ 0 →
    dom y ∧ len y < len x ∧ degreeAtMost ((Finsupp.single x (1 : L) - A x) y) (-1)

open Classical in
private noncomputable def sphericalBar {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (w : List (Fin (r + 1))) : M.Group →₀ L :=
  w.foldl (fun c s =>
    c.sum fun x p =>
      let xs := x * M.simple s
      let terms := if IsDominant M xs then
        inverseSimpleTerms x xs true (decide (M.toCoxeterSystem.length x <
          M.toCoxeterSystem.length xs))
      else [(x, 1, 1)]
      terms.foldl (fun acc (y, e, a) =>
        acc + Finsupp.single y (p * LaurentPolynomial.C a * T e)) 0)
    (Finsupp.single 1 1)

open Classical in
private def spherical {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x : M.Group)
    (c : M.Group →₀ L) : Prop :=
  c x = 1 ∧
  (∀ y, y ≠ x →
    if IsDominant M y ∧ bruhatLE M y x then
      ∃ p : Polynomial ℤ, c y = T 1 * p.toLaurent
    else c y = 0) ∧
  c = c.sum (fun y p => LaurentPolynomial.invert p •
    sphericalBar M (Classical.choose (M.toCoxeterSystem.exists_isReduced y)))

private noncomputable def twist {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x : M.Group)
    (c : M.Group →₀ L) : M.Group →₀ L :=
  c.sum fun y p => Finsupp.single y ((-1 : L) ^
    (M.toCoxeterSystem.length x + M.toCoxeterSystem.length y) * LaurentPolynomial.invert p)

private theorem twist_apply {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x y : M.Group)
    (c : M.Group →₀ L) :
    twist M x c y = (-1 : L) ^
      (M.toCoxeterSystem.length x + M.toCoxeterSystem.length y) * LaurentPolynomial.invert (c y) :=
  OMA.R_mo_497012_R1_H3_R1_H1_R1.twist_apply M x y c

private theorem length_lt_of_bruhat {r : ℕ} {M : CoxeterMatrix (Fin (r + 1))}
    {x y : M.Group} (hne : y ≠ x) (h : bruhatLE M y x) :
    M.toCoxeterSystem.length y < M.toCoxeterSystem.length x := by
  obtain ⟨u, w, hsub, hu, hw, hupy, hwpx⟩ := h
  rw [← hupy, ← hwpx, hu.eq, hw.eq]
  apply lt_of_le_of_ne hsub.length_le
  intro hlen
  have huw : u = w := (List.Sublist.length_eq hsub).mp hlen
  exact hne (hupy.symm.trans (huw ▸ hwpx))

private theorem positive_coeff {p : Polynomial ℤ} {n : ℤ}
    (hn : n ∈ (T 1 * p.toLaurent).coeff.support) : 0 < n := by
  classical
  obtain ⟨i, hi, j, hj, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hn)
  have hi' : i = 1 := by
    have hs := LaurentPolynomial.support_C_mul_T (1 : ℤ) 1
    rw [map_one, one_mul] at hs
    exact Finset.mem_singleton.mp (hs hi)
  rw [LaurentPolynomial.support_coeff_toLaurent] at hj
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hj
  rw [hi']
  change 0 < (1 : ℤ) + (j : ℤ)
  omega

private theorem spherical_triangular {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (S : M.Group → M.Group →₀ L)
    (hS : ∀ x, IsDominant M x → spherical M x (S x)) :
    let A := fun x => twist M x (S x)
    Strict (IsDominant M) M.toCoxeterSystem.length A ∧
      (∀ x y, IsDominant M x → A x y ≠ 0 → IsDominant M y) := by
  classical
  intro A
  have hzero (x y : M.Group) (hz : S x y = 0) : A x y = 0 := by
    simp [A, twist_apply, hz]
  have hdiag (x : M.Group) (hx : IsDominant M x) : A x x = 1 := by
    rw [show A x x = twist M x (S x) x from rfl, twist_apply, (hS x hx).1, map_one, mul_one,
      pow_add, ← pow_two, ← pow_mul]
    simp
  have hbelow (x y : M.Group) (hx : IsDominant M x) (hne : y ≠ x) (hy : A x y ≠ 0) :
      (IsDominant M y ∧ bruhatLE M y x) ∧ ∃ p : Polynomial ℤ, S x y = T 1 * p.toLaurent := by
    have h := (hS x hx).2.1 y hne
    split at h
    · exact ⟨‹IsDominant M y ∧ bruhatLE M y x›, h⟩
    · exact (hy (hzero x y h)).elim
  constructor
  · intro x hx y hy
    have hne : y ≠ x := by
      rintro rfl
      apply hy
      simp [hdiag _ hx]
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, zero_sub, neg_ne_zero] at hy
    obtain ⟨⟨hyd, hbru⟩, p, hp⟩ := hbelow x y hx hne hy
    refine ⟨hyd, length_lt_of_bruhat hne hbru, ?_⟩
    intro n hn
    have hcoeff := Finsupp.mem_support_iff.mp hn
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, zero_sub] at hcoeff
    change (-twist M x (S x) y).coeff n ≠ 0 at hcoeff
    rw [twist_apply] at hcoeff
    have hn' : (S x y).coeff (-n) ≠ 0 := by
      intro hz
      rcases neg_one_pow_eq_or L (M.toCoxeterSystem.length x + M.toCoxeterSystem.length y) with h | h <;>
        simp [h, LaurentPolynomial.invert_apply, hz] at hcoeff
    rw [hp] at hn'
    have := positive_coeff (Finsupp.mem_support_iff.mpr hn')
    omega
  · intro x y hx hy
    by_cases hne : y = x
    · exact hne.symm ▸ hx
    · exact (hbelow x y hx hne hy).1.1

/-- The length of the longest element in the finite Weyl group. -/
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

/-- The translated dominant chamber, using scaled affine simple root coordinates.
The base point has every coordinate one and has affine level equal to the sum of the marks.
The chamber translated by the Weyl vector requires each finite coordinate above that level. -/
private noncomputable def Deep (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (x : M.Group) : Prop :=
  let w := Classical.choose (M.toCoxeterSystem.exists_isReduced x)
  let coords := w.foldr (fun s (v : Fin (d.rank + 1) → ℤ) i =>
    v i - cartan d s i * v s) (fun _ => 1)
  ∀ i : Fin (d.rank + 1), i.val ≠ 0 → (∑ j : Fin (d.rank + 1), mark d j.val) < coords i

private noncomputable def row {r : ℕ} {M : CoxeterMatrix (Fin (r + 1))}
    (b : ℕ) (c : M.Group →₀ L) (u : M.Group) : L :=
  T (-(b : ℤ)) * c u

end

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

private theorem level_pos (d : AffineType) : 0 < level d := by
  have hmark (j : Fin (d.rank + 1)) : 0 ≤ mark d j.val := by
    cases d with
    | A k => simp [mark]
    | B k => simp only [mark]; split_ifs <;> norm_num
    | C k => simp only [mark]; split_ifs <;> norm_num
    | D k => simp only [mark]; split_ifs <;> norm_num
    | E6 => change Fin 7 at j; fin_cases j <;> decide +kernel
    | E7 => change Fin 8 at j; fin_cases j <;> decide +kernel
    | E8 => change Fin 9 at j; fin_cases j <;> decide +kernel
    | F4 => change Fin 5 at j; fin_cases j <;> decide +kernel
    | G2 => change Fin 3 at j; fin_cases j <;> decide +kernel
  have hone : mark d (0 : Fin (d.rank + 1)).val = 1 := by
    cases d <;> simp [mark]
  have hs : mark d (0 : Fin (d.rank + 1)).val ≤ level d :=
    Finset.single_le_sum (f := fun j : Fin (d.rank + 1) => mark d j.val)
      (fun j _ => hmark j) (Finset.mem_univ 0)
  omega

private theorem reflected_deep {d : AffineType} {M : CoxeterMatrix (Fin (d.rank + 1))}
    {y z : M.Group} (h : Reflected d M y z) : Deep d M z := by
  change ∀ i : Fin (d.rank + 1), i.val ≠ 0 → level d < coords d M z i
  intro i hi
  obtain ⟨hy, hz⟩ := h i hi
  have hp := level_pos d
  have hq : 0 ≤ coords d M y i / level d := Int.ediv_nonneg hy hp.le
  have hr := Int.emod_lt_of_pos (coords d M y (opposite d i)) hp
  have hmul : 0 ≤ (coords d M y i / level d) * level d := mul_nonneg hq hp.le
  rw [hz, add_mul, two_mul]
  linarith

/-- The reflection in the box corner is represented by a dominant element.
For the upper integral corner λ the affine group element is the longest finite
element followed by translation by λ minus its image under that element. -/
def H1 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Fin (d.rank + 1))), (∀ i j, M.M i j = d.exponent i j) →
      ∀ y, IsDominant M y → ∃ z, IsDominant M z ∧ Reflected d M y z

/-- The antispherical canonical basis exists. -/
def H2 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Fin (d.rank + 1))), (∀ i j, M.M i j = d.exponent i j) →
      ∀ z, IsDominant M z → ∃ c, IsCanonical M z c

/-- The spherical canonical basis exists. -/
def H3 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Fin (d.rank + 1))), (∀ i j, M.M i j = d.exponent i j) →
      ∃ S : M.Group → M.Group →₀ L, ∀ x, IsDominant M x → spherical M x (S x)

open Classical in
/-- The reflected-vector identification in Soergel, Theorem 5.1, and the signed
dual pairing in Theorem 3.6 give this equality. -/
def H4 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Fin (d.rank + 1))), (∀ i j, M.M i j = d.exponent i j) →
      ∀ y z, IsDominant M y → IsDominant M z → Reflected d M y z →
        ∀ c, IsCanonical M z c → ∀ x, IsDominant M x → ∀ s, spherical M x s →
          Finsupp.linearCombination L (row (finiteLength d) c) (twist M x s) =
            if x = y then 1 else 0

open Classical in
private theorem recover_entry {G : Type*} (A : G → G →₀ L) (R : G → L)
    (y : G) (dom : G → Prop) (hR : ∀ u, dom u →
      Finsupp.linearCombination L R (A u) = if u = y then 1 else 0)
    (f : G →₀ L) (hf : ∀ u ∈ f.support, dom u) :
    Finsupp.linearCombination L R (Finsupp.linearCombination L A f) = f y := by
  classical
  rw [linear_apply A f, map_sum, Finset.sum_eq_single y]
  · by_cases hy : y ∈ f.support
    · rw [map_smul, hR y (hf y hy), if_pos rfl, smul_eq_mul, mul_one]
    · simp [Finsupp.notMem_support_iff.mp hy]
  · intro u hu huy
    rw [map_smul, hR u (hf u hu), if_neg huy, smul_zero]
  · intro hy
    simp [Finsupp.notMem_support_iff.mp hy]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1.H1 := by
  classical
  intro h1 h2 h3 h4 d hd M hm y hy
  obtain ⟨z, hz, hreflect⟩ := h1 d hd M hm y hy
  obtain ⟨c, hc⟩ := h2 d hd M hm z hz
  obtain ⟨S, hS⟩ := h3 d hd M hm
  let A := fun x => twist M x (S x)
  let K := fun x => inverseColumn M.toCoxeterSystem.length A x
  let R := row (finiteLength d) c
  let B := Finsupp.linearCombination L R
  obtain ⟨hs, ha⟩ := spherical_triangular M S hS
  obtain ⟨hdom, hdiag, hneg, hright, _⟩ :=
    OMA.R_mo_497012_R1_H3_R1_H1_R1.inverse_facts
      (dom := IsDominant M) (len := M.toCoxeterSystem.length) (A := A) hs ha
  have hpair (x : M.Group) (hx : IsDominant M x) :
      B (A x) = if x = y then 1 else 0 :=
    h4 d hd M hm y z hy hz hreflect c hc x hx (S x) (hS x hx)
  have hentry (x : M.Group) (hx : IsDominant M x) : R x = K x y := by
    have h := congrArg B (hright x hx)
    change B (Finsupp.linearCombination L A (K x)) = B (Finsupp.single x 1) at h
    rw [recover_entry A R y (IsDominant M) hpair (K x)
      (fun u hu => hdom x u hx (Finsupp.mem_support_iff.mp hu))] at h
    symm
    simpa [B, Finsupp.linearCombination_single] using h
  refine ⟨z, reflected_deep hreflect, c, hc, ?_, ?_⟩
  · exact (hentry y hy).trans (hdiag y hy)
  · intro u huy
    change degreeAtMost (R u) (-1)
    by_cases hu : IsDominant M u
    · rw [hentry u hu]
      exact hneg u y hu huy.symm
    · have hne : u ≠ z := fun he => hu (he.symm ▸ hz)
      have hcz : c u = 0 := by simpa [hu] using hc.2.1 u hne
      simp [R, row, hcz, degreeAtMost]

end OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1

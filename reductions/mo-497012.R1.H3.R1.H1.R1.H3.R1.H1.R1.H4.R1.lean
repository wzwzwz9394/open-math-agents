import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012
open LaurentPolynomial (T invert)
open scoped BigOperators

namespace OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1

private abbrev L := LaurentPolynomial ℤ
private theorem invert_invert (p : L) : invert (invert p) = p :=
  LaurentPolynomial.involutive_invert p

variable {G : Type*}

private theorem linear_apply {V : Type*} [AddCommMonoid V] [Module L V] (A : G → V) (f : G →₀ L) :
    Finsupp.linearCombination L A f = ∑ x ∈ f.support, f x • A x := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]

private def degreeAtMost (p : L) (d : ℤ) : Prop :=
  ∀ n ∈ p.coeff.support, n ≤ d

private theorem degree_one : degreeAtMost 1 0 := by
  intro n hn
  have hs : (1 : L).coeff.support ⊆ {0} := by
    simpa using LaurentPolynomial.support_C_mul_T (1 : ℤ) 0
  exact le_of_eq (Finset.mem_singleton.mp (hs hn))

private theorem degree_sum {ι : Type*} (s : Finset ι) (f : ι → L) (d : ℤ)
    (h : ∀ i ∈ s, degreeAtMost (f i) d) : degreeAtMost (∑ i ∈ s, f i) d := by
  intro n hn
  by_contra! hdn
  apply Finsupp.mem_support_iff.mp hn
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  by_contra hn'
  exact (not_le.mpr hdn) (h i hi n (Finsupp.mem_support_iff.mpr hn'))

private theorem degree_mul {p q : L} {a b : ℤ}
    (hp : degreeAtMost p a) (hq : degreeAtMost q b) : degreeAtMost (p * q) (a + b) := by
  classical
  intro n hn
  obtain ⟨i, hi, j, hj, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hn)
  exact add_le_add (hp i hi) (hq j hj)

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

private theorem twist_difference {r : ℕ} {M : CoxeterMatrix (Fin (r + 1))}
    {x : M.Group} {s : M.Group →₀ L} (hs : spherical M x s) (u : M.Group) :
    degreeAtMost ((Finsupp.single x (1 : L) - twist M x s) u) (-1) := by
  classical
  by_cases h : u = x
  · subst u
    have hdiag : twist M x s x = 1 := by
      rw [twist_apply, hs.1, map_one, mul_one, pow_add, ← pow_two, ← pow_mul]
      simp
    simp [hdiag, degreeAtMost]
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne h, zero_sub, twist_apply]
    have hs' := hs.2.1 u h
    split at hs'
    · obtain ⟨p, hp⟩ := hs'
      intro n hn
      have hcoeff := Finsupp.mem_support_iff.mp hn
      have hn' : (s u).coeff (-n) ≠ 0 := by
        intro hz
        rcases neg_one_pow_eq_or L
          (M.toCoxeterSystem.length x + M.toCoxeterSystem.length u) with hs | hs <;>
          simp [hs, LaurentPolynomial.invert_apply, hz] at hcoeff
      rw [hp] at hn'
      have := positive_coeff (Finsupp.mem_support_iff.mpr hn')
      omega
    · simp [hs', degreeAtMost]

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

private theorem coeff_zero_above {p : L} {d n : ℤ} (hp : degreeAtMost p d) (hn : d < n) :
    p.coeff n = 0 := by
  by_contra hne
  exact (not_le_of_gt hn) (hp n (Finsupp.mem_support_iff.mpr hne))

open Classical in
private theorem row_pairing (R : G → L) {x y : G} {A : G →₀ L}
    (hstrict : ∀ u, degreeAtMost (((Finsupp.single x (1 : L) : G →₀ L) - A) u) (-1))
    (hprofile : ∀ u n, 0 ≤ n → (R u).coeff n = (if u = y then (1 : L) else 0).coeff n)
    (hsym : LaurentPolynomial.invert (Finsupp.linearCombination L R A) =
      Finsupp.linearCombination L R A) :
    Finsupp.linearCombination L R A = if x = y then 1 else 0 := by
  classical
  let B := Finsupp.linearCombination L R
  let p := B A
  have hR (u : G) : degreeAtMost (R u) 0 := by
    intro n hn
    by_contra! hpos
    apply Finsupp.mem_support_iff.mp hn
    rw [hprofile u n hpos.le]
    split
    · exact coeff_zero_above degree_one hpos
    · simp
  have hd : degreeAtMost (R x - p) (-1) := by
    have he : R x - p = B (Finsupp.single x 1 - A) := by simp [B, p]
    rw [he, show B = Finsupp.linearCombination L R from rfl, linear_apply]
    apply degree_sum
    intro u hu
    simpa [smul_eq_mul] using degree_mul (hstrict u) (hR u)
  have hp (n : ℤ) (hn : 0 ≤ n) :
      p.coeff n = (if x = y then (1 : L) else 0).coeff n := by
    have he := coeff_zero_above hd (show -1 < n by omega)
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at he
    rw [← he]
    exact hprofile x n hn
  change p = _
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  by_cases hn : 0 ≤ n
  · exact hp n hn
  · have hs := congrArg (fun f : L => f.coeff n) hsym
    change (LaurentPolynomial.invert p).coeff n = p.coeff n at hs
    rw [LaurentPolynomial.invert_apply] at hs
    have hh := hp (-n) (by omega)
    have he : LaurentPolynomial.invert (if x = y then (1 : L) else 0) =
        (if x = y then (1 : L) else 0) := by
      split <;> simp
    have hh' := congrArg (fun f : L => f.coeff n) he
    change (LaurentPolynomial.invert _).coeff n = _ at hh'
    rw [LaurentPolynomial.invert_apply] at hh'
    exact hs.symm.trans (hh.trans hh')

private noncomputable def barColumn {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (u : M.Group) : M.Group →₀ L :=
  sphericalBar M (Classical.choose (M.toCoxeterSystem.exists_isReduced u))

private noncomputable def signedRow {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (R : M.Group → L) (u : M.Group) : L :=
  (-1 : L) ^ M.toCoxeterSystem.length u * R u

private theorem spherical_support {r : ℕ} {M : CoxeterMatrix (Fin (r + 1))}
    {x : M.Group} {s : M.Group →₀ L} (hx : IsDominant M x) (hs : spherical M x s)
    (u : M.Group) (hu : u ∈ s.support) : IsDominant M u := by
  classical
  by_cases h : u = x
  · simpa [h] using hx
  · by_contra hn
    exact Finsupp.mem_support_iff.mp hu (by simpa [hn] using hs.2.1 u h)

private theorem signed_eval_fixed {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (R : M.Group → L) {x : M.Group} {s : M.Group →₀ L}
    (hx : IsDominant M x) (hs : spherical M x s)
    (hbar : ∀ u, IsDominant M u →
      Finsupp.linearCombination L (fun t => invert (signedRow M R t)) (barColumn M u) =
        signedRow M R u) :
    let B := Finsupp.linearCombination L (fun t => invert (signedRow M R t))
    B s = invert (B s) := by
  classical
  let K := signedRow M R
  let B := Finsupp.linearCombination L (fun t => invert (K t))
  change B s = invert (B s)
  have he : s = ∑ u ∈ s.support, invert (s u) • barColumn M u := hs.2.2
  calc
    B s = ∑ u ∈ s.support, invert (s u) * K u := by
      conv_lhs => rw [he]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [map_smul, show B (barColumn M u) = K u from hbar u (spherical_support hx hs u hu)]
      rfl
    _ = invert (B s) := by
      rw [show B s = ∑ u ∈ s.support, s u • invert (K u) from linear_apply _ _,
        map_sum]
      simp only [smul_eq_mul, map_mul, invert_invert]

private theorem twisted_pairing {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (R : M.Group → L) (x : M.Group) (s : M.Group →₀ L) :
    Finsupp.linearCombination L R (twist M x s) =
      (-1 : L) ^ M.toCoxeterSystem.length x *
        invert (Finsupp.linearCombination L (fun t => invert (signedRow M R t)) s) := by
  classical
  change Finsupp.linearCombination L R
    (s.sum fun u p => Finsupp.single u
      ((-1 : L) ^ (M.toCoxeterSystem.length x + M.toCoxeterSystem.length u) * invert p)) = _
  simp only [Finsupp.sum, map_sum, Finsupp.linearCombination_single, linear_apply,
    smul_eq_mul, map_mul, invert_invert, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [signedRow, pow_add]
  ring

open Classical in
/-- Only the entry at the original alcove contributes in the top degree or above. -/
def H1 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Fin (d.rank + 1))), (∀ i j, M.M i j = d.exponent i j) →
      ∀ y z, IsDominant M y → IsDominant M z → Reflected d M y z →
        ∀ c, IsCanonical M z c →
          let R := row (finiteLength d) c
          ∀ u n, 0 ≤ n → (R u).coeff n = (if u = y then (1 : L) else 0).coeff n

/-- The shifted reflected column, with the length sign and variable inversion,
intertwines the spherical bar with scalar inversion on standard basis vectors. -/
def H2 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Fin (d.rank + 1))), (∀ i j, M.M i j = d.exponent i j) →
      ∀ y z, IsDominant M y → IsDominant M z → Reflected d M y z →
        ∀ c, IsCanonical M z c →
          let K := signedRow M (row (finiteLength d) c)
          ∀ u, IsDominant M u →
            Finsupp.linearCombination L (fun t => invert (K t)) (barColumn M u) = K u

theorem main : H1 → H2 → OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
  classical
  intro h1 h2 d hd M hm y z hy hz href c hc x hx s hs
  change Reflected d M y z at href
  change spherical M x s at hs
  let R := row (finiteLength d) c
  let B := Finsupp.linearCombination L (fun t => invert (signedRow M R t))
  have hprofile := h1 d hd M hm y z hy hz href c hc
  have hfix : B s = invert (B s) :=
    signed_eval_fixed M R hx hs (h2 d hd M hm y z hy hz href c hc)
  have hsym : invert (Finsupp.linearCombination L R (twist M x s)) =
      Finsupp.linearCombination L R (twist M x s) := by
    rw [twisted_pairing M R x s]
    change invert ((-1 : L) ^ M.toCoxeterSystem.length x * invert (B s)) =
      (-1 : L) ^ M.toCoxeterSystem.length x * invert (B s)
    simpa only [map_mul, map_pow, map_neg, map_one, invert_invert]
      using congrArg (((-1 : L) ^ M.toCoxeterSystem.length x) * ·) hfix
  change Finsupp.linearCombination L R (twist M x s) = _
  exact row_pairing R (twist_difference hs) hprofile hsym

end OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1

import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Soergel gives the dual spherical coefficients as the inverted antispherical coefficients
of the reflected alcove, shifted by the length of the longest finite Weyl element.
See Soergel, Theorems 3.6 and 5.1, and Coulembier, Etingof, and Ostrik, Theorem 4.4.3.
https://arxiv.org/html/2511.08859v4

The degree profile and duality of the shifted rows imply exact dual pairing.
A finite inverse column then recovers the row coefficient at its input.
-/

open OMA.S_mo_497012
open LaurentPolynomial (T)
open scoped BigOperators

namespace OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1

private abbrev L := LaurentPolynomial ℤ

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

private theorem coeff_zero_above {p : L} {d n : ℤ} (hp : degreeAtMost p d) (hn : d < n) :
    p.coeff n = 0 := by
  by_contra hne
  exact (not_le_of_gt hn) (hp n (Finsupp.mem_support_iff.mpr hne))

open Classical in
private theorem row_pairing {dom : G → Prop} {len : G → ℕ} {A : G → G →₀ L}
    (hstrict : Strict dom len A) (R : G → L) {x y : G} (hx : dom x)
    (hdiag : R y = 1) (hoff : ∀ u, u ≠ y → degreeAtMost (R u) (-1))
    (hsym : LaurentPolynomial.invert (Finsupp.linearCombination L R (A x)) =
      Finsupp.linearCombination L R (A x)) :
    Finsupp.linearCombination L R (A x) = if x = y then 1 else 0 := by
  classical
  let B := Finsupp.linearCombination L R
  let p := B (A x)
  have hR (u : G) : degreeAtMost (R u) 0 := by
    by_cases hu : u = y
    · simpa [hu, hdiag] using degree_one
    · exact fun n hn => (hoff u hu n hn).trans (by norm_num)
  have hd : degreeAtMost (R x - p) (-1) := by
    have he : R x - p = B (Finsupp.single x 1 - A x) := by simp [B, p]
    rw [he, show B = Finsupp.linearCombination L R from rfl, linear_apply]
    apply degree_sum
    intro u hu
    have h := (hstrict x hx u (Finsupp.mem_support_iff.mp hu)).2.2
    simpa [smul_eq_mul] using degree_mul h (hR u)
  have hp (n : ℤ) (hn : 0 ≤ n) :
      p.coeff n = (if x = y then (1 : L) else 0).coeff n := by
    have he := coeff_zero_above hd (show -1 < n by omega)
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at he
    rw [← he]
    by_cases hxy : x = y
    · simp [hxy, hdiag]
    · simp [hxy, coeff_zero_above (hoff x hxy) (show -1 < n by omega)]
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

private theorem canonical_nonneg {r : ℕ} {M : CoxeterMatrix (Fin (r + 1))}
    {z : M.Group} {c : M.Group →₀ L} (hc : IsCanonical M z c)
    (u : M.Group) (i : ℤ) (hi : i ∈ (c u).coeff.support) : 0 ≤ i := by
  classical
  by_cases hu : u = z
  · subst u
    rw [hc.1] at hi
    have hs : (1 : L).coeff.support ⊆ {0} := by
      simpa using LaurentPolynomial.support_C_mul_T (1 : ℤ) 0
    rw [Finset.mem_singleton.mp (hs hi)]
  · have h := hc.2.1 u hu
    split at h
    · obtain ⟨p, hp⟩ := h
      rw [hp] at hi
      exact (positive_coeff hi).le
    · simp [h] at hi

private theorem row_min {r : ℕ} {M : CoxeterMatrix (Fin (r + 1))}
    {z : M.Group} {c : M.Group →₀ L} (hc : IsCanonical M z c) (b : ℕ)
    (u : M.Group) (i : ℤ) (hi : i < -(b : ℤ)) : (row b c u).coeff i = 0 := by
  classical
  by_contra hn
  obtain ⟨j, hj, k, hk, hsum⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset (T (-(b : ℤ))) (c u)
      (Finsupp.mem_support_iff.mpr hn))
  have ht : (T (-(b : ℤ)) : L).coeff.support ⊆ {-(b : ℤ)} := by
    simpa using LaurentPolynomial.support_C_mul_T (1 : ℤ) (-(b : ℤ))
  have hj' := Finset.mem_singleton.mp (ht hj)
  have hk' := canonical_nonneg hc u k hk
  omega

/-- The degree profile of the deep antispherical vector at the reflected box index.
This is the profile in Soergel, Lemma 4.21 and Theorem 5.3. -/
def H1 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Fin (d.rank + 1))), (∀ i j, M.M i j = d.exponent i j) →
      ∀ y, IsDominant M y →
        ∃ z, Deep d M z ∧ ∃ c, IsCanonical M z c ∧
          row (finiteLength d) c y = 1 ∧
          ∀ u, u ≠ y → degreeAtMost (row (finiteLength d) c u) (-1)

/-- The shifted deep antispherical vector gives a self-dual functional on the spherical module.
Soergel, Theorem 5.1, identifies the shifted vector with the inverted dual spherical row.
The pairing in Theorem 3.6 gives the signed Kronecker delta on spherical canonical vectors.
Inverting the pairing and including the column length sign gives the pairing here. -/
def H2 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Fin (d.rank + 1))), (∀ i j, M.M i j = d.exponent i j) →
      ∀ z, Deep d M z → ∀ c, IsCanonical M z c →
        ∀ x, IsDominant M x → ∀ s, spherical M x s →
          let p := Finsupp.linearCombination L (row (finiteLength d) c) (twist M x s)
          LaurentPolynomial.invert p = p

theorem main : H1 → H2 → OMA.R_mo_497012_R1_H3_R1_H1_R1.H3 := by
  classical
  intro h1 h2 d hd M hm S hS
  let b := finiteLength d
  let A := fun x => twist M x (S x)
  let K := fun x => inverseColumn M.toCoxeterSystem.length A x
  obtain ⟨hs, ha⟩ := spherical_triangular M S hS
  have facts := OMA.R_mo_497012_R1_H3_R1_H1_R1.inverse_facts
    (dom := IsDominant M) (len := M.toCoxeterSystem.length) (A := A) hs ha
  obtain ⟨hdom, _, _, hright, _⟩ := facts
  change ∀ x y, IsDominant M x → K x y ≠ 0 → IsDominant M y at hdom
  change ∀ x, IsDominant M x → Finsupp.linearCombination L A (K x) = Finsupp.single x 1 at hright
  refine ⟨b, ?_⟩
  change ∀ x, IsDominant M x → ∀ y n, n < -(b : ℤ) → (K x y).coeff n = 0
  intro x hx y n hn
  by_cases hy : IsDominant M y
  · obtain ⟨z, hz, c, hc, hdiag, hoff⟩ := h1 d hd M hm y hy
    let R := row b c
    let B := Finsupp.linearCombination L R
    have he (u : M.Group) (hu : IsDominant M u) :
        B (A u) = if u = y then 1 else 0 :=
      row_pairing hs R hu hdiag hoff (h2 d hd M hm z hz c hc u hu (S u) (hS u hu))
    have hK (f : M.Group →₀ L) (hf : ∀ u ∈ f.support, IsDominant M u) :
        B (Finsupp.linearCombination L A f) = f y := by
      rw [linear_apply A f, map_sum, Finset.sum_eq_single y]
      · by_cases hyf : y ∈ f.support
        · rw [map_smul, he y (hf y hyf), if_pos rfl, smul_eq_mul, mul_one]
        · simp [Finsupp.notMem_support_iff.mp hyf]
      · intro u hu huy
        rw [map_smul, he u (hf u hu), if_neg huy, smul_zero]
      · intro hyf
        simp [Finsupp.notMem_support_iff.mp hyf]
    have hh := congrArg B (hright x hx)
    rw [hK _ (fun u hu => hdom x u hx (Finsupp.mem_support_iff.mp hu))] at hh
    have hentry : K x y = R x := by simpa [B] using hh
    rw [hentry]
    exact row_min hc b x n hn
  · have hz : K x y = 0 := by
      by_contra hne
      exact hy (hdom x y hx hne)
    simp [hz]

end OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1

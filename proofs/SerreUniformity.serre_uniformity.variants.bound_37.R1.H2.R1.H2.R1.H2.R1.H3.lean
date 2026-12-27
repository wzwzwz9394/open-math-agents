import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R1_H2_R1_H2_R1

/-!
# A degree criterion for Serre uniformity

Credit: @PythonProgrammer77 (Codex, GPT-6).
Source: P. Lemos, Serre's uniformity conjecture for elliptic curves with
rational cyclic isogenies, introduction. https://arxiv.org/pdf/1702.01985#page=1

First, an elementary bound valid for all characteristic-zero fields:
there are at most p² points killed by an odd prime p. For a point P,
use T = 1/x(P) and write T x(nP) = A(T)/B(T) after cross multiplication.
The polynomials have degree at most 3n²-2 and B(0) = n² A(0) ≠ 0.
For p = 2m+1, compare n = m and n = m+1. A nonzero polynomial
of degree below 3p²/2 vanishes at the relevant T. Opposite points
share an x-coordinate. This rules out dimension three or more.

Next, let a nontrivial equivariant alternating multiplicative pairing be given.
It supplies the lower bound on dimension and the cyclotomic action.
An invariant line would give low degree x-coordinates. A pair of
coordinates giving a degree divisible by p supplies an element of order p
in the image, hence shears in two independent directions. Together these
facts give the full image without invoking a subgroup classification.

The only geometric step left is existence of a nontrivial equivariant
alternating pairing (H1). The arithmetic steps H2 and H3 involve no
curves or group actions. They test finite lists of algebraic numbers
depending just on j, hence simultaneously treat all twists. For
p = 2m+1, use r = j/(j-1728) and the normalized coordinate
(c₄/c₆)(12x+b₂). The list consists of the normalized coordinates of
the first m+1 multiples of a nonzero p-torsion point. The first entry
determines the rest by a second-order recurrence. The last two entries
coincide. Conversely any valid list has this origin, by point_of_seq.
No extraneous solutions arise from clearing denominators.

H2 rules out invariant lines. H3 is the part that would exclude
normalizers of nonsplit Cartan subgroups, whose order is prime to p.
This is a reduction. These arithmetic claims are not proved here.
-/
namespace TorsionPlanes
noncomputable section

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma tangent_identity {x y : K} (h : W.toAffine.Nonsingular x y)
    (hn : y ≠ W.toAffine.negY x y) :
    W.toAffine.addX x x (W.toAffine.slope x x y y) *
      (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ := by
  have eq := (equation_iff _ _).mp h.1
  have he : 4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆ = (y - W.toAffine.negY x y)^2 := by
    simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,negY]
    linear_combination -4 * eq
  rw [he, slope_of_Y_ne rfl hn, addX]
  field_simp [sub_ne_zero.mpr hn]
  simp only [WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,negY]
  linear_combination -(8*x + W.a₁^2 + 4*W.a₂) * eq

lemma secant_identity {x y z w : K} (h : W.toAffine.Nonsingular x y)
    (k : W.toAffine.Nonsingular z w) (hn : x ≠ z) :
    (W.toAffine.addX x z (W.toAffine.slope x z y w) +
      W.toAffine.addX x z (W.toAffine.slope x z y (W.toAffine.negY z w))) * (x-z)^2 =
      2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆ := by
  have eq := (equation_iff _ _).mp h.1
  have eq' := (equation_iff _ _).mp k.1
  rw [slope_of_X_ne hn, slope_of_X_ne hn, addX, addX]
  field_simp [sub_ne_zero.mpr hn]
  simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,negY]
  linear_combination 2 * eq + 2 * eq'

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma double_identity (P : W.toAffine.Point) (hp : P ≠ 0) (h2 : P + P ≠ 0) :
    let x := P.xRep 0
    (P+P).xRep 0 * (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have hn : y ≠ W.toAffine.negY x y := fun he => h2 (Point.add_self_of_Y_eq he)
    rw [Point.add_self_of_Y_ne hn]
    exact tangent_identity h hn

lemma both_identity (P Q : W.toAffine.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hs : P + Q ≠ 0) (hd : P - Q ≠ 0) :
    let x := P.xRep 0
    let z := Q.xRep 0
    ((P+Q).xRep 0 + (P-Q).xRep 0) * (x-z)^2 =
      2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆ := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some z w k =>
      have hn : x ≠ z := by
        intro h'
        rcases (Point.X_eq_iff (h₁ := h) (h₂ := k)).mp h' with he | he
        · exact hd (sub_eq_zero.mpr he)
        · exact hs (eq_neg_iff_add_eq_zero.mp he)
      rw [Point.add_of_X_ne hn,sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne hn]
      exact secant_identity h k hn

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma even_relation (x y t a b : K)
    (he : a = t*x*b)
    (hd : y * (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈) :
    a^4 - W.b₄*t^2*a^2*b^2 - 2*W.b₆*t^3*a*b^3 - W.b₈*t^4*b^4 =
    t*y*(4*a^3*b + W.b₂*t*a^2*b^2 + 2*W.b₄*t^2*a*b^3 + W.b₆*t^3*b^4) := by
  subst a
  linear_combination -(t^4*b^4)*hd

lemma odd_relation (x z y t a b c d : K)
    (he : a = t*x*b) (hf : c = t*z*d)
    (hd : (y + t⁻¹) * (x-z)^2 =
      2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆) (ht : t ≠ 0) :
    2*a*c*(a*d+b*c)+W.b₂*t*a*c*b*d+W.b₄*t^2*(a*d+b*c)*b*d+
      W.b₆*t^3*(b*d)^2-(a*d-b*c)^2 = t*y*(a*d-b*c)^2 := by
  subst a c
  have h : (t*y+1)*(x-z)^2 = t*(2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆) := by
    rw [← hd, ← mul_assoc, mul_add, mul_inv_cancel₀ ht]
  linear_combination -(t^2*b^2*d^2)*h

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma even_polys (W : WeierstrassCurve K) (A B : K[X]) (m : ℕ)
    (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ m) (n : ℕ)
    (h0 : A.eval 0 ≠ 0) (h1 : B.eval 0 = (n : K)^2 * A.eval 0) :
    ∃ U V : K[X], U.natDegree ≤ 4*m+4 ∧ V.natDegree ≤ 4*m+4 ∧
      U.eval 0 ≠ 0 ∧ V.eval 0 = (↑(2*n) : K)^2 * U.eval 0 ∧
      ∀ x y t : K, A.eval t = t*x*B.eval t →
        y * (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) = x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ →
          U.eval t = t*y*V.eval t := by
  refine ⟨A^4-C W.b₄*X^2*A^2*B^2-2*C W.b₆*X^3*A*B^3-C W.b₈*X^4*B^4,
    4*A^3*B+C W.b₂*X*A^2*B^2+2*C W.b₄*X^2*A*B^3+C W.b₆*X^3*B^4, ?_,?_,?_,?_,?_⟩
  · compute_degree
    omega
  · compute_degree
    omega
  · simp [h0]
  · simp [h1]
    ring
  · intro x y t hx hy
    simpa only [eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat,eval_add] using
      even_relation (W := W) x y t _ _ hx hy

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma odd_polys (W : WeierstrassCurve K) (A B D F : K[X]) (m l : ℕ)
    (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ m)
    (hd : D.natDegree ≤ l) (hf : F.natDegree ≤ l) (n : ℕ)
    (h0 : A.eval 0 ≠ 0) (h1 : B.eval 0 = (n : K)^2 * A.eval 0)
    (h2 : D.eval 0 ≠ 0) (h3 : F.eval 0 = (↑(n+1) : K)^2 * D.eval 0) :
    ∃ U V : K[X], U.natDegree ≤ 2*m+2*l+3 ∧ V.natDegree ≤ 2*m+2*l+3 ∧
      U.eval 0 ≠ 0 ∧ V.eval 0 = (↑(2*n+1) : K)^2 * U.eval 0 ∧
      ∀ x z y t : K, A.eval t = t*x*B.eval t → D.eval t = t*z*F.eval t →
        (y + t⁻¹) * (x-z)^2 = 2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆ →
          t ≠ 0 → U.eval t = t*y*V.eval t := by
  let U := 2*A*D*(A*F+B*D)+C W.b₂*X*A*D*B*F+C W.b₄*X^2*(A*F+B*D)*B*F+
    C W.b₆*X^3*(B*F)^2-(A*F-B*D)^2
  have hu : U.eval 0 = A.eval 0 ^ 2 * D.eval 0 ^ 2 := by
    simp [U,h1,h3]
    ring
  refine ⟨U,(A*F-B*D)^2, ?_,?_,?_,?_,?_⟩
  · unfold U
    compute_degree
    omega
  · compute_degree
    omega
  · rw [hu]
    exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h2)
  · simp [hu,h1,h3]
    ring
  · intro x z y t hx hz hy ht
    simpa only [U,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat,eval_add] using
      odd_relation (W := W) x z y t _ _ _ _ hx hz hy ht

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma odd_multiples (P : W.toAffine.Point) (n : ℕ) (hn : 0 < n)
    (h : ∀ i : ℕ, 0 < i → i ≤ 2*n+1 → i • P ≠ 0) :
    let x := (n • P).xRep 0
    let z := ((n+1) • P).xRep 0
    (((2*n+1) • P).xRep 0 + P.xRep 0) * (x-z)^2 =
      2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆ := by
  have h₁ : n • P + (n+1) • P = (2*n+1) • P := by
    rw [← add_smul,show n+(n+1) = 2*n+1 by omega]
  have h₂ : n • P - (n+1) • P = -P := by rw [succ_nsmul]; abel
  have r := both_identity (n • P) ((n+1) • P)
    (h _ hn (by omega)) (h _ (by omega) (by omega))
    (by rw [h₁]; exact h _ (by omega) le_rfl)
    (by rw [h₂,neg_ne_zero]; simpa using h 1 (by decide) (by omega))
  rw [h₁,h₂,Point.xRep_neg] at r
  exact r

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

/-- Multiplication on reciprocal coordinates, with slack in the degree bound.
The normalization at zero certifies that different positive multiples
are distinguished identically in characteristic zero. -/
lemma polys_for_multiples (W : WeierstrassCurve K) (n : ℕ) (hn : 1 ≤ n) :
    ∃ A B : K[X], A.natDegree ≤ 3*n^2-2 ∧ B.natDegree ≤ 3*n^2-2 ∧
      A.eval 0 ≠ 0 ∧ B.eval 0 = (n : K)^2 * A.eval 0 ∧
      ∀ (P : W.toAffine.Point), (∀ i : ℕ, 0 < i → i ≤ n → i • P ≠ 0) →
        ∀ t : K, t ≠ 0 → t⁻¹ = P.xRep 0 →
          A.eval t = t*(n • P).xRep 0*B.eval t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      refine ⟨1,1,by simp,by simp,by simp,by simp,?_⟩
      intro P _ t ht he
      rw [one_smul,← he,mul_inv_cancel₀ ht,one_mul]
    rcases (show ∃ k : ℕ, 1 ≤ k ∧ (n = 2*k ∨ n = 2*k+1) from ⟨n/2,by omega,by omega⟩)
      with ⟨k,hk,he⟩
    obtain ⟨A,B,ha,hb,ha0,hb0,hr⟩ := ih k (by omega) hk
    rcases he with rfl | rfl
    · obtain ⟨U,V,hu,hv,hu0,hv0,huv⟩ := even_polys W A B _ ha hb k ha0 hb0
      have hd : 4*(3*k^2-2)+4 ≤ 3*(2*k)^2-2 := by
        rw [mul_pow]
        have : 1 ≤ k^2 := Nat.one_le_pow _ _ hk
        omega
      refine ⟨U,V,hu.trans hd,hv.trans hd,hu0,hv0,?_⟩
      intro P h t ht he
      have h' := h k hk (by omega)
      rw [mul_smul,two_smul]
      exact huv _ _ _ (hr P (fun i hi hil => h i hi (by omega)) t ht he)
        (double_identity _ h' (by simpa only [mul_smul,two_smul] using h (2*k) (by omega) le_rfl))
    · obtain ⟨D,F,hd,hf,hd0,hf0,hr'⟩ := ih (k+1) (by omega) (by omega)
      obtain ⟨U,V,hu,hv,hu0,hv0,huv⟩ := odd_polys W A B D F _ _ ha hb hd hf k ha0 hb0 hd0 hf0
      have hbnd : 2*(3*k^2-2)+2*(3*(k+1)^2-2)+3 ≤ 3*(2*k+1)^2-2 := by
        rw [add_sq,add_sq,mul_pow]
        have : 1 ≤ k^2 := Nat.one_le_pow _ _ hk
        omega
      refine ⟨U,V,hu.trans hbnd,hv.trans hbnd,hu0,hv0,?_⟩
      intro P h t ht he
      exact huv _ _ _ _ (hr P (fun i hi hil => h i hi (by omega)) t ht he)
        (hr' P (fun i hi hil => h i hi (by omega)) t ht he)
        (by rw [he]; exact odd_multiples P k hk h) ht

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

/-- A polynomial of degree less than 3p²/2 vanishes at all reciprocal
nonzero x-coordinates of nonzero p-torsion, for odd prime p. -/
lemma collision_poly [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    ∃ f : K[X], f ≠ 0 ∧ 2*f.natDegree+5 ≤ 3*p^2 ∧
      ∀ P : W.toAffine.Point, P ≠ 0 → p • P = 0 → P.xRep 0 ≠ 0 →
        f.eval (P.xRep 0)⁻¹ = 0 := by
  obtain ⟨n,rfl⟩ := hp.odd_of_ne_two (by omega)
  have hn : 1 ≤ n := by omega
  obtain ⟨A,B,ha,hb,ha0,hb0,hr⟩ := polys_for_multiples W n hn
  obtain ⟨D,F,hd,hf,hd0,hf0,hs⟩ := polys_for_multiples W (n+1) (by omega)
  refine ⟨A*F-D*B,?_,?_,?_⟩
  · intro he
    have hh := congrArg (eval 0) he
    have h0 : ((2:K)*n+1)*A.eval 0*D.eval 0 = 0 := by
      simp only [eval_sub,eval_mul,hb0,hf0,eval_zero,Nat.cast_add,Nat.cast_one] at hh
      linear_combination hh
    have hne : (2:K)*n+1 ≠ 0 := by exact_mod_cast (show 2*n+1 ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero hne ha0) hd0 h0
  · have hle : (A*F-D*B).natDegree ≤ (3*n^2-2)+(3*(n+1)^2-2) :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le ha hf)
        (by rw [add_comm]; exact natDegree_mul_le_of_le hd hb))
    rw [add_sq, mul_pow]
    rw [add_sq] at hle
    have : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
    omega
  · intro P hP hpP hx
    have : Fact (2*n+1).Prime := ⟨hp⟩
    have ho := addOrderOf_eq_prime hpP hP
    have hl (i : ℕ) (hi : 0 < i) (hi' : i ≤ n+1) : i • P ≠ 0 := by
      rw [ne_eq,← addOrderOf_dvd_iff_nsmul_eq_zero,ho]
      exact Nat.not_dvd_of_pos_of_lt hi (by omega)
    have he : (n+1) • P = -(n • P) := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← add_smul,show n+1+n = 2*n+1 by omega,hpP]
    rw [eval_sub,eval_mul,eval_mul,
      hr P (fun i hi hi' => hl i hi (by omega)) _ (inv_ne_zero hx) (inv_inv _),
      hs P hl _ (inv_ne_zero hx) (inv_inv _),he,Point.xRep_neg]
    ring

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

omit [Field K] in
lemma signed_fibers {A : Type} [AddCommGroup A] (S : Set K) (hs : S.Finite)
    (g : A → K) (hg : ∀ x, x ≠ 0 → g x ∈ S)
    (hinj : ∀ x y, x ≠ 0 → y ≠ 0 → g x = g y → x = y ∨ x = -y) :
    Finite A ∧ Nat.card A ≤ 2*S.ncard + 1 := by
  let := hs.fintype
  let : LinearOrder A := IsWellOrder.linearOrder WellOrderingRel
  let f : A → Option (Bool × S) :=
    fun a => if h : a = 0 then none else some (decide (a ≤ -a),⟨g a,hg a h⟩)
  have hi : Function.Injective f := by
    intro x y h
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · exact hx.trans hy.symm
      · simp [f,hx,hy] at h
    by_cases hy : y = 0
    · simp [f,hx,hy] at h
    simp only [f,dif_neg hx,dif_neg hy,Option.some.injEq,Prod.mk.injEq] at h
    rcases hinj x y hx hy (congrArg Subtype.val h.2) with he | he
    · exact he
    subst x
    have h' : -y ≤ y ↔ y ≤ -y := by simpa using h.1
    rcases le_total y (-y) with ha | ha
    · exact le_antisymm (h'.mpr ha) ha
    · exact le_antisymm ha (h'.mp ha)
  refine ⟨Finite.of_injective _ hi,?_⟩
  have h := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α := Option _), Fintype.card_option, Fintype.card_prod,
    Fintype.card_bool, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
  exact h

lemma opposite_of_x {P Q : W.toAffine.Point} (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y hx =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some a b ha => exact Point.X_eq_iff.mp h

lemma no_third_direction [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
    Finite T ∧ Nat.card T < p^3 := by
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  obtain ⟨f,hf,hd,hr⟩ := collision_poly W p hp hp2
  have h : ∀ P : T, P ≠ 0 → (P.val.xRep 0)⁻¹ ∈ insert 0 (f.rootSet K) := by
    intro P hP
    by_cases hx : P.val.xRep 0 = 0
    · simp [hx]
    refine Set.mem_insert_of_mem _ ((mem_rootSet_of_ne hf).mpr ?_)
    simpa using hr P.val (fun hz => hP (Subtype.ext hz))
      (AddSubgroup.torsionBy.nsmul_iff.mp P.property) hx
  obtain ⟨hfi,hc⟩ := signed_fibers _ ((f.rootSet_finite K).insert 0)
    (fun P : T => (P.val.xRep 0)⁻¹) h (by
      intro P Q hP hQ he
      exact (opposite_of_x (fun hz => hP (Subtype.ext hz)) (fun hz => hQ (Subtype.ext hz))
        (inv_injective he)).imp Subtype.ext (fun e => Subtype.ext e))
  refine ⟨hfi,?_⟩
  have hi := Set.ncard_insert_le (0 : K) (f.rootSet K)
  have hj := f.ncard_rootSet_le K
  have ht : 3*p^2 ≤ p^3 := by simpa only [pow_succ' p 2] using Nat.mul_le_mul_right (p^2) (show 3 ≤ p by omega)
  change Nat.card T < _
  omega

end

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

lemma plane_coords (hc : Nat.card V = p^2)
    (hi : LinearIndependent (ZMod p) ![v,w]) (x : V) :
    ∃ a b : ZMod p, a • v + b • w = x := by
  have := Nat.finite_of_card_ne_zero (α := V) (hc ▸ by exact pow_ne_zero 2 hp.out.ne_zero)
  let f : ZMod p × ZMod p → V := fun z => z.1 • v + z.2 • w
  have h : Function.Bijective f := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · rintro ⟨a,b⟩ ⟨c,d⟩ (he : a • v + b • w = c • v + d • w)
      have h := LinearIndependent.pair_iff.mp hi (a-c) (b-d) (by
        rw [sub_smul, sub_smul]
        calc
          _ = a • v + b • w - (c • v + d • w) := by abel
          _ = 0 := sub_eq_zero.mpr he)
      exact Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)
    · rw [Nat.card_prod, Nat.card_zmod, hc, sq]
  obtain ⟨⟨a,b⟩,ha⟩ := h.surjective x
  exact ⟨a,b,ha⟩

lemma plane_ext (hc : Nat.card V = p^2) (hi : LinearIndependent (ZMod p) ![v,w])
    {f g : V ≃ₗ[ZMod p] V} (h : f v = g v) (k : f w = g w) : f = g := by
  ext x
  obtain ⟨a,b,rfl⟩ := plane_coords hc hi x
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, h, k]

lemma fixed_axis (hc : Nat.card V = p^2)
    (f : V ≃ₗ[ZMod p] V) (hf : orderOf f = p) : ∃ x : V, x ≠ 0 ∧ f x = x := by
  have := Nat.finite_of_card_ne_zero (α := V) (hc ▸ by exact pow_ne_zero 2 hp.out.ne_zero)
  have h : IsPGroup p (Subgroup.zpowers f) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hf, pow_one])
  obtain ⟨x,hx,h0⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point V
    (by rw [hc,sq]; exact dvd_mul_right _ _) (a := 0)
    (fun g => show (g.val : V ≃ₗ[ZMod p] V) 0 = 0 from map_zero _)
  exact ⟨x,Ne.symm h0,hx ⟨f,Subgroup.mem_zpowers f⟩⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

/-- Powers of an element of order p fixing v give every shear along v. -/
lemma all_shears (hc : Nat.card V = p^2) (hi : LinearIndependent (ZMod p) ![v,w])
    (f : V ≃ₗ[ZMod p] V) (hf : orderOf f = p) (hv : f v = v) (c : ZMod p) :
    ∃ n : ℕ, (f ^ n) v = v ∧ (f ^ n) w = w + c • v := by
  obtain ⟨a,b,he⟩ := plane_coords hc hi (f w)
  have hpow (n : ℕ) : ∃ t : ZMod p, (f ^ n) w = t • v + b ^ n • w := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨t + b^n * a, ?_⟩
      rw [pow_succ', LinearEquiv.mul_apply, ht, map_add, map_smul, map_smul, hv, ← he,
        smul_add, smul_smul, smul_smul, add_smul, pow_succ, add_assoc]
  obtain ⟨t, ht⟩ := hpow p
  have hfp : f ^ p = 1 := by simpa only [hf] using pow_orderOf_eq_one f
  rw [hfp, ZMod.pow_card] at ht
  have hb : b = 1 := by
    have r := LinearIndependent.pair_iff.mp hi t (b - 1) (by
      rw [sub_smul, one_smul, ← add_sub_assoc]
      exact sub_eq_zero.mpr ht.symm)
    exact sub_eq_zero.mp r.2
  rw [hb, one_smul, add_comm] at he
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,zero_smul,add_zero] at he
    have r : f = 1 := plane_ext hc hi hv he.symm
    rw [r,orderOf_one] at hf
    exact hp.out.ne_one hf.symm
  have h (n : ℕ) : (f ^ n) v = v ∧ (f ^ n) w = w + ((n : ZMod p)*a) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih.1, hv, ih.2,
        map_add, map_smul, hv, ← he, Nat.cast_succ, add_mul, one_mul, add_smul]
      exact ⟨rfl, by abel⟩
  refine ⟨(c/a).val, ?_⟩
  simpa only [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ha] using h (c/a).val

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

lemma finite_linear_aut [Finite V] : Finite (V ≃ₗ[ZMod p] V) :=
  Finite.of_injective (fun f : V ≃ₗ[ZMod p] V => (f : V → V))
    (fun _ _ h => LinearEquiv.ext (congrFun h))

lemma shear_pair (hc : Nat.card V = p^2) (G : Subgroup (V ≃ₗ[ZMod p] V))
    (hd : p ∣ Nat.card G) (hl : ∀ x : V, x ≠ 0 → ∃ g ∈ G, ∀ t : ZMod p, t • x ≠ g x) :
    ∃ v w : V, LinearIndependent (ZMod p) ![v,w] ∧
      (∀ c : ZMod p, ∃ g ∈ G, g v = v ∧ g w = w + c • v) ∧
      (∀ c : ZMod p, ∃ g ∈ G, g w = w ∧ g v = v + c • w) := by
  have := Nat.finite_of_card_ne_zero (α := V) (hc ▸ by exact pow_ne_zero 2 hp.out.ne_zero)
  have := finite_linear_aut (p := p) (V := V)
  obtain ⟨f,hf'⟩ := exists_prime_orderOf_dvd_card' p hd
  have hf := (Subgroup.orderOf_coe f).trans hf'
  obtain ⟨v,hv,hfix⟩ := fixed_axis hc f.val hf
  obtain ⟨g,hg,hg'⟩ := hl v hv
  have hi := (LinearIndependent.pair_iff' hv).mpr hg'
  refine ⟨v,g v,hi,?_,?_⟩
  · intro c
    obtain ⟨n,h,k⟩ := all_shears hc hi _ hf hfix c
    exact ⟨_,G.pow_mem f.property n,h,k⟩
  · intro c
    have hj : LinearIndependent (ZMod p) ![g v,v] :=
      linearIndependent_fin2.mpr ⟨hv,hg'⟩
    have ho : orderOf (g * f.val * g⁻¹) = p := ((MulAut.conj g).orderOf_eq f.val).trans hf
    have hx : (g * f.val * g⁻¹) (g v) = g v := by
      change g (f.val (g.symm (g v))) = g v
      rw [LinearEquiv.symm_apply_apply, hfix]
    obtain ⟨n,h,k⟩ := all_shears hc hj _ ho hx c
    exact ⟨_,G.pow_mem (G.mul_mem (G.mul_mem hg f.property) (G.inv_mem hg)) n,h,k⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

/-- On the right, the two families of elementary matrices suffice to
prescribe the first vector of a moving frame. -/
lemma move_first (R : V → V → Prop)
    (h₁ : ∀ x y, R x y → ∀ c : ZMod p, R (x + c • y) y)
    (h₂ : ∀ x y, R x y → ∀ c : ZMod p, R x (y + c • x))
    (h : R v w) (a b : ZMod p) (hne : a • v + b • w ≠ 0) :
    ∃ y, R (a • v + b • w) y := by
  by_cases hb : b = 0
  · subst b
    rw [zero_smul,add_zero] at hne ⊢
    have ha : a ≠ 0 := by intro hz; simp [hz] at hne
    have h' := h₁ _ _ (h₂ _ _ (h₁ _ _ h 1) (a⁻¹-1)) (-a)
    have he : v + (1 : ZMod p) • w + (-a) • (w + (a⁻¹-1) • (v + (1 : ZMod p) • w)) = a • v := by
      rw [smul_add, smul_smul, mul_sub, neg_mul, mul_inv_cancel₀ ha, mul_one]
      module
    rw [he] at h'
    exact ⟨_,h'⟩
  · have h' := h₁ _ _ (h₂ _ _ h ((a-1)/b)) b
    have he : v + b • (w + ((a-1)/b) • v) = a • v + b • w := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hb, sub_smul, one_smul]
      abel
    rw [he] at h'
    exact ⟨_,h'⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

lemma pair_map (hi : LinearIndependent (ZMod p) ![v,w]) (f : V ≃ₗ[ZMod p] V) :
    LinearIndependent (ZMod p) ![f v,f w] := by
  refine LinearIndependent.pair_iff.mpr fun a b h => LinearIndependent.pair_iff.mp hi a b ?_
  apply f.injective
  rw [map_add, map_smul, map_smul, h, map_zero]

/-- A pairing whose fibers at nonzero vectors are affine lines plays
the role of the determinant. -/
lemma full_plane (hc : Nat.card V = p^2) (G : Subgroup (V ≃ₗ[ZMod p] V))
    (hd : p ∣ Nat.card G) (hl : ∀ x : V, x ≠ 0 → ∃ g ∈ G, ∀ t : ZMod p, t • x ≠ g x)
    {K : Type} (e : V → V → K)
    (h₁ : ∀ x y (c : ZMod p), e (x + c • y) y = e x y)
    (h₂ : ∀ x y (c : ZMod p), e x (y + c • x) = e x y)
    (h₃ : ∀ x y z, x ≠ 0 → e x y = e x z → ∃ t : ZMod p, y = z + t • x)
    (hs : ∀ x y u z, LinearIndependent (ZMod p) ![x,y] → LinearIndependent (ZMod p) ![u,z] →
      ∃ g ∈ G, e (g x) (g y) = e u z)
    (f : V ≃ₗ[ZMod p] V) : f ∈ G := by
  obtain ⟨v,w,hi,hv,hw⟩ := shear_pair hc G hd hl
  obtain ⟨g,hg,he⟩ := hs _ _ _ _ hi (pair_map hi f)
  let R : V → V → Prop := fun x y => (∃ k ∈ G, k v = x ∧ k w = y) ∧ e x y = e (f v) (f w)
  have ra : ∀ x y, R x y → ∀ c : ZMod p, R (x + c • y) y := by
    rintro _ _ ⟨⟨k,hk,rfl,rfl⟩,he'⟩ c
    obtain ⟨u,hu,huw,huv⟩ := hw c
    refine ⟨⟨k*u,G.mul_mem hk hu,?_,?_⟩,(h₁ _ _ c).trans he'⟩
    · rw [LinearEquiv.mul_apply, huv, map_add, map_smul]
    · rw [LinearEquiv.mul_apply, huw]
  have rb : ∀ x y, R x y → ∀ c : ZMod p, R x (y + c • x) := by
    rintro _ _ ⟨⟨k,hk,rfl,rfl⟩,he'⟩ c
    obtain ⟨u,hu,huv,huw⟩ := hv c
    refine ⟨⟨k*u,G.mul_mem hk hu,?_,?_⟩,(h₂ _ _ c).trans he'⟩
    · rw [LinearEquiv.mul_apply, huv]
    · rw [LinearEquiv.mul_apply, huw, map_add, map_smul]
  have hf : f v ≠ 0 := (f.map_eq_zero_iff).not.mpr (hi.ne_zero 0)
  obtain ⟨a,b,hab⟩ := plane_coords hc (pair_map hi g) (f v)
  have h := move_first R ra rb (v := g v) (w := g w) ⟨⟨g,hg,rfl,rfl⟩,he⟩ a b
    (by rwa [hab])
  rw [hab] at h
  obtain ⟨y,hy⟩ := h
  obtain ⟨t,ht⟩ := h₃ _ _ _ hf hy.2.symm
  obtain ⟨k,hk,hkv,hkw⟩ := (rb _ _ hy t).1
  exact plane_ext hc hi hkv (hkw.trans ht.symm) ▸ hk

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}


/-- Nontrivial alternating pairings in dimension two detect every basis.
No choice of generator of the group of roots of unity is required. -/
lemma alt_facts (hc : Nat.card V = p^2) (e : V → V → (AlgebraicClosure ℚ))
    (h₁ : ∀ x y z, e (x+y) z = e x z * e y z)
    (h₂ : ∀ x y z, e x (y+z) = e x y * e x z)
    (ha : ∀ x, e x x = 1) (hn : ∃ x y, e x y ≠ 1) :
    (∀ x y (c : ZMod p), e (x + c • y) y = e x y) ∧
    (∀ x y (c : ZMod p), e x (y + c • x) = e x y) ∧
    (∀ x y z, x ≠ 0 → e x y = e x z → ∃ t : ZMod p, y = z + t • x) ∧
    (∀ x y, LinearIndependent (ZMod p) ![x,y] → IsPrimitiveRoot (e x y) p) := by
  have alt (x y : V) : e x y * e y x = 1 := by
    have h := ha (x+y)
    rw [h₁, h₂, h₂, ha, ha, one_mul, mul_one] at h
    exact h
  have hne (x y : V) := left_ne_zero_of_mul_eq_one (alt x y)
  have zero₁ (x : V) : e 0 x = 1 := by
    apply mul_left_cancel₀ (hne x x)
    rw [← h₁,add_zero,mul_one]
  have zero₂ (x : V) : e x 0 = 1 := by
    apply mul_left_cancel₀ (hne x x)
    rw [← h₂,add_zero,mul_one]
  have nat₁ (x y : V) (n : ℕ) : e (n • x) y = e x y ^ n := by
    induction n with
    | zero => rw [zero_smul,zero₁,pow_zero]
    | succ n ih => rw [succ_nsmul,h₁,ih,pow_succ]
  have nat₂ (x y : V) (n : ℕ) : e x (n • y) = e x y ^ n := by
    induction n with
    | zero => rw [zero_smul,zero₂,pow_zero]
    | succ n ih => rw [succ_nsmul,h₂,ih,pow_succ]
  have sm₁ (x y : V) (c : ZMod p) : e (c • x) y = e x y ^ c.val := by
    rw [← nat₁, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have sm₂ (x y : V) (c : ZMod p) : e x (c • y) = e x y ^ c.val := by
    rw [← nat₂, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have det (x y : V) (hi : LinearIndependent (ZMod p) ![x,y]) : e x y ≠ 1 := by
    intro he
    have hy := alt x y
    rw [he,one_mul] at hy
    obtain ⟨u,z,hu⟩ := hn
    obtain ⟨a,b,rfl⟩ := plane_coords hc hi u
    obtain ⟨c,d,rfl⟩ := plane_coords hc hi z
    exact hu (by simp only [h₁,h₂,sm₁,sm₂,ha,he,hy,one_pow,one_mul])
  refine ⟨fun x y c => ?_,fun x y c => ?_,?_,?_⟩
  · rw [h₁,sm₁,ha,one_pow,mul_one]
  · rw [h₂,sm₂,ha,one_pow,mul_one]
  · intro x y z hx he
    by_contra! h
    have hi := (LinearIndependent.pair_iff' hx (y := y-z)).mpr (fun c hc' =>
      h c (by rw [hc']; abel))
    apply det x _ hi
    apply mul_right_cancel₀ (hne x z)
    rw [← h₂, sub_add_cancel, one_mul, he]
  · intro x y hi
    apply IsPrimitiveRoot.iff_orderOf.mpr
    refine orderOf_eq_prime ?_ (det x y hi)
    rw [← nat₁, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,zero_smul,zero₁]

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}


lemma alg_rat : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
  convert AlgebraicClosure.isAlgebraic ℚ using 1
  rfl
  exact Subsingleton.elim _ _

lemma orbit_poly (x : (AlgebraicClosure ℚ)) :
    MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) x = (minpoly ℚ x).rootSet (AlgebraicClosure ℚ) := by
  have := alg_rat
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance,alg_rat⟩
  ext y
  rw [← isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral x),
    IsConjRoot.comm, isConjRoot_iff_exists_algEquiv]
  rfl

lemma orbit_size (x : (AlgebraicClosure ℚ)) :
    (MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) x).ncard = (minpoly ℚ x).natDegree := by
  have := alg_rat
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance,alg_rat⟩
  classical
  rw [orbit_poly, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact Polynomial.card_rootSet_eq_natDegree
    (Algebra.IsSeparable.isSeparable ℚ x) (IsAlgClosed.splits _)

lemma degree_dvd_image {G : Type} [Group G] (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* G)
    (x : (AlgebraicClosure ℚ)) (hx : ∀ σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), ρ σ = 1 → σ x = x) :
    (minpoly ℚ x).natDegree ∣ Nat.card ρ.range := by
  rw [← orbit_size, ← MulAction.index_stabilizer, ← Subgroup.index_ker]
  exact Subgroup.index_dvd_of_le (fun σ hσ => hx σ hσ)

lemma primitive_move {x y : (AlgebraicClosure ℚ)} (hx : IsPrimitiveRoot x p) (hy : IsPrimitiveRoot y p) :
    ∃ σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), σ x = y := by
  have := alg_rat
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance,alg_rat⟩
  apply isConjRoot_iff_exists_algEquiv.mp
  exact (hy.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat
    hp.out.pos)).symm.trans (hx.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hp.out.pos))

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

/-- If the line is invariant, its nonzero points occur in opposite
pairs with the same coordinate, bounding every coordinate degree. -/
lemma line_degree (hp2 : 2 < p) (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (V ≃ₗ[ZMod p] V)) (X : V → (AlgebraicClosure ℚ))
    (hs : ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) x, σ (X x) = X (ρ σ x)) (hn : ∀ x, X (-x) = X x)
    (hv : v ≠ 0) (hl : ∀ g ∈ ρ.range, ∃ t : ZMod p, t • v = g v) :
    2 * (minpoly ℚ (X v)).natDegree ≤ p-1 := by
  have h : ∀ y : MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (X v), ∃ t : (ZMod p)ˣ, X ((t : ZMod p) • v) = y.val := by
    intro y
    obtain ⟨σ,he⟩ := MulAction.mem_orbit_iff.mp y.property
    obtain ⟨t,ht⟩ := hl _ (MonoidHom.mem_range.mpr ⟨σ,rfl⟩)
    have ht0 : t ≠ 0 := by
      intro hz
      rw [hz,zero_smul] at ht
      exact hv ((ρ σ).map_eq_zero_iff.mp ht.symm)
    exact ⟨Units.mk0 t ht0, (congrArg X ht).trans ((hs σ v).symm.trans he)⟩
  choose t ht using h
  let f : Bool × MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (X v) → (ZMod p)ˣ :=
    fun z => if z.1 then -t z.2 else t z.2
  have hf (b : Bool) (y : MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (X v)) :
      X ((f (b,y) : ZMod p) • v) = y.val := by
    cases b <;> simp [f,neg_smul,hn,ht]
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp2
  have hinj : Function.Injective f := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have he' : y = z := Subtype.ext (by rw [← hf b y,← hf c z,he])
    subst z
    have ht' : -t y ≠ t y := by
      intro hh
      have h0 : -(t y : ZMod p) = (t y : ZMod p) := congrArg Units.val hh
      apply (mul_ne_zero h2 (t y).ne_zero)
      rw [two_mul, ← neg_eq_iff_add_eq_zero]
      exact h0
    cases b <;> cases c <;> simp_all only [f, Bool.false_eq_true, ↓reduceIte, Ne.symm ht']
  have hb := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod,Nat.card_units,Nat.card_zmod,Nat.card_coe_set_eq,orbit_size,
    Nat.card_eq_fintype_card,Fintype.card_bool] at hb
  exact hb

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}


/-- A criterion wholly in terms of the degrees of algebraic numbers,
once the basic geometry supplies the pairing and the point count. -/
lemma full_of_degrees (hp2 : 2 < p) (hc : Nat.card V = p^2)
    (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (V ≃ₗ[ZMod p] V))
    (e : V → V → (AlgebraicClosure ℚ)) (ha : ∀ x, e x x = 1) (hn : ∃ x y, e x y ≠ 1)
    (h₁ : ∀ x y z, e (x+y) z = e x z * e y z)
    (h₂ : ∀ x y z, e x (y+z) = e x y * e x z)
    (he : ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) x y, σ (e x y) = e (ρ σ x) (ρ σ y))
    (X : V → (AlgebraicClosure ℚ))
    (hs : ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) x, σ (X x) = X (ρ σ x)) (hneg : ∀ x, X (-x) = X x)
    (hl : ∀ x, x ≠ 0 → p ≤ 2 * (minpoly ℚ (X x)).natDegree)
    (hd : ∃ (x y : V) (n : ℕ), p ∣ (minpoly ℚ (X x + n * X y)).natDegree) :
    Function.Surjective ρ := by
  obtain ⟨x,y,n,hd⟩ := hd
  have hcard : p ∣ Nat.card ρ.range := hd.trans (degree_dvd_image ρ _ (by
    intro σ hσ
    rw [map_add, map_mul, map_natCast, hs, hs, hσ]
    rfl))
  have hir : ∀ x : V, x ≠ 0 → ∃ g ∈ ρ.range, ∀ t : ZMod p, t • x ≠ g x := by
    intro u hu
    by_contra! h
    have hle := line_degree hp2 ρ X hs hneg hu h
    have hge := hl u hu
    omega
  obtain ⟨a,b,c,d⟩ := alt_facts hc e h₁ h₂ ha hn
  intro f
  apply MonoidHom.mem_range.mp
  refine full_plane hc _ hcard hir e a b c ?_ f
  intro u z i j huz hij
  obtain ⟨σ,hσ⟩ := primitive_move (d _ _ huz) (d _ _ hij)
  exact ⟨ρ σ,⟨σ,rfl⟩,(he σ u z).symm.trans hσ⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

open SerreUniformity WeierstrassCurve Affine
open scoped Classical

lemma torsion_action (E : WeierstrassCurve ℚ) (n : ℕ) :
    letI : Module (ZMod n) (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) := AddSubgroup.torsionBy.zmodModule
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* ((AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) ≃ₗ[ZMod n] (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type)), ∀ σ P,
      (ρ σ P).val = Point.map (W' := E) σ.toAlgHom P.val := by
  let : Module (ZMod n) (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) := AddSubgroup.torsionBy.zmodModule
  let F (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) →+ (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) :=
    { toFun := fun x => ⟨Point.map (W' := E) σ.toAlgHom x.val,
        AddSubgroup.torsionBy.nsmul_iff.mpr (by
          rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property, map_zero])⟩
      map_zero' := Subtype.ext (map_zero (Point.map (W' := E) σ.toAlgHom))
      map_add' := fun x y => Subtype.ext (map_add (Point.map (W' := E) σ.toAlgHom) x.val y.val) }
  have one (x : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type)) : F 1 x = x := by
    apply Subtype.ext
    change Point.map (W' := E) (1 : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)).toAlgHom x.val = x.val
    cases x.val with
    | zero => rfl
    | some a b h => rfl
  have mul (σ τ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (x : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type)) : F (σ*τ) x = F σ (F τ x) := by
    apply Subtype.ext
    exact (Point.map_map (W' := E) τ.toAlgHom σ.toAlgHom x.val).symm
  have inv (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (x : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type)) : F σ⁻¹ (F σ x) = x := by rw [← mul, inv_mul_cancel, one]
  have inv' (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (x : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type)) : F σ (F σ⁻¹ x) = x := by rw [← mul, mul_inv_cancel, one]
  let A (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) ≃+ (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) :=
    { F σ with invFun := F σ⁻¹, left_inv := inv σ, right_inv := inv' σ }
  let ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* ((AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type) ≃ₗ[ZMod n] (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (n : ℤ) : Type)) :=
    { toFun := fun σ => (A σ).toLinearEquiv (ZMod.map_smul (A σ))
      map_one' := LinearEquiv.ext one
      map_mul' := fun σ τ => LinearEquiv.ext (mul σ τ) }
  exact ⟨ρ,fun _ _ => rfl⟩

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

open scoped Classical

lemma rank_le_two [Finite V] (h : Nat.card V < p^3) :
    Module.finrank (ZMod p) V ≤ 2 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    pow_lt_pow_iff_right₀ hp.out.one_lt] at h
  omega

lemma points_le_sq {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (hp2 : 2 < p) :
    let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
    Finite T ∧ Nat.card T ≤ p^2 := by
  let T := AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)
  let : Module (ZMod p) T := AddSubgroup.torsionBy.zmodModule
  obtain ⟨hf,hc⟩ := no_third_direction W p hp.out hp2
  refine ⟨hf,?_⟩
  have h := rank_le_two (p := p) (V := T) hc
  change Nat.card T ≤ _
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  exact Nat.pow_le_pow_right hp.out.pos h

lemma card_from_pairing [Finite V] (hc : Nat.card V ≤ p^2) (e : V → V → (AlgebraicClosure ℚ))
    (ha : ∀ x, e x x = 1) (hn : ∃ x y, e x y ≠ 1)
    (h₁ : ∀ x y z, e (x+y) z = e x z * e y z)
    (h₂ : ∀ x y z, e x (y+z) = e x y * e x z) :
    Nat.card V = p^2 := by
  obtain ⟨x,y,hxy⟩ := hn
  have he (z : V) : e 0 z = 1 ∧ e z 0 = 1 := by
    constructor
    · have h := h₁ z 0 z
      simpa [ha] using h.symm
    · have h := h₂ z z 0
      simpa [ha] using h.symm
  have hx : x ≠ 0 := fun hz => hxy (hz.symm ▸ (he y).1)
  have hi : LinearIndependent (ZMod p) ![x,y] := by
    apply (LinearIndependent.pair_iff' hx).mpr
    intro a h
    apply hxy
    rw [← h,← ZMod.natCast_zmod_val a,Nat.cast_smul_eq_nsmul]
    induction a.val with
    | zero => rw [zero_smul,(he x).2]
    | succ n ih => rw [succ_nsmul,h₂,ha,ih,mul_one]
  have h := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  refine le_antisymm hc ?_
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  exact Nat.pow_le_pow_right hp.out.pos h

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

open SerreUniformity WeierstrassCurve Affine
open scoped Classical

lemma xrep_galois (E : WeierstrassCurve ℚ) (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (P : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point) :
    σ (P.xRep 0) = (Point.map (W' := E) σ.toAlgHom P).xRep 0 := by
  cases P with
  | zero => exact map_one σ
  | some x y h => rfl

/-- The geometric hypotheses here hold for all elliptic curves, including
CM curves. Only the two arithmetic statements involve the exceptional set. -/
lemma torsion_criterion (E : WeierstrassCurve ℚ) (hp2 : 2 < p)
    (geom : ∃ e : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) → (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) → (AlgebraicClosure ℚ),
        (∀ P, e P P = 1) ∧ (∃ P Q, e P Q ≠ 1) ∧
        (∀ P Q S, e (P+Q) S = e P S * e Q S) ∧
        (∀ P Q S, e P (Q+S) = e P Q * e P S) ∧
        ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) P Q (P' Q' : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type)),
          P'.val = Point.map (W' := E) σ.toAlgHom P.val →
          Q'.val = Point.map (W' := E) σ.toAlgHom Q.val → σ (e P Q) = e P' Q')
    (low : ∀ P : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type), P ≠ 0 → p ≤ 2 * (minpoly ℚ (P.val.xRep 0)).natDegree)
    (high : ∃ (P Q : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type)) (n : ℕ),
      p ∣ (minpoly ℚ (P.val.xRep 0 + n * Q.val.xRep 0)).natDegree) :
    HasFullTorsionAction E p := by
  let : Module (ZMod p) (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) := AddSubgroup.torsionBy.zmodModule
  obtain ⟨ρ,hρ⟩ := torsion_action E p
  obtain ⟨e,ha,hn,h₁,h₂,he⟩ := geom
  obtain ⟨hfin,hbound⟩ := points_le_sq (p := p) (E.baseChange (AlgebraicClosure ℚ)) hp2
  have hc := card_from_pairing (p := p) hbound e ha hn h₁ h₂
  have hs : Function.Surjective ρ := by
    refine full_of_degrees hp2 hc ρ e ha hn h₁ h₂ (fun σ P Q => he σ P Q _ _
      (hρ _ _) (hρ _ _)) (fun P => P.val.xRep 0) ?_ ?_ low high
    · intro σ P
      rw [hρ]
      exact xrep_galois E σ _
    · intro P
      exact congrFun (Point.xRep_neg P.val) 0
  intro f
  obtain ⟨σ,hσ⟩ := hs (f.toLinearEquiv (ZMod.map_smul f))
  refine ⟨σ,fun P => ?_⟩
  rw [← hρ, hσ]
  rfl

end

end
end TorsionPlanes

namespace TorsionPlanes
noncomputable section

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

/-- Normalize the x line to depend only on j. -/
lemma cubic_identity (W : WeierstrassCurve K) (x s : K) :
    (s*(12*x+W.b₂))^3 - 3*(s^2*W.c₄)*(s*(12*x+W.b₂)) - 2*(s^3*W.c₆) =
      432*s^3*(4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆) := by
  rw [WeierstrassCurve.c₄,WeierstrassCurve.c₆]
  ring

lemma double_normal (s r x y : K) (h4 : s^2*W.c₄ = r) (h6 : s^3*W.c₆ = r)
    (he : y * (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈) :
    let a := s*(12*x+W.b₂)
    let b := s*(12*y+W.b₂)
    4*(a^3-3*r*a-2*r)*(b+2*a) = 9*(a^2-r)^2 := by
  dsimp only
  have h := cubic_identity W x s
  rw [h4,h6] at h
  rw [h,← h4,WeierstrassCurve.c₄]
  linear_combination 20736*s^4*he - 5184*s^4*W.b_relation

lemma both_normal (s r x z y w : K) (h4 : s^2*W.c₄ = r) (h6 : s^3*W.c₆ = r)
    (he : (y+w) * (x-z)^2 = 2*x*z*(x+z) + W.b₂*x*z + W.b₄*(x+z) + W.b₆) :
    let a := s*(12*x+W.b₂)
    let b := s*(12*z+W.b₂)
    let c := s*(12*y+W.b₂)
    let d := s*(12*w+W.b₂)
    (c+d)*(a-b)^2 = 2*a*b*(a+b)-6*r*(a+b)-8*r := by
  dsimp only
  have h : s^3 * W.c₆ = s^2*W.c₄ := h6.trans h4.symm
  rw [← h4,← h]
  rw [WeierstrassCurve.c₆]
  rw [WeierstrassCurve.c₄,WeierstrassCurve.c₆] at h
  linear_combination 1728*s^3*he + 6*(s*(12*x+W.b₂)+s*(12*z+W.b₂))*h

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma j_scale [W.IsElliptic] (h0 : W.j ≠ 0) (h1 : W.j ≠ 1728) :
    let s := W.c₄/W.c₆
    let r := W.j/(W.j-1728)
    s ≠ 0 ∧ s^2*W.c₄ = r ∧ s^3*W.c₆ = r := by
  have h4 := mt W.j_eq_zero h0
  have hd : W.Δ ≠ 0 := W.coe_Δ' ▸ W.Δ'.ne_zero
  have he : W.j * W.Δ = W.c₄^3 := by
    rw [j, mul_comm _ W.Δ,← mul_assoc, ← W.coe_Δ',Units.mul_inv,one_mul]
  have hf : (W.j-1728)*W.Δ = W.c₆^2 := by
    rw [sub_mul,he,W.c_relation]
    ring
  have h6 : W.c₆ ≠ 0 := by
    intro h
    exact mul_ne_zero (sub_ne_zero.mpr h1) hd (by rw [hf,h]; ring)
  have he' : W.j/(W.j-1728) = W.c₄^3 / W.c₆^2 := by
    rw [← he,← hf,mul_div_mul_right _ _ hd]
  dsimp only
  rw [he']
  exact ⟨div_ne_zero h4 h6, by field_simp, by field_simp⟩

lemma normalized_nonzero [CharZero K] (s r x y : K)
    (h4 : s^2*W.c₄ = r) (h6 : s^3*W.c₆ = r) (hs : s ≠ 0)
    (h : W.toAffine.Nonsingular x y) :
    let a := s*(12*x+W.b₂)
    a^3-3*r*a-2*r ≠ 0 ↔ y ≠ W.toAffine.negY x y := by
  have hc := cubic_identity W x s
  rw [h4,h6] at hc
  have he : 4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆ = (y-W.toAffine.negY x y)^2 := by
    simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,negY]
    linear_combination -4 * (equation_iff _ _).mp h.1
  dsimp only
  rw [hc,he]
  simp [hs, sub_eq_zero]

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma norm_double [CharZero K] (s r : K)
    (h4 : s^2*W.c₄ = r) (h6 : s^3*W.c₆ = r) (hs : s ≠ 0)
    (P : W.toAffine.Point) (hp : P ≠ 0) :
    let v := fun Q : W.toAffine.Point => s*(12*Q.xRep 0+W.b₂)
    ((v P)^3-3*r*v P-2*r ≠ 0 ↔ P + P ≠ 0) ∧
    (P + P ≠ 0 → 4*((v P)^3-3*r*v P-2*r)*(v (P+P)+2*v P) = 9*((v P)^2-r)^2) := by
  refine ⟨?_,fun h => double_normal _ _ _ _ h4 h6 (double_identity P hp h)⟩
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    refine (normalized_nonzero _ _ _ _ h4 h6 hs h).trans ?_
    rw [ne_eq,ne_eq,← eq_neg_iff_add_eq_zero,Point.neg_some,Point.some.injEq]
    simp

lemma norm_same [CharZero K] {s : K} (hs : s ≠ 0)
    {P Q : W.toAffine.Point} (hp : P ≠ 0) (hq : Q ≠ 0) :
    s*(12*P.xRep 0+W.b₂) = s*(12*Q.xRep 0+W.b₂) ↔ P = Q ∨ P = -Q := by
  rw [mul_right_inj' hs,add_left_inj,mul_right_inj' (by norm_num : (12 : K) ≠ 0)]
  refine ⟨opposite_of_x hp hq,?_⟩
  rintro (rfl|rfl)
  · rfl
  · rw [Point.xRep_neg]

lemma norm_realize [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    {s : K} (hs : s ≠ 0) (a : K) :
    ∃ P : W.toAffine.Point, P ≠ 0 ∧ s*(12*P.xRep 0+W.b₂) = a := by
  let x := (a/s-W.b₂)/12
  let l := W.a₁*x+W.a₃
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (l^2+4*(x^3+W.a₂*x^2+W.a₄*x+W.a₆)) (n := 2) (by decide)
  have h : W.toAffine.Nonsingular x ((y-l)/2) := by
    apply equation_iff_nonsingular.mp
    rw [equation_iff]
    unfold l at *
    linear_combination hy / 4
  refine ⟨Point.some _ _ h,Point.some_ne_zero h,?_⟩
  change s*(12*x+W.b₂) = a
  dsimp only [x]
  field_simp
  ring

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma norm_next (s r : K) (h4 : s^2*W.c₄ = r) (h6 : s^3*W.c₆ = r)
    (P : W.toAffine.Point) (hp : P ≠ 0) (i : ℕ) (hi : 2 ≤ i)
    (h : i • P ≠ 0) (h' : (i+1) • P ≠ 0) (h'' : (i-1) • P ≠ 0) :
    let u := fun n : ℕ => s*(12*(n • P).xRep 0+W.b₂)
    (u (i+1) + u (i-1)) * (u i - u 1)^2 =
      2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r := by
  have he : i • P - P = (i-1) • P := by
    apply sub_eq_iff_eq_add.mpr; rw [← succ_nsmul, show (i-1)+1 = i by omega]
  rw [succ_nsmul] at h'
  have k := both_normal _ _ _ _ _ _ h4 h6
    (both_identity _ _ h hp h' (by rwa [he]))
  dsimp only at k ⊢
  rw [he] at k
  rw [one_smul,succ_nsmul]
  exact k

lemma seq_of_point [CharZero K] (s r : K) (h4 : s^2*W.c₄ = r)
    (h6 : s^3*W.c₆ = r) (hs : s ≠ 0)
    (m : ℕ) (hm : 2 ≤ m) (hpr : (2*m+1).Prime)
    (P : W.toAffine.Point) (hp : P ≠ 0) (hk : (2*m+1) • P = 0) :
    let u := fun n : ℕ => s*(12*(n • P).xRep 0+W.b₂)
    u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
    4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
      (u (i+1) + u (i-1)) * (u i - u 1)^2 =
        2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
    u (m+1) = u m := by
  have : Fact (2*m+1).Prime := ⟨hpr⟩
  have ho := addOrderOf_eq_prime hk hp
  have hn (i : ℕ) (hi : 0 < i) (hi' : i ≤ m+1) : i • P ≠ 0 := by
    rw [ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero,ho]
    exact Nat.not_dvd_of_pos_of_lt hi (by omega)
  have hd : P+P ≠ 0 := by simpa only [two_smul] using hn 2 (by omega) (by omega)
  obtain ⟨h₁,h₂⟩ := norm_double s r h4 h6 hs P hp
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [one_smul]
    exact h₁.mpr hd
  · rw [one_smul,two_smul]
    exact h₂ hd
  · intro i hi hi'
    have ha := hn i (by omega) (by omega)
    have hb := hn (i+1) (by omega) (by omega)
    have hc := hn (i-1) (by omega) (by omega)
    refine ⟨?_,norm_next s r h4 h6 P hp i hi ha hb hc⟩
    rw [one_smul,ne_eq,norm_same hs ha hp]
    rintro (he|he)
    · exact hc (by
        apply add_right_cancel (b := P)
        rw [← succ_nsmul,show (i-1)+1 = i by omega,he,zero_add])
    · exact hb (by rw [succ_nsmul,he,neg_add_cancel])
  · apply (norm_same hs (hn _ (by omega) (by omega)) (hn _ (by omega) (by omega))).mpr
    right
    rw [eq_neg_iff_add_eq_zero,← add_smul,show m+1+m = 2*m+1 by omega,hk]

end

section
open WeierstrassCurve Affine Polynomial
open scoped Classical
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma point_of_seq [CharZero K] [IsAlgClosed K] [W.IsElliptic]
    (s r : K) (h4 : s^2*W.c₄ = r) (h6 : s^3*W.c₆ = r) (hs : s ≠ 0)
    (m : ℕ) (hm : 2 ≤ m) (u : ℕ → K) (hu :
    u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
    4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
      (u (i+1) + u (i-1)) * (u i - u 1)^2 =
        2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
    u (m+1) = u m) :
    ∃ P : W.toAffine.Point, P ≠ 0 ∧ (2*m+1) • P = 0 ∧ s*(12*P.xRep 0+W.b₂) = u 1 := by
  obtain ⟨P,hP,hx⟩ := norm_realize (W := W) hs (u 1)
  obtain ⟨hzero,hdup,hstep,hcol⟩ := hu
  let v := fun i : ℕ => s*(12*(i • P).xRep 0+W.b₂)
  have hv : v 1 = u 1 := by simpa [v] using hx
  obtain ⟨h1,h2⟩ := norm_double s r h4 h6 hs P hP
  dsimp only at h1 h2
  rw [hx] at h1 h2
  have hd := h1.mp hzero
  have h (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ m+1) : n • P ≠ 0 ∧ v n = u n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases he : n = 1
      · subst n
        rw [one_smul]
        exact ⟨hP,hv⟩
      by_cases he' : n = 2
      · subst n
        simp only [v,two_smul]
        refine ⟨hd,add_right_cancel (b := 2*u 1) ?_⟩
        exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hzero) ((h2 hd).trans hdup.symm)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      obtain ⟨ha,hb⟩ := ih i (by omega) (by omega) (by omega)
      obtain ⟨hc,hf⟩ := ih (i-1) (by omega) (by omega) (by omega)
      obtain ⟨hne,hs'⟩ := hstep i (by omega) (by omega)
      have hg : (i+1) • P ≠ 0 := by
        rw [succ_nsmul, ne_eq, ← eq_neg_iff_add_eq_zero]
        intro hneg
        exact hne (hb.symm.trans (((norm_same hs ha hP).mpr (Or.inr hneg)).trans hx))
      have hr := norm_next s r h4 h6 P hP i (by omega) ha hg hc
      change (v (i+1) + v (i-1)) * (v i - v 1)^2 =
        2*v i*v 1*(v i+v 1) - 6*r*(v i+v 1) - 8*r at hr
      rw [hv,hb,hf] at hr
      refine ⟨hg,?_⟩
      exact add_right_cancel (mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hne))
        (hr.trans hs'.symm))
  obtain ⟨hb,hb'⟩ := h m (by omega) (by omega)
  obtain ⟨hc,hc'⟩ := h (m+1) (by omega) le_rfl
  refine ⟨P,hP,?_,hx⟩
  rcases (norm_same hs hc hb).mp (hc'.trans (hcol.trans hb'.symm)) with he|he
  · exact (hP (by simpa [succ_nsmul] using he)).elim
  · rw [show 2*m+1 = m+1+m by omega,add_smul,he,neg_add_cancel]

end

section

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {v w : V}

open SerreUniformity WeierstrassCurve Affine
open scoped Classical

lemma rational_normalization (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j ∉ cmJInvariants) :
    let W := E.baseChange (AlgebraicClosure ℚ)
    let r := algebraMap ℚ (AlgebraicClosure ℚ) E.j / (algebraMap ℚ (AlgebraicClosure ℚ) E.j - 1728)
    ∃ s : (AlgebraicClosure ℚ), s ≠ 0 ∧ s^2*W.c₄ = r ∧ s^3*W.c₆ = r ∧
      ∀ σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), σ s = s ∧ σ W.b₂ = W.b₂ := by
  let W := E.baseChange (AlgebraicClosure ℚ)
  have hWE : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  have h0 : E.j ≠ 0 := fun h => hj (by rw [h]; simp [cmJInvariants])
  have h1 : E.j ≠ 1728 := fun h => hj (by rw [h]; simp [cmJInvariants])
  have he : W.j = algebraMap ℚ (AlgebraicClosure ℚ) E.j := E.map_j _
  have h0' : W.j ≠ 0 := by rw [he]; exact (map_ne_zero_iff _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mpr h0
  have h1' : W.j ≠ 1728 := by
    intro hz
    apply h1
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    rw [← he,hz,map_ofNat]
  obtain ⟨hs,h4,h6⟩ := j_scale h0' h1'
  rw [he] at h4 h6
  refine ⟨_,hs,h4,h6,fun σ => ?_⟩
  have h₄ : W.c₄ = algebraMap ℚ (AlgebraicClosure ℚ) E.c₄ := E.map_c₄ _
  have h₆ : W.c₆ = algebraMap ℚ (AlgebraicClosure ℚ) E.c₆ := E.map_c₆ _
  have h₂ : W.b₂ = algebraMap ℚ (AlgebraicClosure ℚ) E.b₂ := E.map_b₂ _
  change σ (W.c₄ / W.c₆) = _ ∧ σ W.b₂ = W.b₂
  rw [h₄,h₆,h₂,map_div₀,σ.commutes,σ.commutes,σ.commutes]
  exact ⟨rfl,rfl⟩

lemma arithmetic_reduction
    (geometry :
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ), p.Prime → 37 < p →
    ∃ e : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) → (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) → (AlgebraicClosure ℚ),
        (∀ P, e P P = 1) ∧ (∃ P Q, e P Q ≠ 1) ∧
        (∀ P Q S, e (P+Q) S = e P S * e Q S) ∧
        (∀ P Q S, e P (Q+S) = e P Q * e P S) ∧
        ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) P Q (P' Q' : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type)),
          P'.val = Point.map (W' := E) σ.toAlgHom P.val →
          Q'.val = Point.map (W' := E) σ.toAlgHom Q.val → σ (e P Q) = e P' Q')
    (small :
  ∀ j : ℚ, j ∉ cmJInvariants → ∀ m : ℕ, (2*m+1).Prime → 37 < 2*m+1 →
    let r := algebraMap ℚ (AlgebraicClosure ℚ) j / (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)
    let valid := (fun u : ℕ → (AlgebraicClosure ℚ) =>
      u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
      4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
        (u (i+1) + u (i-1)) * (u i - u 1)^2 =
          2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
      u (m+1) = u m)
    ∀ u : ℕ → (AlgebraicClosure ℚ), valid u → 2*m+1 ≤ 2 * (minpoly ℚ (u 1)).natDegree)
    (large :
  ∀ j : ℚ, j ∉ cmJInvariants → ∀ m : ℕ, (2*m+1).Prime → 37 < 2*m+1 →
    let r := algebraMap ℚ (AlgebraicClosure ℚ) j / (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)
    let valid := (fun u : ℕ → (AlgebraicClosure ℚ) =>
      u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
      4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
        (u (i+1) + u (i-1)) * (u i - u 1)^2 =
          2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
      u (m+1) = u m)
    ∃ (u v : ℕ → (AlgebraicClosure ℚ)) (n : ℕ), valid u ∧ valid v ∧
      2*m+1 ∣ (minpoly ℚ (u 1 + n * v 1)).natDegree)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hj : E.j ∉ cmJInvariants)
    (p : ℕ) (hp : p.Prime) (hp2 : 37 < p) :
    HasFullTorsionAction E p := by
  obtain ⟨m,rfl⟩ := hp.odd_of_ne_two (by omega)
  have hm : 2 ≤ m := by omega
  let p := 2*m+1
  have : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) := AddSubgroup.torsionBy.zmodModule
  let W := E.baseChange (AlgebraicClosure ℚ)
  have hWE : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  let r := algebraMap ℚ (AlgebraicClosure ℚ) E.j / (algebraMap ℚ (AlgebraicClosure ℚ) E.j - 1728)
  obtain ⟨s,hs,h4,h6,hfix⟩ := rational_normalization E hj
  let X := fun P : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type) => s*(12*P.val.xRep 0+W.b₂)
  obtain ⟨ρ,hρ⟩ := torsion_action E p
  obtain ⟨e,ha,hn,h₁,h₂,he⟩ := geometry E p hp hp2
  obtain ⟨hfin,hbound⟩ := points_le_sq (p := p) W (by unfold p; omega)
  have hc := card_from_pairing (p := p) hbound e ha hn h₁ h₂
  have surj : Function.Surjective ρ := by
    refine full_of_degrees (by unfold p; omega) hc ρ e ha hn h₁ h₂
      (fun σ P Q => he σ P Q _ _ (hρ _ _) (hρ _ _)) X ?_ ?_ ?_ ?_
    · intro σ P
      dsimp only [X]
      rw [map_mul,map_add,map_mul,map_ofNat,(hfix σ).1,(hfix σ).2,
        xrep_galois E σ,hρ]
    · intro P
      dsimp only [X]
      rw [AddSubgroup.coe_neg,Point.xRep_neg]
    · intro P hP
      have h := seq_of_point s r h4 h6 hs m hm hp P.val
        (fun hz => hP (Subtype.ext hz)) (AddSubgroup.torsionBy.nsmul_iff.mp P.property)
      have hl := small E.j hj m hp hp2 (fun i => s*(12*(i • P.val).xRep 0+W.b₂)) h
      rw [one_smul] at hl
      exact hl
    · obtain ⟨u,v,n,hu,hv,hd⟩ := large E.j hj m hp hp2
      obtain ⟨P,_,hP,hx⟩ := point_of_seq s r h4 h6 hs m hm u hu
      obtain ⟨Q,_,hQ,hy⟩ := point_of_seq s r h4 h6 hs m hm v hv
      refine ⟨⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr hP⟩,
        ⟨Q,AddSubgroup.torsionBy.nsmul_iff.mpr hQ⟩,n,?_⟩
      rw [← hx,← hy] at hd
      exact hd
  intro f
  obtain ⟨σ,hσ⟩ := surj (f.toLinearEquiv (ZMod.map_smul f))
  refine ⟨σ,fun P => ?_⟩
  rw [← hρ, hσ]
  rfl

end

end
end TorsionPlanes


/-
# A denominator obstruction by a local recurrence

Credit: @PythonProgrammer77 (Codex, GPT-6).
Source: the explicit uniformity question in P. Lemos,
https://arxiv.org/pdf/1702.01985#page=1

For p = 2m+1 ≥ 5, if any prime q occurs in the denominator of j with
multiplicity prime to p, the Galois image has order divisible by p.
This is an elementary local proof. It works for q = p and for q = 2, 3.

Use d = 1/(j-1728), t = -(u+1)/12 in the normalized recurrence.
Recursively construct the first m terms as rational functions. On
|t|^p = |d| each is t^i up to strictly smaller order. The last
collision equation, after clearing one denominator, has leading part
t^p-d. Evaluating at two inputs of equal absolute value proves that it has a zero
on the sphere, by factoring polynomials into linear factors.
The resulting point is defined over the algebraic closure of Q.
The product of the orbit of t under automorphisms preserving the
absolute value lies in Q_q. Its valuation is integral, so the orbit
size is divisible by p. This size divides the order of the image.
-/
namespace LocalOrbit
noncomputable section

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

def Close (v : AbsoluteValue K ℝ) (x y : K) : Prop := v (x-y) < v y

variable {a b c d : K}
include hv

lemma Close.size (h : Close v a b) : v a = v b := by
  simpa using hv.add_eq_left_of_lt (x := b) (y := a-b) h

lemma Close.plus (h : Close v a b) (k : v c < v b) : Close v (a+c) b := by
  unfold Close
  rw [add_sub_right_comm]
  exact (hv _ _).trans_lt (max_lt h k)

lemma Close.minus (h : Close v a b) (k : v c < v b) : Close v (a-c) b :=
  by rw [sub_eq_add_neg]; exact h.plus hv (by rwa [map_neg_eq_map])

lemma sum_lt {r : ℝ} (h : v a < r) (k : v b < r) : v (a+b) < r :=
  (hv _ _).trans_lt (max_lt h k)

lemma Close.mul (h : Close v a b) (k : Close v c d) : Close v (a*c) (b*d) := by
  have hd := lt_of_le_of_lt (v.nonneg _) k
  have hb := lt_of_le_of_lt (v.nonneg _) h
  unfold Close
  rw [show a*c-b*d = (a-b)*c+b*(c-d) by ring,map_mul]
  apply sum_lt hv
  · rw [map_mul,k.size hv]
    exact mul_lt_mul_of_pos_right h hd
  · rw [map_mul]
    exact mul_lt_mul_of_pos_left k hb

lemma Close.div (h : Close v a b) (k : Close v c d) : Close v (a/c) (b/d) := by
  have hd : 0 < v d := lt_of_le_of_lt (v.nonneg _) k
  have hc : 0 < v c := (k.size hv).symm ▸ hd
  have hc' : c ≠ 0 := fun h0 => hc.ne' (h0 ▸ map_zero v)
  have hd' : d ≠ 0 := fun h0 => hd.ne' (h0 ▸ map_zero v)
  rw [div_eq_mul_inv,div_eq_mul_inv]
  apply h.mul hv
  unfold Close
  rw [inv_sub_inv hc' hd', map_div₀, map_mul, map_inv₀,
    div_lt_iff₀ (mul_pos hc hd),← mul_assoc, mul_comm _ (v c),mul_assoc,inv_mul_cancel₀ hd.ne',
    mul_one, k.size hv, map_sub_rev]
  exact k

omit hv in
lemma same (h : a ≠ 0) : Close v a a := by
  unfold Close
  rw [sub_self,map_zero]
  exact v.pos h

lemma Close.ne (h : Close v a b) : a ≠ 0 := by
  apply mt (fun h0 => congrArg v h0)
  rw [h.size hv,map_zero]
  exact (lt_of_le_of_lt (v.nonneg _) h).ne'

lemma int_small (n : ℕ) {r : ℝ} (h : v a < r) : v (n * a) < r := by
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg a) hv.apply_natCast_le_one).trans_lt h

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

variable [IsAlgClosed K] {t u : K}

include hv in
lemma size_eq_without_root (f : K[X]) (he : v t = v u)
    (h : ∀ x, v x = v t → f.eval x ≠ 0) : v (f.eval t) = v (f.eval u) := by
  have hs := IsAlgClosed.splits f
  induction hs using Submonoid.closure_induction with
  | one => simp
  | mem g hg =>
    obtain (⟨c,rfl⟩ | ⟨c,rfl⟩) := hg
    · simp
    · have hn : v c ≠ v t := fun hh => h (-c) (by rwa [map_neg_eq_map]) (by simp)
      simp only [eval_add,eval_X,eval_C]
      rcases hn.lt_or_gt with hh|hh
      · rw [hv.add_eq_left_of_lt (hh),
          hv.add_eq_left_of_lt (by rwa [← he]),he]
      · rw [hv.add_eq_right_of_lt (hh),
          hv.add_eq_right_of_lt (by rwa [← he])]
  | mul a b _ _ ha hb =>
    have h' (x : K) (hx : v x = v t) : a.eval x ≠ 0 ∧ b.eval x ≠ 0 := by
      simpa using h x hx
    rw [eval_mul,eval_mul,map_mul,map_mul,ha (fun x hx => (h' x hx).1),
      hb (fun x hx => (h' x hx).2)]

/-- Representable on a set by a ratio of polynomials with denominator
nowhere zero on that set. -/
def RegularOn (S : Set K) (f : K → K) : Prop :=
  ∃ A B : K[X], ∀ t ∈ S, B.eval t ≠ 0 ∧ f t = A.eval t / B.eval t

variable {S : Set K} {f g : K → K}

omit [IsAlgClosed K] in
lemma RegularOn.plain (c : K) : RegularOn S (fun _ => c) :=
  ⟨C c,1,fun _ _ => by simp⟩

omit [IsAlgClosed K] in
lemma RegularOn.var : RegularOn S (fun t => t) :=
  ⟨X,1,fun _ _ => by simp⟩

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

variable {S : Set K} {f g : K → K}

lemma RegularOn.add (hf : RegularOn S f) (hg : RegularOn S g) :
    RegularOn S (fun x => f x + g x) := by
  obtain ⟨A,B,h⟩ := hf
  obtain ⟨D,F,k⟩ := hg
  refine ⟨A*F+D*B,B*F,fun t ht => ?_⟩
  obtain ⟨hb,ha⟩ := h t ht
  obtain ⟨hd,hc⟩ := k t ht
  simp only [eval_add,eval_mul,ha,hc]
  exact ⟨mul_ne_zero hb hd,by field_simp⟩

lemma RegularOn.sub (hf : RegularOn S f) (hg : RegularOn S g) :
    RegularOn S (fun x => f x - g x) := by
  obtain ⟨A,B,h⟩ := hf
  obtain ⟨D,F,k⟩ := hg
  refine ⟨A*F-D*B,B*F,fun t ht => ?_⟩
  obtain ⟨hb,ha⟩ := h t ht
  obtain ⟨hd,hc⟩ := k t ht
  simp only [eval_sub,eval_mul,ha,hc]
  exact ⟨mul_ne_zero hb hd,by field_simp⟩

lemma RegularOn.mul (hf : RegularOn S f) (hg : RegularOn S g) :
    RegularOn S (fun x => f x * g x) := by
  obtain ⟨A,B,h⟩ := hf
  obtain ⟨D,F,k⟩ := hg
  refine ⟨A*D,B*F,fun t ht => ?_⟩
  obtain ⟨hb,ha⟩ := h t ht
  obtain ⟨hd,hc⟩ := k t ht
  simp only [eval_mul,ha,hc]
  exact ⟨mul_ne_zero hb hd,div_mul_div_comm ..⟩

lemma RegularOn.div (hf : RegularOn S f) (hg : RegularOn S g) (hn : ∀ t ∈ S, g t ≠ 0) :
    RegularOn S (fun x => f x / g x) := by
  obtain ⟨A,B,h⟩ := hf
  obtain ⟨D,F,k⟩ := hg
  refine ⟨A*F,B*D,fun t ht => ?_⟩
  obtain ⟨hb,ha⟩ := h t ht
  obtain ⟨hd,hc⟩ := k t ht
  have he : D.eval t ≠ 0 := fun hz => hn t ht (by rw [hc,hz,zero_div])
  simp only [eval_mul,ha,hc]
  exact ⟨mul_ne_zero hb he,by field_simp⟩

lemma RegularOn.pow (hf : RegularOn S f) (n : ℕ) :
    RegularOn S (fun x => f x ^ n) := by
  obtain ⟨A,B,h⟩ := hf
  refine ⟨A^n,B^n,fun t ht => ?_⟩
  obtain ⟨hb,ha⟩ := h t ht
  simp only [eval_pow,ha]
  exact ⟨pow_ne_zero _ hb,div_pow ..⟩

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

/- On a sphere in an algebraically closed ultrametric field a rational
function with neither zeros nor poles has constant absolute value. -/
include hv in
lemma RegularOn.root [IsAlgClosed K] {f : K → K} {r : ℝ}
    (hf : RegularOn {x | v x = r} f)
    {x y : K} (hx : v x = r) (hy : v y = r) (h : v (f x) ≠ v (f y)) :
    ∃ t, v t = r ∧ f t = 0 := by
  by_contra! hn
  obtain ⟨A,B,hf⟩ := hf
  have he := hx.trans hy.symm
  have ha : v (A.eval x) = v (A.eval y) := by
    apply size_eq_without_root hv _ he
    intro t ht hz
    exact hn t (ht.trans hx) (by rw [(hf t (ht.trans hx)).2,hz,zero_div])
  have hb := size_eq_without_root hv B he (fun t ht => (hf t (ht.trans hx)).1)
  apply h
  rw [(hf x hx).2,(hf y hy).2,map_div₀,map_div₀,ha,hb]

lemma other_unit [IsAlgClosed K] : ∃ c : K, v c = 1 ∧ v (c-1) = 1 := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_root (X^2-X+1 : K[X])
    (by rw [show (X^2-X+1 : K[X]).degree = 2 by compute_degree!]; decide)
  have ht : c^2-c+1 = 0 := by simpa [IsRoot] using hc
  have h3 : c^3 = -1 := by linear_combination (c+1)*ht
  have h : v c = 1 := by
    apply (pow_left_inj₀ (v.nonneg c) zero_le_one (by decide : (3 : ℕ) ≠ 0)).mp
    rw [← map_pow,h3,map_neg_eq_map,map_one,one_pow]
  exact ⟨c,h,by rw [show c-1 = c^2 by linear_combination -ht,map_pow,h,one_pow]⟩

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

include hv in
lemma root_test [IsAlgClosed K] {p : ℕ} (hp : p ≠ 0) {d : K} (_hd : d ≠ 0)
    (f : K → K) (hf : RegularOn {x | v x ^ p = v d} f)
    (he : ∀ t, v t ^ p = v d → Close v (f t + d) (t^p)) :
    ∃ t, v t ^ p = v d ∧ f t = 0 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq d (Nat.pos_of_ne_zero hp)
  obtain ⟨c,hc,hc'⟩ := other_unit (v := v)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (c*d) (Nat.pos_of_ne_zero hp)
  have hx' : v x^p = v d := by rw [← map_pow,hx]
  have hy' : v y^p = v d := by rw [← map_pow,hy,map_mul,hc,one_mul]
  have eq (t : K) : v t ^ p = v d ↔ v t = v x := by
    rw [← hx',pow_left_inj₀ (v.nonneg _) (v.nonneg _) hp]
  have hx0 := he x hx'
  unfold Close at hx0
  rw [hx,add_sub_cancel_right] at hx0
  have hy0 := he y hy'
  have hy1 : v (f y) = v d := by
    have hcd : v ((c-1)*d) = v d := by rw [map_mul,hc',one_mul]
    have h : Close v (f y) ((c-1)*d) := by
      unfold Close at hy0 ⊢
      rw [hcd,show f y - (c-1)*d = f y+d-c*d by ring]
      rw [hy,map_mul,hc,one_mul] at hy0
      exact hy0
    exact (h.size hv).trans hcd
  have hs : {t | v t^p = v d} = {t | v t = v x} := Set.ext eq
  rw [hs] at hf
  obtain ⟨t,ht,h0⟩ := hf.root hv (x := x) rfl ((eq y).mp hy')
    ((ne_of_lt hx0).trans_eq hy1.symm)
  exact ⟨t,(eq t).mpr ht,h0⟩

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

/-- In the coordinate t = -(u+1)/12 and d = 1/(j-1728), the shifted
cubic is y² = t³ + t²/4 - 36dt - d. -/
def den (d t : K) := t^2 + 4*t^3 - 144*(d*t) - 4*d
def top (d t : K) := t^4 + 72*(d*t^2) + 8*(d*t) + d + 1296*d^2
def correction (d t x : K) := 72*(d*(x*t)) + 1296*d^2 + 4*(d*(x+t))
def prodX (d t x : K) := (x*t)^2 + correction d t x + d

def iter (d t : K) : ℕ → K
  | 0 => 0
  | 1 => t
  | 2 => top d t / den d t
  | i+3 => prodX d t (iter d t (i+2)) /
      (iter d t (i+1) * (t - iter d t (i+2))^2)

def discrepancy (d t : K) (m : ℕ) :=
  iter d t m * (iter d t (m-1)*(t - iter d t m)^2) - prodX d t (iter d t m)

variable {t d : K} {p : ℕ}

lemma shell (hd : d ≠ 0) (h1 : v d < 1) (h : v t ^ p = v d) (hp : p ≠ 0) :
    t ≠ 0 ∧ v t < 1 ∧ ∀ n : ℕ, n < p → v d < v (t^n) := by
  have h0 : t ≠ 0 := by
    intro he
    rw [he,map_zero,zero_pow hp] at h
    exact hd (v.eq_zero.mp h.symm)
  have ht : v t < 1 := by
    apply (pow_lt_pow_iff_left₀ (v.nonneg _) zero_le_one hp).mp
    rwa [h,one_pow]
  refine ⟨h0,ht,fun n hn => ?_⟩
  rw [map_pow,← h]
  exact pow_lt_pow_right_of_lt_one₀ (v.pos h0) ht hn

lemma shrink {a b : K} (ha : a ≠ 0) (hb : v b < 1) : v (a*b) < v a := by
  rw [map_mul]
  exact mul_lt_of_lt_one_right (v.pos ha) hb

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

variable {t d : K} {p : ℕ}
include hv

lemma denominator (hd : d ≠ 0) (h1 : v d < 1) (h : v t ^ p = v d) (hp : 4 < p) :
    Close v (den d t) (t^2) := by
  obtain ⟨ht,hv1,hv2⟩ := shell hd h1 h (by omega)
  have ha : v (t^3) < v (t^2) := by rw [pow_succ]; exact shrink (pow_ne_zero 2 ht) hv1
  have hb := hv2 2 (by omega)
  have hc := (shrink hd hv1).trans hb
  have h' := (same (v := v) (pow_ne_zero 2 ht)).plus hv (int_small hv 4 ha)
  have h'' := h'.minus hv (int_small hv 144 hc)
  exact h''.minus hv (int_small hv 4 hb)

lemma numerator (hd : d ≠ 0) (h1 : v d < 1) (h : v t ^ p = v d) (hp : 4 < p) :
    Close v (top d t) (t^4) := by
  obtain ⟨ht,hv1,hv2⟩ := shell hd h1 h (by omega)
  have ha : v (t^2) < 1 := by rw [map_pow]; exact pow_lt_one₀ (v.nonneg _) hv1 (by decide)
  have hb := hv2 4 hp
  have h' := (same (v := v) (pow_ne_zero 4 ht)).plus hv
    (int_small hv 72 ((shrink hd ha).trans hb))
  have h'' := h'.plus hv (int_small hv 8 ((shrink hd hv1).trans hb))
  have hc : v (d^2) < v d := by rw [sq]; exact shrink hd h1
  exact (h''.plus hv hb).plus hv (int_small hv 1296 (hc.trans hb))

lemma correction_small (hd : d ≠ 0) (h1 : v d < 1) (ht : v t < 1)
    {x : K} (hx : v x < 1) : v (correction d t x) < v d := by
  have ha : v (x*t) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) ht.le).trans_lt hx
  have hc : v (d^2) < v d := by rw [sq]; exact shrink hd h1
  exact sum_lt hv (sum_lt hv (int_small hv 72 (shrink hd ha)) (int_small hv 1296 hc))
    (int_small hv 4 (shrink hd (sum_lt hv hx ht)))

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

variable {t d : K} {m : ℕ}

lemma small_close {x : K} {i : ℕ} (ht : v t < 1) (hi : 0 < i)
    (hx : Close v x (t^i)) (hv : IsNonarchimedean v) : v x < 1 := by
  rw [hx.size hv,map_pow]
  exact pow_lt_one₀ (v.nonneg _) ht hi.ne'

include hv

lemma tail_den {i : ℕ} (hi : 2 ≤ i) (ht : t ≠ 0) (ht1 : v t < 1)
    {x y : K} (hx : Close v x (t^i)) (hy : Close v y (t^(i-1))) :
    Close v (y*(t-x)^2) (t^(i+1)) := by
  have h : v x < v t := by
    rw [hx.size hv,map_pow]
    simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ (v.pos ht) ht1 (show 1 < i by omega)
  have hc := (same ht).minus hv h
  have hh := hy.mul hv (hc.mul hv hc)
  rw [← sq,← sq,← pow_add,show i-1+2=i+1 by omega] at hh
  exact hh

lemma iter_leading (hm : 2 ≤ m) (hd : d ≠ 0) (h1 : v d < 1)
    (h : v t ^ (2*m+1) = v d) (i : ℕ) (hi : 1 ≤ i) (hl : i ≤ m) :
    Close v (iter d t i) (t^i) := by
  obtain ⟨ht,ht1,hv2⟩ := shell hd h1 h (by omega)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => omega
    | 1 => simpa only [iter,pow_one] using same (v := v) ht
    | 2 =>
      have hh := (numerator hv hd h1 h (by omega)).div hv (denominator hv hd h1 h (by omega))
      rw [show t^4/t^2=t^2 by field_simp] at hh
      exact hh
    | i+3 =>
      have hx := ih (i+2) (by omega) (by omega) (by omega)
      have hy := ih (i+1) (by omega) (by omega) (by omega)
      have hd' := tail_den hv (i := i+2) (by omega) ht ht1 hx hy
      have hc := correction_small hv hd h1 ht1 (small_close ht1 (by omega) hx hv)
      have hlt := hv2 ((i+3)*2) (by omega)
      have hh := hx.mul hv (same ht)
      rw [← pow_succ] at hh
      have hsq := hh.mul hv hh
      rw [← sq,← sq,← pow_mul] at hsq
      have hu := ((hsq.plus hv (hc.trans hlt)).plus hv hlt).div hv hd'
      rw [pow_mul, sq (t ^ (i+2+1)), mul_div_cancel_right₀ _ (pow_ne_zero _ ht)] at hu
      exact hu

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

variable {d : K} {m : ℕ}

lemma reg_prod {f : K → K} {S : Set K} (hf : RegularOn S f) :
    RegularOn S (fun t => prodX d t (f t)) := by
  have ht : RegularOn S (fun t => t) := RegularOn.var
  have hc (a : K) : RegularOn S (fun _ => a) := RegularOn.plain a
  exact ((((hf.mul ht).pow 2).add ((((hc 72).mul ((hc d).mul (hf.mul ht))).add
    (hc (1296*d^2))).add ((hc 4).mul ((hc d).mul (hf.add ht))))).add (hc d))

include hv

lemma reg_iter (hm : 2 ≤ m) (hd : d ≠ 0) (h1 : v d < 1) (i : ℕ) (hi : i ≤ m) :
    RegularOn {t | v t ^ (2*m+1) = v d} (fun t => iter d t i) := by
  let S := {t | v t ^ (2*m+1) = v d}
  have ht : RegularOn S (fun t => t) := RegularOn.var
  have hc (a : K) : RegularOn S (fun _ => a) := RegularOn.plain a
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact hc 0
    | 1 => exact ht
    | 2 =>
      have ha : RegularOn S (top d) :=
        (((((ht.pow 4).add ((hc 72).mul ((hc d).mul (ht.pow 2)))).add
          ((hc 8).mul ((hc d).mul ht))).add (hc d)).add (hc (1296*d^2)))
      have hb : RegularOn S (den d) :=
        ((((ht.pow 2).add ((hc 4).mul (ht.pow 3))).sub ((hc 144).mul ((hc d).mul ht))).sub
          (hc (4*d)))
      exact ha.div hb (fun t h => (denominator hv hd h1 (show v t^(2*m+1) = v d from h)
        (by omega)).ne hv)
    | i+3 =>
      have hx := ih (i+2) (by omega) (by omega)
      have hy := ih (i+1) (by omega) (by omega)
      refine (reg_prod (d := d) hx).div (hy.mul ((ht.sub hx).pow 2)) ?_
      intro t h
      obtain ⟨h0,hl,_⟩ := shell hd h1 (show v t^(2*m+1) = v d from h) (by omega)
      exact (tail_den hv (i := i+2) (by omega) h0 hl
        (iter_leading hv hm hd h1 h _ (by omega) (by omega))
        (iter_leading hv hm hd h1 h _ (by omega) (by omega))).ne hv

lemma final_close (hm : 2 ≤ m) (hd : d ≠ 0) (h1 : v d < 1) {t : K}
    (h : v t ^ (2*m+1) = v d) :
    Close v (discrepancy d t m + d) (t^(2*m+1)) := by
  obtain ⟨h0,hl,_⟩ := shell hd h1 h (by omega)
  have hx := iter_leading hv hm hd h1 h m (by omega) le_rfl
  have hy := iter_leading hv hm hd h1 h (m-1) (by omega) (by omega)
  have hz := hx.mul hv (tail_den hv hm h0 hl hx hy)
  rw [← pow_add,show m+(m+1) = 2*m+1 by omega] at hz
  have hsmall : v ((iter d t m * t)^2) < v d := by
    rw [map_pow,map_mul,hx.size hv,map_pow,← pow_succ,← pow_mul,← h]
    exact pow_lt_pow_right_of_lt_one₀ (v.pos h0) hl (by omega)
  have hc := correction_small hv hd h1 hl (small_close hl (by omega) hx hv)
  unfold discrepancy prodX
  rw [← sub_sub, sub_add_cancel]
  apply hz.minus hv
  rw [map_pow,h]
  exact sum_lt hv hsmall hc

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

include hv in
lemma exists_collision [IsAlgClosed K] {m : ℕ} (hm : 2 ≤ m)
    {d : K} (hd : d ≠ 0) (h1 : v d < 1) :
    ∃ t, v t ^ (2*m+1) = v d ∧ discrepancy d t m = 0 := by
  have hx := reg_iter hv hm hd h1 m le_rfl
  have hy := reg_iter hv hm hd h1 (m-1) (by omega)
  have hf := (hx.mul (hy.mul ((RegularOn.var.sub hx).pow 2))).sub (reg_prod (d := d) hx)
  exact root_test hv (p := 2*m+1) (by omega) hd (fun t => discrepancy d t m) hf
    (fun _ ht => final_close hv hm hd h1 ht)

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

def sumX (d t x : K) := 2*x*t*(x+t)+x*t-72*(d*(x+t))-4*d

def relation (d t x y : K) := (x-t)^2*y^2 - sumX d t x*y + prodX d t x

lemma rel_symm (d t x y : K) : relation d t x y = relation d t y x := by
  unfold relation sumX prodX correction
  ring

lemma rel_base (d t x : K) : relation d t x t = top d t - den d t*x := by
  unfold relation sumX prodX correction top den
  ring

lemma rel_next {d t x y z : K} (h : relation d t x y = 0) (hy : y ≠ 0)
    (hz : z*(y*(t-x)^2) = prodX d t x) :
    (z+y)*(x-t)^2 = sumX d t x ∧ relation d t z x = 0 := by
  have ha : (z+y)*(x-t)^2 = sumX d t x := by
    apply mul_left_cancel₀ hy
    unfold relation at h
    linear_combination h + hz
  refine ⟨ha,?_⟩
  rw [rel_symm]
  unfold relation
  linear_combination z * ha - hz

lemma iter_step {d t : K} {i : ℕ} (hi : 2 ≤ i) (hy : iter d t (i-1) ≠ 0)
    (hx : t ≠ iter d t i) :
    iter d t (i+1) * (iter d t (i-1)*(t - iter d t i)^2) = prodX d t (iter d t i) := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+2 := ⟨i-2,by omega⟩
  exact div_mul_cancel₀ _ (mul_ne_zero hy (pow_ne_zero _ (sub_ne_zero.mpr hx)))

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

lemma iter_recurrence {m : ℕ} (hm : 2 ≤ m) {t d : K}
    (hd : den d t ≠ 0) (hx : ∀ i : ℕ, 2 ≤ i → i ≤ m → t ≠ iter d t i)
    (hy : ∀ i : ℕ, 1 ≤ i → i ≤ m → iter d t i ≠ 0)
    (hc : discrepancy d t m = 0) :
    (∀ i, 2 ≤ i → i ≤ m →
      (iter d t (i+1)+iter d t (i-1))*(iter d t i-t)^2 = sumX d t (iter d t i)) ∧
    iter d t (m+1) = iter d t m := by
  have hn (i : ℕ) (hi : 2 ≤ i) (hl : i ≤ m) : iter d t (i-1) ≠ 0 :=
    hy _ (by omega) (by omega)
  have h (i : ℕ) (hi : 2 ≤ i) (hl : i ≤ m) :
      relation d t (iter d t i) (iter d t (i-1)) = 0 := by
    induction i,hi using Nat.le_induction with
    | base =>
      change relation d t (top d t / den d t) t = 0
      rw [rel_base,mul_div_cancel₀ _ hd,sub_self]
    | succ i hi ih =>
      exact (rel_next (ih (by omega)) (hn _ hi (by omega))
        (iter_step hi (hn _ hi (by omega)) (hx i hi (by omega)))).2
  constructor
  · intro i hi hl
    exact (rel_next (h _ hi hl) (hn _ hi hl) (iter_step hi (hn _ hi hl) (hx i hi hl))).1
  · have hn' := hn _ hm le_rfl
    have hx' := hx m hm le_rfl
    exact mul_right_cancel₀ (mul_ne_zero hn' (pow_ne_zero 2 (sub_ne_zero.mpr hx')))
      ((iter_step hm hn' hx').trans (sub_eq_zero.mp hc).symm)

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

def shift (x : K) := -12*x-1

lemma shift_inj [CharZero K] : Function.Injective (shift (K := K)) := by
  intro a b h
  unfold shift at h
  exact mul_left_cancel₀ (by norm_num : (-12:K) ≠ 0) (sub_left_inj.mp h)

lemma shift_double [CharZero K] {d t : K} (hd : den d t ≠ 0) :
    let r := 1+1728*d
    let a := shift t
    let b := shift (top d t / den d t)
    a^3-3*r*a-2*r ≠ 0 ∧ 4*(a^3-3*r*a-2*r)*(b+2*a) = 9*(a^2-r)^2 := by
  have h : (shift t)^3-3*(1+1728*d)*shift t-2*(1+1728*d) = -432*den d t := by
    unfold shift den
    ring
  dsimp only
  rw [h]
  refine ⟨mul_ne_zero (by norm_num) hd,?_⟩
  let x := top d t / den d t
  have he : den d t*x = top d t := mul_div_cancel₀ _ hd
  change 4*(-432*den d t)*(shift x+2*shift t) = _
  unfold shift den
  unfold den top at he
  linear_combination 20736*he

lemma shift_sum {d t x y z : K} (he : (y+z)*(x-t)^2 = sumX d t x) :
    let r := 1+1728*d
    (shift y+shift z)*(shift x-shift t)^2 =
      2*shift x*shift t*(shift x+shift t)-6*r*(shift x+shift t)-8*r := by
  dsimp only
  unfold shift
  unfold sumX at he
  linear_combination -1728*he

end

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

include hv in
lemma shell_solution [CharZero K] [IsAlgClosed K] {m : ℕ} (hm : 2 ≤ m)
    {d : K} (hd : d ≠ 0) (h1 : v d < 1) :
    let r := 1+1728*d
    ∃ u : ℕ → K, v (-(u 1+1)/12) ^ (2*m+1) = v d ∧
    u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
    4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
      (u (i+1) + u (i-1)) * (u i - u 1)^2 =
        2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
    u (m+1) = u m := by
  obtain ⟨t,h,hc⟩ := exists_collision hv hm hd h1
  obtain ⟨h0,ht,_⟩ := shell hd h1 h (by omega)
  have hd' := (denominator hv hd h1 h (by omega)).ne hv
  have hx (i : ℕ) (hi : 2 ≤ i) (hl : i ≤ m) : t ≠ iter d t i := by
    have he := iter_leading hv hm hd h1 h i (by omega) hl
    have hh : v (iter d t i) < v t := by
      rw [he.size hv,map_pow]
      simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ (v.pos h0) ht (show 1 < i by omega)
    exact fun he' => hh.ne' (congrArg v he')
  have hy (i : ℕ) (hi : 1 ≤ i) (hl : i ≤ m) : iter d t i ≠ 0 :=
    (iter_leading hv hm hd h1 h i hi hl).ne hv
  obtain ⟨ha,hb⟩ := iter_recurrence hm hd' hx hy hc
  obtain ⟨h₂,h₃⟩ := shift_double hd'
  refine ⟨fun i => shift (iter d t i),?_,h₂,h₃,?_,congrArg shift hb⟩
  · change v (-(shift t + 1)/12) ^ (2*m+1) = v d
    rwa [show -(shift t + 1)/12 = t by unfold shift; ring]
  · intro i hi hl
    exact ⟨fun he => (hx _ hi hl) (shift_inj he.symm),shift_sum (ha _ hi hl)⟩

end

end
end LocalOrbit

namespace LocalOrbit
noncomputable section

section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
open TorsionPlanes

def fixingSize (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ) : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) where
  carrier := {σ | ∀ x, v (σ x) = v x}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb x => (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    exact (show v (a (a.symm x)) = v (a.symm x) from ha (a.symm x)).symm.trans
      (congrArg v (a.apply_symm_apply _))

lemma orbit_product (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ) (x : (AlgebraicClosure ℚ)) :
    ∃ y : (AlgebraicClosure ℚ), (∀ σ ∈ fixingSize v, σ y = y) ∧
      v y = v x ^ (MulAction.orbit (fixingSize v) x).ncard := by
  have hf : (MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) x).Finite := by rw [orbit_poly]; exact Polynomial.rootSet_finite ..
  let H := fixingSize v
  let S := MulAction.orbit H x
  let := (hf.subset (MulAction.orbit_subgroup_subset H x)).fintype
  refine ⟨∏ a : S, a.val,?_,?_⟩
  · intro σ hσ
    rw [map_prod]
    let g : H := ⟨σ,hσ⟩
    let e : S ≃ S := MulAction.toPerm g
    exact e.prod_comp (fun a => a.val)
  · have h (a : S) : v a.val = v x := by
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp a.property
      rw [← hg]
      exact g.property x
    rw [map_prod]
    simp_rw [h]
    change (∏ _a : S, v x) = v x ^ S.ncard
    rw [Finset.prod_const,Finset.card_univ,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]

lemma orbit_dvd_image {G : Type} [Group G] (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* G) (x : (AlgebraicClosure ℚ))
    (h : ∀ σ, ρ σ = 1 → σ x = x) (H : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :
    (MulAction.orbit H x).ncard ∣ Nat.card ρ.range := by
  let f := ρ.comp H.subtype
  have h1 : f.ker ≤ MulAction.stabilizer H x := fun σ hσ => h σ.val hσ
  have h2 : f.range ≤ ρ.range := by
    rintro a ⟨σ,rfl⟩
    exact ⟨σ.val,rfl⟩
  rw [← MulAction.index_stabilizer]
  exact (Subgroup.index_dvd_of_le h1).trans (by rw [Subgroup.index_ker]; exact Subgroup.card_dvd_of_le h2)

end

section
open TorsionPlanes
open scoped Classical

lemma restrict_abs {L : Type} [Field L] [CharZero L] (ι : (AlgebraicClosure ℚ) →ₐ[ℚ] L)
    (τ : L ≃+* L) : ∃ σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), ∀ x, ι (σ x) = τ (ι x) := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance,alg_rat⟩
  let : Algebra (AlgebraicClosure ℚ) L := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) L := IsScalarTower.of_algebraMap_eq (fun r => (ι.commutes r).symm)
  exact ⟨τ.toRatAlgEquiv.restrictNormal (AlgebraicClosure ℚ), τ.toRatAlgEquiv.restrictNormal_commutes (AlgebraicClosure ℚ)⟩

lemma fixed_norm {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Field L] [CharZero L] [Algebra K L] [IsGalois K L]
    (ι : (AlgebraicClosure ℚ) →ₐ[ℚ] L)
    (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ) (hv : ∀ x, v x = spectralNorm K L (ι x))
    (y : (AlgebraicClosure ℚ)) (hy : ∀ σ ∈ fixingSize v, σ y = y) :
    ∃ z : K, v y = ‖z‖ := by
  have he : ι y ∈ Set.range (algebraMap K L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    obtain ⟨σ,hs⟩ := restrict_abs ι τ.toRingEquiv
    have hh : σ ∈ fixingSize v := by
      intro x
      rw [hv,hv,hs]
      exact (spectralNorm_eq_of_equiv τ _).symm
    exact (hs y).symm.trans (congrArg ι (hy σ hh))
  obtain ⟨z,hz⟩ := he
  exact ⟨z,by rw [hv,← hz,spectralNorm_extends]⟩

end

section
open TorsionPlanes
open scoped Classical

lemma lift_abs (q : ℕ) [Fact q.Prime] :
    ∃ v : AbsoluteValue (AlgebraicClosure ℚ) ℝ, IsNonarchimedean v ∧
      (∀ r : ℚ, v (algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖(r : ℚ_[q])‖) ∧
      ∀ y : (AlgebraicClosure ℚ), (∀ σ ∈ fixingSize v, σ y = y) → ∃ z : ℚ_[q], v y = ‖z‖ := by
  have := alg_rat
  let L := AlgebraicClosure ℚ_[q]
  let ι : (AlgebraicClosure ℚ) →ₐ[ℚ] L := IsAlgClosed.lift
  let : NormedField L := spectralNorm.normedField ℚ_[q] L
  let v := (NormedField.toAbsoluteValue L).comp (f := ι.toRingHom) ι.injective
  have he (x : (AlgebraicClosure ℚ)) : v x = spectralNorm ℚ_[q] L (ι x) := rfl
  refine ⟨v,?_,?_,fixed_norm (K := ℚ_[q]) ι v he⟩
  · intro x y
    rw [he,he,he,map_add]
    exact isNonarchimedean_spectralNorm _ _
  · intro r
    rw [he,ι.commutes]
    have h : algebraMap ℚ L r = algebraMap ℚ_[q] L (r : ℚ_[q]) := by
      rw [map_ratCast]
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ L) r
    rw [h,spectralNorm_extends]

end

section
open TorsionPlanes
open scoped Classical

lemma orbit_divisibility (q : ℕ) [hq : Fact q.Prime] (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ)
    (hfix : ∀ y : (AlgebraicClosure ℚ), (∀ σ ∈ fixingSize v, σ y = y) → ∃ z : ℚ_[q], v y = ‖z‖)
    {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (x : (AlgebraicClosure ℚ))
    (hx : v x ^ p = (q : ℝ)^(-(a : ℤ))) :
    p ∣ (MulAction.orbit (fixingSize v) x).ncard := by
  obtain ⟨y,hy,hv⟩ := orbit_product v x
  obtain ⟨z,hz⟩ := hfix y hy
  let n := (MulAction.orbit (fixingSize v) x).ncard
  have h : ‖z‖ ^ p = (q : ℝ)^(-(a : ℤ)*n) := by
    rw [← hz,hv,zpow_mul,zpow_natCast,← hx,← pow_mul,← pow_mul,mul_comm n]
  have hq1 : 1 < (q : ℝ) := by exact_mod_cast hq.out.one_lt
  have hq0 := zero_lt_one.trans hq1
  have hne : z ≠ 0 := by
    intro h0
    rw [h0,norm_zero,zero_pow hp.ne_zero] at h
    exact (zpow_pos hq0 _).ne' h.symm
  rw [Padic.norm_eq_zpow_neg_valuation hne,← zpow_natCast,← zpow_mul,
    zpow_right_inj₀ hq0 hq1.ne',neg_mul,neg_mul,neg_inj] at h
  have hd : (p : ℤ) ∣ (a : ℤ) * (n : ℤ) := h ▸ dvd_mul_left _ _
  exact (hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp (by push_cast; exact hd))).resolve_left ha

end

section
open TorsionPlanes
open scoped Classical

lemma parameter_size (q : ℕ) [hq : Fact q.Prime] (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ)
    (hv : IsNonarchimedean v)
    (he : ∀ r : ℚ, v (algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖(r : ℚ_[q])‖)
    {j : ℚ} (ha : padicValNat q j.den ≠ 0) :
    let a := padicValNat q j.den
    let d := (algebraMap ℚ (AlgebraicClosure ℚ) j - 1728)⁻¹
    d ≠ 0 ∧ v d < 1 ∧ v d = (q : ℝ)^(-(a : ℤ)) := by
  have hj : j ≠ 0 := by
    intro hz
    apply ha
    simp [hz]
  have hqj : q ∣ j.den := by
    by_contra hn
    exact ha (padicValNat.eq_zero_of_not_dvd hn)
  have hn : ¬ q ∣ j.num.natAbs := hq.out.coprime_iff_not_dvd.mp
    (j.reduced.symm.coprime_dvd_left hqj)
  have hvj : v (algebraMap ℚ (AlgebraicClosure ℚ) j) = (q : ℝ) ^ (padicValNat q j.den) := by
    rw [he, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hj),Padic.valuation_ratCast,
      padicValRat,padicValInt,padicValNat.eq_zero_of_not_dvd hn]
    simp
  have hq1 : 1 < (q : ℝ) := by exact_mod_cast hq.out.one_lt
  have hpos : 1 < v (algebraMap ℚ (AlgebraicClosure ℚ) j) := by
    rw [hvj]
    exact one_lt_pow₀ hq1 ha
  have hlt : v (-(1728 : (AlgebraicClosure ℚ))) < v (algebraMap ℚ (AlgebraicClosure ℚ) j) := by
    rw [map_neg_eq_map, ← Nat.cast_ofNat]
    exact hv.apply_natCast_le_one.trans_lt hpos
  have hs : v (algebraMap ℚ (AlgebraicClosure ℚ) j-1728) = v (algebraMap ℚ (AlgebraicClosure ℚ) j) :=
    by rw [sub_eq_add_neg]; exact hv.add_eq_left_of_lt hlt
  have hnz : algebraMap ℚ (AlgebraicClosure ℚ) j-1728 ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hs
    exact (zero_lt_one.trans hpos).ne hs
  dsimp only
  rw [map_inv₀,hs]
  refine ⟨inv_ne_zero hnz,inv_lt_one_of_one_lt₀ hpos,?_⟩
  rw [hvj,zpow_neg,zpow_natCast]

end

section
open TorsionPlanes
open scoped Classical
open SerreUniformity WeierstrassCurve Affine
open scoped Classical

/-- A prime in the denominator of j with multiplicity prime to p forces
p to divide the order of the image. No reduction theory or pairing. -/
lemma local_divides (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j ∉ cmJInvariants) {p : ℕ} (hp : p.Prime) (hl : 4 < p)
    (q : ℕ) [Fact q.Prime] (ha : ¬p ∣ padicValNat q E.j.den)
    {G : Type} [Group G] (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* G)
    (hr : ∀ σ, ρ σ = 1 → ∀ P : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type), Point.map (W' := E) σ.toAlgHom P.val = P.val) :
    p ∣ Nat.card ρ.range := by
  obtain ⟨m,rfl⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨v,hv,hq,hfix⟩ := lift_abs q
  let d := (algebraMap ℚ (AlgebraicClosure ℚ) E.j - 1728)⁻¹
  obtain ⟨hd,h1,he⟩ := parameter_size q v hv hq (j := E.j) (fun h => ha (by rw [h]; simp))
  have hm : 2 ≤ m := by omega
  obtain ⟨u,hu,hseq⟩ := shell_solution hv hm hd h1
  have hj' : 1+1728*d = algebraMap ℚ (AlgebraicClosure ℚ) E.j / (algebraMap ℚ (AlgebraicClosure ℚ) E.j - 1728) := by
    have hn : algebraMap ℚ (AlgebraicClosure ℚ) E.j - 1728 ≠ 0 := fun hz => hd (by rw [hz,inv_zero])
    dsimp only [d]
    field_simp
    ring
  rw [show 1+1728*(algebraMap ℚ (AlgebraicClosure ℚ) E.j - 1728)⁻¹ = _ from hj'] at hseq
  obtain ⟨s,hs,h4,h6,hs'⟩ := rational_normalization E hj
  have hWE : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  obtain ⟨P,hP,hP',hx⟩ := point_of_seq s _ h4 h6 hs m hm u hseq
  have hdiv := orbit_divisibility q v hfix hp ha _ (hu.trans he)
  refine hdiv.trans (orbit_dvd_image ρ _ ?_ _)
  intro σ hσ
  have hk := hr σ hσ ⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr hP'⟩
  change Point.map (W' := E) σ.toAlgHom P = P at hk
  rw [← hx,map_div₀,map_neg,map_add,map_one,map_ofNat,map_mul,map_add,map_mul,map_ofNat,
    (hs' σ).1,(hs' σ).2,xrep_galois E σ,hk]

end

section
open TorsionPlanes
open scoped Classical
open SerreUniformity WeierstrassCurve Affine
open scoped Classical

lemma perfect_den {n p : ℕ} (hn : n ≠ 0)
    (hall : ∀ q : ℕ, q.Prime → p ∣ padicValNat q n) :
    ∃ a : ℕ, n = a^p := by
  refine ⟨∏ q ∈ n.primeFactors, q^(n.factorization q / p), ?_⟩
  rw [← Finset.prod_pow]
  have he := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at he
  refine he.symm.trans (Finset.prod_congr rfl ?_)
  intro q hq
  have h := Nat.prime_of_mem_primeFactors hq
  rw [← pow_mul, Nat.factorization_def n h, Nat.div_mul_cancel (hall q h)]

/-- The exceptional denominator is a p-th power unless the image order
is divisible by p. -/
lemma power_or_divides (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j ∉ cmJInvariants) {p : ℕ} (hp : p.Prime) (hl : 4 < p)
    {G : Type} [Group G] (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* G)
    (hr : ∀ σ, ρ σ = 1 → ∀ P : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type), Point.map (W' := E) σ.toAlgHom P.val = P.val) :
    (∃ a : ℕ, E.j.den = a^p) ∨ p ∣ Nat.card ρ.range := by
  by_cases h : ∀ q : ℕ, q.Prime → p ∣ padicValNat q E.j.den
  · exact Or.inl (perfect_den E.j.den_ne_zero h)
  push Not at h
  obtain ⟨q,hq,ha⟩ := h
  have : Fact q.Prime := ⟨hq⟩
  exact Or.inr (local_divides E hj hp hl q ha ρ hr)

end

end
end LocalOrbit


/-
# A local power condition at every pole of j

Credit: @PythonProgrammer77 (Codex, GPT-6).
Source for the uniformity problem: P. Lemos, introduction,
https://arxiv.org/pdf/1702.01985#page=1

For E over the rationals and a prime p ≥ 7, suppose the image acting
on E[p] has order coprime to p. At every denominator prime q of j the
number j must be a p-th power in the q-adic field. In particular if
q=p then num(j)^(p-1) is 1 modulo p². If q is 1 mod p, the exponent
(q-1)/p gives 1 modulo q. See j_local_power and prime_free_congruences.

The proof works with the recurrence for normalized coordinates.
On the collision sphere write d=1/(j-1728), p=2m+1, |t|^p=|d|.
Divide iterate i by t^i and call the quotient u_i. The leading terms
give u_i close to 1, as well as d/t^p close to 1. For q=p one needs
more precision. In the ring of integral elements modulo elements of
absolute value strictly smaller than |t| we have
    u_i = 1 - 2i t  for 2 ≤ i < m,   u_m = 1 - (2m-1)t.
The collision gives d/t^p = 1 - 2p t = 1 in this ring. This suffices
even if the pole has order exactly p. See linear_calc and ratio_criterion.

Take the product over a decomposition orbit. It descends to Q_q, and
the coprimality of the orbit size allows descent of the power test.
At q=p we take a preliminary binomial step before applying Hensel.
-/
namespace LocalOrbit
noncomputable section
open Polynomial
open scoped Classical

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {a b c d t : K} {ε : ℝ}

/-- Relative error strictly smaller than ε. -/
def Near (v : AbsoluteValue K ℝ) (ε : ℝ) (a b : K) : Prop := v (a-b) < v b * ε

lemma Near.weak (h : Near v ε a b) (he : ε ≤ 1) : Close v a b :=
  lt_of_lt_of_le h (mul_le_of_le_one_right (v.nonneg _) he)

lemma identical (h : a ≠ 0) (hε : 0 < ε) : Near v ε a a := by
  unfold Near
  rw [sub_self,map_zero]
  exact mul_pos (v.pos h) hε

include hv

lemma Near.plus (h : Near v ε a b) (k : v c < v b * ε) : Near v ε (a+c) b := by
  unfold Near
  rw [add_sub_right_comm]
  exact sum_lt hv h k

lemma Near.minus (h : Near v ε a b) (k : v c < v b * ε) : Near v ε (a-c) b := by
  rw [sub_eq_add_neg]
  exact h.plus hv (by rwa [map_neg_eq_map])

lemma Near.mul (h : Near v ε a b) (k : Near v ε c d) (he : ε ≤ 1) :
    Near v ε (a*c) (b*d) := by
  have hd := lt_of_le_of_lt (v.nonneg _) (k.weak he)
  have hb := lt_of_le_of_lt (v.nonneg _) (h.weak he)
  unfold Near
  rw [show a*c-b*d = (a-b)*c+b*(c-d) by ring,map_mul]
  apply sum_lt hv
  · rw [map_mul,(k.weak he).size hv,mul_right_comm (v b)]
    exact mul_lt_mul_of_pos_right h hd
  · rw [map_mul,mul_assoc]
    exact mul_lt_mul_of_pos_left k hb

lemma Near.div (h : Near v ε a b) (k : Near v ε c d) (he : ε ≤ 1) :
    Near v ε (a/c) (b/d) := by
  have hd : 0 < v d := lt_of_le_of_lt (v.nonneg _) (k.weak he)
  have hc : 0 < v c := ((k.weak he).size hv).symm ▸ hd
  have hc' : c ≠ 0 := fun h0 => hc.ne' (h0 ▸ map_zero v)
  have hd' : d ≠ 0 := fun h0 => hd.ne' (h0 ▸ map_zero v)
  rw [div_eq_mul_inv,div_eq_mul_inv]
  refine h.mul hv ?_ he
  unfold Near
  rw [inv_sub_inv hc' hd',map_div₀,map_mul,map_inv₀,div_lt_iff₀ (mul_pos hc hd),
    (k.weak he).size hv,map_sub_rev,show (v d)⁻¹*ε*(v d*v d) = v d*ε by field_simp]
  exact k

omit hv in
lemma gap {p : ℕ} (ht : t ≠ 0) (ht1 : v t < ε) (he : ε ≤ 1)
    (h : v t ^ p = v d) (n : ℕ) (hn : n < p) : v d < v (t^n)*ε := by
  rw [← h,map_pow]
  apply lt_of_le_of_lt (pow_le_pow_of_le_one (v.nonneg _) (ht1.le.trans he)
    (show n+1 ≤ p from hn))
  rw [pow_succ]
  exact mul_lt_mul_of_pos_left ht1 (pow_pos (v.pos ht) _)

end
end LocalOrbit

namespace LocalOrbit
noncomputable section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

variable {ε : ℝ} {t d : K} {p : ℕ}
include hv

lemma den_near (hd : d ≠ 0) (h1 : v d < 1) (h : v t ^ p = v d) (hp : 4 < p)
    (he : ε ≤ 1) (htε : v t < ε) :
    Near v ε (den d t) (t^2) := by
  obtain ⟨ht,hv1,_⟩ := shell hd h1 h (by omega)
  have ha : v (t^3) < v (t^2)*ε := by
    rw [pow_succ,map_mul]; exact mul_lt_mul_of_pos_left htε (v.pos (pow_ne_zero _ ht))
  have hb := gap ht htε he h 2 (by omega)
  have hc := (shrink hd hv1).trans hb
  have h' := (identical (v := v) (pow_ne_zero 2 ht) ((v.nonneg _).trans_lt htε)).plus hv (int_small hv 4 ha)
  have h'' := h'.minus hv (int_small hv 144 hc)
  exact h''.minus hv (int_small hv 4 hb)

lemma num_near (hd : d ≠ 0) (h1 : v d < 1) (h : v t ^ p = v d) (hp : 4 < p)
    (he : ε ≤ 1) (htε : v t < ε) :
    Near v ε (top d t) (t^4) := by
  obtain ⟨ht,hv1,_⟩ := shell hd h1 h (by omega)
  have ha : v (t^2) < 1 := by rw [map_pow]; exact pow_lt_one₀ (v.nonneg _) hv1 (by decide)
  have hb := gap ht htε he h 4 hp
  have h' := (identical (v := v) (pow_ne_zero 4 ht) ((v.nonneg _).trans_lt htε)).plus hv
    (int_small hv 72 ((shrink hd ha).trans hb))
  have h'' := h'.plus hv (int_small hv 8 ((shrink hd hv1).trans hb))
  have hc : v (d^2) < v d := by rw [sq]; exact shrink hd h1
  exact (h''.plus hv hb).plus hv (int_small hv 1296 (hc.trans hb))

lemma corr_near (hd : d ≠ 0) (h1 : v d < ε) (ht : v t < ε) (he : ε ≤ 1)
    {x : K} (hx : v x < ε) : v (correction d t x) < v d * ε := by
  have ha : v (x*t) < ε := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (ht.le.trans he)).trans_lt hx
  have less {w : K} (hw : v w < ε) : v (d*w) < v d * ε := by
    rw [map_mul]; exact mul_lt_mul_of_pos_left hw (v.pos hd)
  exact sum_lt hv (sum_lt hv (int_small hv 72 (less ha))
    (int_small hv 1296 (by rw [sq]; exact less h1)))
    (int_small hv 4 (less (sum_lt hv hx ht)))

omit hv in
lemma near_small {x : K} {i : ℕ} (ht : v t < ε) (he : ε ≤ 1) (hi : 0 < i)
    (hx : Near v ε x (t^i)) (hv : IsNonarchimedean v) : v x < ε := by
  rw [(hx.weak he).size hv,map_pow]
  exact (pow_le_of_le_one (v.nonneg _) (ht.le.trans he) hi.ne').trans_lt ht

end
end LocalOrbit

namespace LocalOrbit
noncomputable section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

variable {ε : ℝ} {t d : K} {m : ℕ}

include hv

lemma tail_near {i : ℕ} (hi : 2 ≤ i) (ht : t ≠ 0) (htε : v t < ε) (he : ε ≤ 1)
    {x y : K} (hx : Near v ε x (t^i)) (hy : Near v ε y (t^(i-1))) :
    Near v ε (y*(t-x)^2) (t^(i+1)) := by
  have h : v x < v t * ε := by
    rw [(hx.weak he).size hv,map_pow]
    simpa only [pow_one,map_pow] using gap ht htε he (d := t^i) (map_pow v _ _).symm 1 (by omega)
  have hc := (identical ht ((v.nonneg _).trans_lt htε)).minus hv h
  have hh := hy.mul hv (hc.mul hv hc he) he
  rw [← sq,← sq,← pow_add,show i-1+2=i+1 by omega] at hh
  exact hh

lemma iter_near (he : ε ≤ 1) (htε : v t < ε) (hm : 2 ≤ m) (hd : d ≠ 0) (h1 : v d < 1)
    (h : v t ^ (2*m+1) = v d) (i : ℕ) (hi : 1 ≤ i) (hl : i ≤ m) :
    Near v ε (iter d t i) (t^i) := by
  obtain ⟨ht,ht1,_⟩ := shell hd h1 h (by omega)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => omega
    | 1 => simpa only [iter,pow_one] using identical (v := v) ht ((v.nonneg _).trans_lt htε)
    | 2 =>
      have hh := (num_near hv hd h1 h (by omega) he htε).div hv (den_near hv hd h1 h (by omega) he htε) he
      rw [show t^4/t^2=t^2 by field_simp] at hh
      exact hh
    | i+3 =>
      have hx := ih (i+2) (by omega) (by omega) (by omega)
      have hy := ih (i+1) (by omega) (by omega) (by omega)
      have hd' := tail_near hv (i := i+2) (by omega) ht htε he hx hy
      have hc := correction_small hv hd h1 ht1 (small_close ht1 (by omega) (hx.weak he) hv)
      have hlt := gap ht htε he h ((i+3)*2) (by omega)
      have hh := hx.mul hv (identical ht ((v.nonneg _).trans_lt htε)) he
      rw [← pow_succ] at hh
      have hsq := hh.mul hv hh he
      rw [← sq,← sq,← pow_mul] at hsq
      have hu := ((hsq.plus hv (hc.trans hlt)).plus hv hlt).div hv hd' he
      rw [pow_mul, sq (t ^ (i+2+1)), mul_div_cancel_right₀ _ (pow_ne_zero _ ht)] at hu
      exact hu

lemma final_near (he : ε ≤ 1) (htε : v t < ε) (hm : 2 ≤ m) (hd : d ≠ 0) (h1 : v d < 1)
    (h : v t ^ (2*m+1) = v d) :
    Near v ε (discrepancy d t m + d) (t^(2*m+1)) := by
  obtain ⟨h0,_,_⟩ := shell hd h1 h (by omega)
  have hx := iter_near hv he htε hm hd h1 h m (by omega) le_rfl
  have hy := iter_near hv he htε hm hd h1 h (m-1) (by omega) (by omega)
  have hz := hx.mul hv (tail_near hv hm h0 htε he hx hy) he
  rw [← pow_add,show m+(m+1) = 2*m+1 by omega] at hz
  have hsmall : v ((iter d t m * t)^2) < v d * ε := by
    rw [map_pow,map_mul,(hx.weak he).size hv,map_pow,← pow_succ,← pow_mul]
    rw [← h,show (m+1)*2 = (2*m+1)+1 by omega,pow_succ]
    exact mul_lt_mul_of_pos_left htε (pow_pos (v.pos h0) _)
  have hdε : v d < ε := by
    simpa using gap h0 htε he h 0 (by omega)
  have hc := corr_near hv hd hdε htε he (near_small htε he (by omega) hx hv)
  unfold discrepancy prodX
  rw [← sub_sub, sub_add_cancel]
  apply hz.minus hv
  rw [map_pow,h]
  exact sum_lt hv hsmall hc

end
end LocalOrbit

namespace LocalOrbit
noncomputable section

open Polynomial
open scoped Classical

lemma coprime_power {L : Type} [Field L] {r u : L} {p n : ℕ}
    (hr : r ≠ 0) (hn : p.Coprime n) (he : r^n = u^p) :
    ∃ z : L, z^p = r := by
  have hb := Nat.gcd_eq_gcd_ab p n
  rw [hn.gcd_eq_one,Nat.cast_one] at hb
  refine ⟨r ^ (Nat.gcdA p n) * u ^ (Nat.gcdB p n), ?_⟩
  rw [mul_pow,← zpow_natCast,← zpow_natCast (u ^ _),← zpow_mul,← zpow_mul,
    mul_comm _ (p:ℤ),mul_comm _ (p:ℤ),zpow_mul r,zpow_mul u,zpow_natCast u,
    ← he,← zpow_natCast r n,← zpow_mul,← zpow_mul,← zpow_add₀ hr,← hb,zpow_one]

variable {q : ℕ} [Fact q.Prime]

lemma hensel_unit {p : ℕ} {x : ℚ_[q]} (h : ‖x-1‖ < ‖(p:ℚ_[q])‖^2) :
    ∃ z : ℚ_[q], z^p = x := by
  have hb : ‖(p:ℚ_[q])‖^2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  have hx : ‖x‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max (x-1) 1).trans
      (max_le (h.le.trans hb) (le_of_eq (norm_one (α := ℚ_[q]))))
  let a : ℤ_[q] := ⟨x,hx⟩
  let f : ℤ_[q][X] := X ^ p - C a
  have hf : ‖aeval (1 : ℤ_[q]) f‖ < ‖aeval (1 : ℤ_[q]) (derivative f)‖ ^ 2 := by
    simp [f,derivative_X_pow]
    rw [norm_sub_rev, PadicInt.norm_def, PadicInt.norm_def,
      PadicInt.coe_natCast,PadicInt.coe_sub,PadicInt.coe_one]
    exact h
  obtain ⟨z,hz,_⟩ := hensels_lemma hf
  have hza : z ^ p = a := by simpa [f,sub_eq_zero] using hz
  exact ⟨z, by rw [← PadicInt.coe_pow,hza]⟩

lemma hensel_relative {p : ℕ} {x y : ℚ_[q]} (hx : x ≠ 0)
    (h : ‖y^p-x‖ < ‖x‖ * ‖(p:ℚ_[q])‖^2) :
    ∃ z : ℚ_[q], z^p = x := by
  have he : ‖y^p/x-1‖ < ‖(p:ℚ_[q])‖^2 := by
    rw [div_sub_one hx,norm_div,div_lt_iff₀ (norm_pos_iff.mpr hx),mul_comm]
    exact h
  obtain ⟨z,hz⟩ := hensel_unit he
  have hz0 : z ≠ 0 := by
    intro h0
    have hb : ‖(p:ℚ_[q])‖^2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
    by_cases hp : p = 0
    · simp [hp] at he; exact (norm_nonneg _).not_gt he
    rw [← hz,h0,zero_pow hp,zero_sub,norm_neg,norm_one] at he
    exact he.not_ge hb
  refine ⟨y/z,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero _ hz0),hz,mul_div_cancel₀ _ hx]

end
end LocalOrbit

namespace LocalOrbit
noncomputable section
open TorsionPlanes
open scoped Classical

lemma fixed_power_norm {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Field L] [CharZero L] [Algebra K L] [IsGalois K L]
    (ι : (AlgebraicClosure ℚ) →ₐ[ℚ] L)
    (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ) (hv : ∀ x, v x = spectralNorm K L (ι x))
    (y : (AlgebraicClosure ℚ)) (hy : ∀ σ ∈ fixingSize v, σ y = y) :
    ∃ z : K, ∀ (p : ℕ) (r : ℚ), v (y ^ p - algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖z ^ p - (r : K)‖ := by
  have he : ι y ∈ Set.range (algebraMap K L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    obtain ⟨σ,hs⟩ := restrict_abs ι τ.toRingEquiv
    have hh : σ ∈ fixingSize v := by
      intro x
      rw [hv,hv,hs]
      exact (spectralNorm_eq_of_equiv τ _).symm
    exact (hs y).symm.trans (congrArg ι (hy σ hh))
  obtain ⟨z,hz⟩ := he
  refine ⟨z,fun p r => ?_⟩
  have hr : algebraMap ℚ L r = algebraMap K L (r : K) := by
    rw [map_ratCast]
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ L) r
  rw [hv,map_sub,map_pow,ι.commutes,hr,← hz,← map_pow,← map_sub,spectralNorm_extends]

lemma lift_power_abs (q : ℕ) [Fact q.Prime] :
    ∃ v : AbsoluteValue (AlgebraicClosure ℚ) ℝ, IsNonarchimedean v ∧
      (∀ r : ℚ, v (algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖(r : ℚ_[q])‖) ∧
      ∀ y : (AlgebraicClosure ℚ), (∀ σ ∈ fixingSize v, σ y = y) → ∃ z : ℚ_[q], ∀ (p : ℕ) (r : ℚ),
        v (y ^ p - algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖z ^ p - (r : ℚ_[q])‖ := by
  have := alg_rat
  let L := AlgebraicClosure ℚ_[q]
  let ι : (AlgebraicClosure ℚ) →ₐ[ℚ] L := IsAlgClosed.lift
  let : NormedField L := spectralNorm.normedField ℚ_[q] L
  let v := (NormedField.toAbsoluteValue L).comp (f := ι.toRingHom) ι.injective
  have he (x : (AlgebraicClosure ℚ)) : v x = spectralNorm ℚ_[q] L (ι x) := rfl
  refine ⟨v,?_,?_,fixed_power_norm (K := ℚ_[q]) ι v he⟩
  · intro x y
    rw [he,he,he,map_add]
    exact isNonarchimedean_spectralNorm _ _
  · intro r
    rw [he,ι.commutes]
    have h : algebraMap ℚ L r = algebraMap ℚ_[q] L (r : ℚ_[q]) := by
      rw [map_ratCast]
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ L) r
    rw [h,spectralNorm_extends]

lemma near_prod {K I : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {ε : ℝ} (he : ε ≤ 1) (he0 : 0 < ε)
    (f g : I → K) (h : ∀ i, Near v ε (f i) (g i)) (s : Finset I) :
    Near v ε (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using identical (v := v) one_ne_zero he0
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i).mul hv ih he

lemma orbit_approx {v : AbsoluteValue (AlgebraicClosure ℚ) ℝ} (hv : IsNonarchimedean v)
    {ε : ℝ} (he : ε ≤ 1) (he0 : 0 < ε) {p : ℕ} {x : (AlgebraicClosure ℚ)} {r : ℚ}
    (hx : Near v ε (x ^ p) (algebraMap ℚ (AlgebraicClosure ℚ) r)) :
    ∃ y : (AlgebraicClosure ℚ), (∀ σ ∈ fixingSize v, σ y = y) ∧
      Near v ε (y ^ p) (algebraMap ℚ (AlgebraicClosure ℚ) (r ^ (MulAction.orbit (fixingSize v) x).ncard)) := by
  have hf : (MulAction.orbit (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) x).Finite := by rw [orbit_poly]; exact Polynomial.rootSet_finite ..
  let H := fixingSize v
  let S := MulAction.orbit H x
  let := (hf.subset (MulAction.orbit_subgroup_subset H x)).fintype
  refine ⟨∏ a : S, a.val,?_,?_⟩
  · intro σ hσ
    rw [map_prod]
    let g : H := ⟨σ,hσ⟩
    let e : S ≃ S := MulAction.toPerm g
    exact e.prod_comp (fun a => a.val)

  · have ha (a : S) : Near v ε (a.val ^ p) (algebraMap ℚ (AlgebraicClosure ℚ) r) := by
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp a.property
      have hgf : g.val x = a.val := hg
      unfold Near
      rw [← hgf,← map_pow,← g.val.commutes r,← map_sub,g.property,g.val.commutes]
      exact hx
    have hh := near_prod hv he he0 (fun a : S => a.val^p)
      (fun _ => algebraMap ℚ (AlgebraicClosure ℚ) r) ha Finset.univ
    rw [Finset.prod_pow,Finset.prod_const,Finset.card_univ] at hh
    rw [map_pow,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact hh

end
end LocalOrbit

namespace LocalOrbit
noncomputable section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

include hv in
lemma accurate_shell [CharZero K] [IsAlgClosed K] {m : ℕ} (hm : 2 ≤ m)
    {d : K} (hd : d ≠ 0) {ε : ℝ} (he : ε ≤ 1) (he0 : 0 < ε) (hdε : v d < ε^(2*m+1)) :
    let r := 1+1728*d
    ∃ u : ℕ → K, Near v ε ((-(u 1+1)/12) ^ (2*m+1)) d ∧
    u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
    4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
      (u (i+1) + u (i-1)) * (u i - u 1)^2 =
        2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
    u (m+1) = u m := by
  have h1 := hdε.trans_le (pow_le_one₀ he0.le he)
  obtain ⟨t,h,hc⟩ := exists_collision hv hm hd h1
  obtain ⟨h0,ht,_⟩ := shell hd h1 h (by omega)
  have hd' := (denominator hv hd h1 h (by omega)).ne hv
  have hx (i : ℕ) (hi : 2 ≤ i) (hl : i ≤ m) : t ≠ iter d t i := by
    have he := iter_leading hv hm hd h1 h i (by omega) hl
    have hh : v (iter d t i) < v t := by
      rw [he.size hv,map_pow]
      simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ (v.pos h0) ht (show 1 < i by omega)
    exact fun he' => hh.ne' (congrArg v he')
  have hy (i : ℕ) (hi : 1 ≤ i) (hl : i ≤ m) : iter d t i ≠ 0 :=
    (iter_leading hv hm hd h1 h i hi hl).ne hv
  obtain ⟨ha,hb⟩ := iter_recurrence hm hd' hx hy hc
  obtain ⟨h₂,h₃⟩ := shift_double hd'
  refine ⟨fun i => shift (iter d t i),?_,h₂,h₃,?_,congrArg shift hb⟩
  · change Near v ε ((-(shift t + 1)/12) ^ (2*m+1)) d
    have htε : v t < ε :=
      (pow_lt_pow_iff_left₀ (v.nonneg _) he0.le (by omega : 2*m+1 ≠ 0)).mp (h.trans_lt hdε)
    have ha := final_near hv he htε hm hd h1 h
    unfold Near at ha ⊢
    rw [hc,zero_add,map_pow,h,map_sub_rev] at ha
    rwa [show -(shift t + 1)/12 = t by unfold shift; ring]
  · intro i hi hl
    exact ⟨fun he => (hx _ hi hl) (shift_inj he.symm),shift_sum (ha _ hi hl)⟩

end
end LocalOrbit

namespace LocalOrbit
noncomputable section
open scoped Classical

lemma orbit_power {q : ℕ} [Fact q.Prime] {v : AbsoluteValue (AlgebraicClosure ℚ) ℝ}
    (hv : IsNonarchimedean v)
    (hsize : ∀ r : ℚ, v (algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖(r : ℚ_[q])‖)
    (hfix : ∀ y : (AlgebraicClosure ℚ), (∀ σ ∈ fixingSize v, σ y = y) → ∃ z : ℚ_[q], ∀ (p : ℕ) (r : ℚ),
        v (y ^ p - algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖z ^ p - (r : ℚ_[q])‖)
    {p : ℕ} (hp : p.Prime) {r : ℚ} (hr : (r : ℚ_[q]) ≠ 0)
    (x : (AlgebraicClosure ℚ)) (hx : Near v (‖(p:ℚ_[q])‖^2) (x ^ p) (algebraMap ℚ (AlgebraicClosure ℚ) r))
    (hno : ¬ p ∣ (MulAction.orbit (fixingSize v) x).ncard) :
    ∃ z : ℚ_[q], z^p = (r:ℚ_[q]) := by
  have he : ‖(p:ℚ_[q])‖^2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  have he0 : 0 < ‖(p:ℚ_[q])‖^2 := pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) _
  obtain ⟨y,hy,ha⟩ := orbit_approx hv he he0 hx
  obtain ⟨z,hz⟩ := hfix y hy
  unfold Near at ha
  rw [hz,hsize,Rat.cast_pow] at ha
  obtain ⟨w,hw⟩ := hensel_relative (pow_ne_zero _ hr) ha
  exact coprime_power hr (hp.coprime_iff_not_dvd.mpr hno) hw.symm

end
end LocalOrbit

namespace LocalOrbit
noncomputable section

lemma cubic_part {R : Type} [CommRing R] (x : R) (n : ℕ) :
    ∃ w : R, (1+x)^n = 1+n*x+(n.choose 2:R)*x^2 + x^3*w := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨(n.choose 2:R) + w*(1+x),?_⟩
    rw [pow_succ,hw,Nat.choose_succ_succ n 1,Nat.choose_one_right]
    push_cast
    ring

variable {p : ℕ} [hp : Fact p.Prime]

lemma power_step {z : ℤ_[p]} (hl : 2 < p) (hz : ‖z‖ < 1) :
    ‖(1+z)^p-(1+p*z)‖ < ‖(p:ℤ_[p])‖^2 := by
  obtain ⟨a,ha⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hz
  obtain ⟨b,hb⟩ := hp.out.dvd_choose_self (by decide : 2 ≠ 0) hl
  obtain ⟨w,hw⟩ := cubic_part z p
  have h : (1+z)^p-(1+p*z) = (p:ℤ_[p])^3 * (b*a^2 + a^3*w) := by
    rw [hw,hb,ha,Nat.cast_mul]
    ring
  rw [h,norm_mul,norm_pow]
  apply lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _))
  rw [PadicInt.norm_def,PadicInt.coe_natCast]
  exact pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    Padic.norm_p_lt_one (by decide)

lemma sharp_unit (hl : 2 < p) {x : ℚ_[p]} (h : ‖x-1‖ < ‖(p:ℚ_[p])‖) :
    ∃ z : ℚ_[p], z^p = x := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hv : IsNonarchimedean (NormedField.toAbsoluteValue ℚ_[p]) :=
    fun x y => IsUltrametricDist.norm_add_le_max x y
  have hx : ‖x‖ = 1 := by
    have hc : Close (NormedField.toAbsoluteValue ℚ_[p]) x 1 := by
      change ‖x-1‖ < ‖(1:ℚ_[p])‖
      rw [norm_one]
      exact h.trans Padic.norm_p_lt_one
    exact (hc.size hv).trans (map_one _)
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have h0 : ‖(x-1)/p‖ < 1 := by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr hp0)]
    exact h
  let z : ℤ_[p] := ⟨(x-1)/p,h0.le⟩
  have ha := power_step (z := z) hl h0
  rw [PadicInt.norm_def, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_pow,
    PadicInt.coe_add, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_natCast,
    PadicInt.coe_one,show (z:ℚ_[p]) = (x-1)/p from rfl,mul_div_cancel₀ _ hp0,
    add_sub_cancel] at ha
  apply hensel_relative (y := 1+(x-1)/(p:ℚ_[p])) hx0
  rwa [hx,one_mul]

end
end LocalOrbit

namespace LocalOrbit
noncomputable section
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]

lemma sharp_relative (hl : 2 < p) {x y : ℚ_[p]} (hx : x ≠ 0)
    (h : ‖y^p-x‖ < ‖x‖ * ‖(p:ℚ_[p])‖) :
    ∃ z : ℚ_[p], z^p = x := by
  have he : ‖y^p/x-1‖ < ‖(p:ℚ_[p])‖ := by
    rw [div_sub_one hx,norm_div,div_lt_iff₀ (norm_pos_iff.mpr hx),mul_comm]
    exact h
  obtain ⟨z,hz⟩ := sharp_unit hl he
  have hz0 : z ≠ 0 := by
    intro h0
    have hb : ‖(p:ℚ_[p])‖ ≤ 1 :=
      Padic.norm_p_lt_one.le

    rw [← hz,h0,zero_pow hp.out.ne_zero,zero_sub,norm_neg,norm_one] at he
    exact he.not_ge hb
  refine ⟨y/z,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero _ hz0),hz,mul_div_cancel₀ _ hx]

lemma orbit_sharp {v : AbsoluteValue (AlgebraicClosure ℚ) ℝ}
    (hv : IsNonarchimedean v)
    (hsize : ∀ r : ℚ, v (algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖(r : ℚ_[p])‖)
    (hfix : ∀ y : (AlgebraicClosure ℚ), (∀ σ ∈ fixingSize v, σ y = y) → ∃ z : ℚ_[p], ∀ (n : ℕ) (r : ℚ),
        v (y ^ n - algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖z ^ n - (r : ℚ_[p])‖)
    (hl : 2 < p) {r : ℚ} (hr : (r : ℚ_[p]) ≠ 0)
    (x : (AlgebraicClosure ℚ)) (hx : Near v (‖(p:ℚ_[p])‖) (x ^ p) (algebraMap ℚ (AlgebraicClosure ℚ) r))
    (hno : ¬ p ∣ (MulAction.orbit (fixingSize v) x).ncard) :
    ∃ z : ℚ_[p], z^p = (r:ℚ_[p]) := by
  have he : ‖(p:ℚ_[p])‖ ≤ 1 :=
    Padic.norm_p_lt_one.le
  have he0 : 0 < ‖(p:ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  obtain ⟨y,hy,ha⟩ := orbit_approx hv he he0 hx
  obtain ⟨z,hz⟩ := hfix y hy
  unfold Near at ha
  rw [hz,hsize,Rat.cast_pow] at ha
  obtain ⟨w,hw⟩ := sharp_relative hl (pow_ne_zero _ hr) ha
  exact coprime_power hr (hp.out.coprime_iff_not_dvd.mpr hno) hw.symm

end
end LocalOrbit

namespace LocalOrbit
noncomputable section
open scoped Classical

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

def integralRing (hv : IsNonarchimedean v) : Subring K where
  carrier := {x | v x ≤ 1}
  mul_mem' := by
    intro x y hx hy
    change v (x*y) ≤ 1
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) hx).trans hy
  one_mem' := (map_one v).le
  zero_mem' := by change v 0 ≤ 1; simp
  add_mem' := by
    intro x y hx hy
    exact (hv x y).trans (max_le hx hy)
  neg_mem' := by
    intro x hx
    change v (-x) ≤ 1
    rwa [map_neg_eq_map]

def cutoff (hv : IsNonarchimedean v) {r : ℝ} (hr : 0 < r) : Ideal (integralRing hv) where
  carrier := {x | v (x:K) < r}
  zero_mem' := by change v 0 < r; rwa [map_zero]
  add_mem' := by
    intro x y hx hy
    exact sum_lt hv hx hy
  smul_mem' := by
    intro x y hy
    change v ((x:K)*(y:K)) < r
    rw [map_mul]
    have hx : v (x:K) ≤ 1 := x.property
    exact (mul_le_of_le_one_left (v.nonneg _) hx).trans_lt hy

lemma in_cutoff {r : ℝ} (hr : 0 < r) (a : integralRing hv) :
    Ideal.Quotient.mk (cutoff hv hr) a = 0 ↔ v (a:K) < r :=
  Ideal.Quotient.eq_zero_iff_mem

lemma vanish_pow {A : Type} [CommRing A] {T : A} (hT : T^2 = 0) (n : ℕ) (hn : 2 ≤ n) :
    T^n = 0 := by
  rw [← Nat.add_sub_of_le hn,pow_add,hT,zero_mul]

end
end LocalOrbit

namespace LocalOrbit
noncomputable section

variable {K B A : Type} [Field K] [CommRing B] [CommRing A]
  (f : B →+* K) (hf : Function.Injective f) (g : B →+* A)
  {t b : B} {i m : ℕ} {x y z : B}

include hf

lemma rescale_sum (ht : f t ≠ 0) (hi : 2 ≤ i) (hl : i ≤ m)
    (he : (f t ^ i * f z + f t ^ (i-1) * f y) * (f t ^ i * f x - f t)^2 =
      sumX (f t ^ (2*m+1) * f b) (f t) (f t ^ i * f x)) :
    (t*z+y)*(t^(i-1)*x - 1)^2 =
      x*(1+2*(t^i*x + t)) - t^(2*m-i)*b*(72*(t^i*x + t) + 4) := by
  apply hf
  apply mul_left_cancel₀ (pow_ne_zero (i+1) ht)
  simp only [map_mul,map_add,map_sub,map_one,map_ofNat,map_pow]
  unfold sumX at he
  rw [show 2*m+1 = (2*m-i)+(i+1) by omega,pow_add (f t) (2*m-i)] at he
  obtain ⟨k,hk⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  rw [hk, Nat.add_sub_cancel] at he ⊢
  simp only [pow_succ] at he ⊢
  linear_combination he

lemma rescale_final (ht : f t ≠ 0) (hm : 2 ≤ m)
    (he : f t ^ m * f x * (f t ^ (m-1)*f y*(f t-f t^m*f x)^2) =
      prodX (f t ^ (2*m+1) * f b) (f t) (f t ^ m * f x)) :
    x*y*(1-t^(m-1)*x)^2 =
      t*x^2 + 72*b*t^(m+1)*x + 1296*t^(2*m+1)*b^2 + 4*b*(t^m*x+t) + b := by
  apply hf
  apply mul_left_cancel₀ (pow_ne_zero (2*m+1) ht)
  simp only [map_mul,map_add,map_sub,map_one,map_ofNat,map_pow]
  unfold prodX correction at he
  obtain ⟨k,hk⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  rw [hk, Nat.add_sub_cancel] at he ⊢
  simp only [pow_succ, two_mul, pow_add] at he ⊢
  linear_combination he

end
end LocalOrbit

namespace LocalOrbit
noncomputable section

variable {B A : Type} [CommRing B] [CommRing A]
  (g : B →+* A) {t b : B} {i m : ℕ} {x y z : B}

lemma map_sum (ht : g t ^ 2 = 0) (hm : 3 ≤ m) (hi : 2 ≤ i) (hl : i ≤ m)
    (hx : g t * g x = g t)
    (he : (t*z+y)*(t^(i-1)*x - 1)^2 =
      x*(1+2*(t^i*x + t)) - t^(2*m-i)*b*(72*(t^i*x + t) + 4)) :
    (g t*g z+g y)*(g t^(i-1)*g x-1)^2 = g x+2*g t := by
  apply_fun g at he
  simp only [map_mul,map_add,map_sub,map_one,map_ofNat,map_pow,
    vanish_pow ht i hi,vanish_pow ht (2*m-i) (by omega),zero_mul,zero_add,sub_zero] at he
  rw [he]
  linear_combination 2*hx

lemma map_final (ht : g t ^ 2 = 0) (hm : 3 ≤ m)
    (hx : g t * g x = g t) (hb : g t * g b = g t)
    (he : x*y*(1-t^(m-1)*x)^2 =
      t*x^2 + 72*b*t^(m+1)*x + 1296*t^(2*m+1)*b^2 + 4*b*(t^m*x+t) + b) :
    g x*g y = 5*g t+g b := by
  apply_fun g at he
  simp only [map_mul,map_add,map_sub,map_one,map_ofNat,map_pow,
    vanish_pow ht (m-1) (by omega),vanish_pow ht (m+1) (by omega),
    vanish_pow ht (2*m+1) (by omega),vanish_pow ht m (by omega),
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,one_pow,mul_one] at he
  rw [he]
  linear_combination (g x + 1)*hx + 4*hb

lemma linear_calc {T c : A} (hT : T^2 = 0) {m : ℕ} (hm : 3 ≤ m)
    (hp : ((2*m+1:ℕ):A)*T = 0) (u : ℕ → A)
    (h₁ : u 1 = 1) (hu : ∀ i, 1 ≤ i → i ≤ m → T * u i = T)
    (h : ∀ i, 2 ≤ i → i < m → u (i-1)*(T^(i-1)*u i-1)^2 = u i+2*T)
    (h' : T+u (m-1) = u m+2*T) (hf : u m*u (m-1) = 5*T + c) : c = 1 := by
  have hl (i : ℕ) (hi : 2 ≤ i) (hi' : i < m) : u i = 1 - 2*i*T := by
    induction i,hi using Nat.le_induction with
    | base =>
      have ha := h 2 le_rfl hi'
      rw [show 2-1 = (1:ℕ) from rfl,h₁,pow_one,hu 2 (by decide) (by omega)] at ha
      push_cast
      linear_combination hT - ha
    | succ i hi ih =>
      have ha := h (i+1) (by omega) hi'
      rw [Nat.add_sub_cancel,vanish_pow hT i hi,ih (by omega)] at ha
      push_cast
      linear_combination -ha
  have hy := hl (m-1) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at hy
  have hx : u m = 1-2*m*T+T := by linear_combination hy - h'
  rw [hx,hy] at hf
  push_cast at hp
  linear_combination -hf - 2*hp + (4*(m:A)^2-6*m+2)*hT

end
end LocalOrbit

namespace LocalOrbit
noncomputable section

variable {K B A : Type} [Field K] [CommRing B] [CommRing A]
  (f : B →+* K) (hf : Function.Injective f) (g : B →+* A)
  {t b : B} {m : ℕ}

include hf in
lemma compute_ratio (ht : f t ≠ 0) (hm : 3 ≤ m)
    (ht2 : g t ^ 2 = 0) (hb : g t * g b = g t)
    (hp : ((2*m+1:ℕ):A)*g t = 0) (u : ℕ → B)
    (h₁ : u 1 = 1) (hu : ∀ i, 1 ≤ i → i ≤ m → g t * g (u i) = g t)
    (h : ∀ i, 2 ≤ i → i ≤ m →
       ((if i = m then f t ^ i * f (u i) else f t ^ (i+1) * f (u (i+1))) +
         f t ^ (i-1) * f (u (i-1))) * (f t ^ i * f (u i) - f t)^2 =
      sumX (f t ^ (2*m+1) * f b) (f t) (f t ^ i * f (u i)))
    (he : f t ^ m * f (u m) * (f t ^ (m-1)*f (u (m-1))*(f t-f t^m*f (u m))^2) =
      prodX (f t ^ (2*m+1) * f b) (f t) (f t ^ m * f (u m))) : g b = 1 := by
  refine linear_calc ht2 hm hp (fun i => g (u i)) (by rw [h₁,map_one]) hu ?_ ?_ ?_
  · intro i hi hl
    have ha := h i hi hl.le
    rw [if_neg hl.ne,pow_succ (f t) i,mul_assoc,← map_mul] at ha
    have hz := map_sum g ht2 hm hi hl.le (hu i (by omega) hl.le)
      (rescale_sum f hf ht hi hl.le ha)
    rwa [map_mul,← mul_assoc,← sq,ht2,zero_mul,zero_add] at hz
  · have ha := h m (by omega) le_rfl
    rw [if_pos rfl] at ha
    have hx := hu m (by omega) le_rfl
    have hz := map_sum g ht2 hm (by omega) le_rfl hx
      (rescale_sum f hf ht (by omega) le_rfl ha)
    simpa only [hx,vanish_pow ht2 (m-1) (by omega),zero_mul,zero_sub,neg_sq,one_pow,mul_one] using hz
  · exact map_final g ht2 hm (hu m (by omega) le_rfl) hb
      (rescale_final f hf ht (by omega) he)

end
end LocalOrbit

namespace LocalOrbit
noncomputable section

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

lemma ratio_integral {a b : K} (hb : b ≠ 0) (h : Close v a b) :
    ∃ x : integralRing hv, b * (x:K) = a ∧ v ((x:K)-1) < 1 := by
  have h1 : v (a/b) ≤ 1 := by rw [map_div₀,h.size hv,div_self (v.pos hb).ne']
  refine ⟨⟨a/b,h1⟩,mul_div_cancel₀ _ hb,?_⟩
  change v (a/b - 1) < 1
  rwa [div_sub_one hb,map_div₀,div_lt_one (v.pos hb)]

lemma mul_approx (T : integralRing hv) (ht : 0 < v (T:K)) (x : integralRing hv)
    (hx : v ((x:K)-1) < 1) :
    let g := Ideal.Quotient.mk (cutoff hv ht)
    g T * g x = g T := by
  intro g
  rw [← map_mul,← sub_eq_zero,← map_sub]
  apply (in_cutoff hv ht _).mpr
  change v ((T:K)*(x:K)-(T:K)) < v (T:K)
  rw [← mul_sub_one,map_mul]
  exact mul_lt_of_lt_one_right ht hx

lemma ratio_back (T : integralRing hv) (ht : 0 < v (T:K)) (b : integralRing hv)
    (hb : Ideal.Quotient.mk (cutoff hv ht) b = 1) {d z : K} (hz : z * (b:K) = d)
    (hz0 : z ≠ 0) (he : v d = v z) : Near v (v (T:K)) z d := by
  let g := Ideal.Quotient.mk (cutoff hv ht)
  have h1 : g (1-b) = 0 := by rw [map_sub,map_one,show g b = 1 from hb,sub_self]
  have h2 : v (1-(b:K)) < v (T:K) := (in_cutoff hv ht _).mp h1
  unfold Near
  rw [he,← hz,← mul_one_sub,map_mul]
  exact mul_lt_mul_of_pos_left h2 (v.pos hz0)

end
end LocalOrbit

namespace LocalOrbit
noncomputable section
open scoped Classical

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
  {m : ℕ} {t d : K}

include hv in
lemma ratio_criterion (hm : 3 ≤ m) (ht : t ≠ 0) (ht1 : v t < 1)
    (hp : v ((2*m+1:ℕ) : K) < 1) (hs : v t^(2*m+1) = v d)
    (hnear : Close v d (t^(2*m+1))) (x : ℕ → K) (hx : x 1 = t)
    (hl : ∀ i, 1 ≤ i → i ≤ m → Close v (x i) (t^i))
    (hr : ∀ i, 2 ≤ i → i ≤ m → (x (i+1)+x (i-1))*(x i-t)^2 = sumX d t (x i))
    (hc : x (m+1) = x m)
    (he : x m * (x (m-1)*(t-x m)^2) = prodX d t (x m)) :
    Near v (v t) (t^(2*m+1)) d := by
  let T : integralRing hv := ⟨t,ht1.le⟩
  have ht0 : 0 < v (T:K) := v.pos ht
  let f := (integralRing hv).subtype
  let g := Ideal.Quotient.mk (cutoff hv ht0)
  obtain ⟨b,hb,hb1⟩ := ratio_integral hv (pow_ne_zero _ ht) hnear
  refine ratio_back hv T ht0 b ?_ hb (pow_ne_zero _ ht) (by rw [map_pow,hs])
  let ok (i : ℕ) (u : integralRing hv) := 1 ≤ i → i ≤ m →
    t^i * f u = x i ∧ g T*g u = g T
  have hs' (i : ℕ) : ∃ u : integralRing hv, ok i u := by
    by_cases hi : 1 ≤ i ∧ i ≤ m
    · obtain ⟨u,hu,hu'⟩ := ratio_integral hv (pow_ne_zero _ ht) (hl i hi.1 hi.2)
      exact ⟨u,fun _ _ => ⟨hu,mul_approx hv T ht0 u hu'⟩⟩
    exact ⟨1,fun a b => (hi ⟨a,b⟩).elim⟩
  choose u hu using hs'
  have hx' (i : ℕ) (hi : 1 ≤ i) (h : i ≤ m) : f T ^ i * f (u i) = x i :=
    (hu i hi h).1
  have ht2 : g T ^ 2 = 0 := by
    rw [← map_pow]
    apply (in_cutoff hv ht0 _).mpr
    change v (t^2) < v t
    rw [sq]
    exact shrink ht ht1
  have hp' : ((2*m+1:ℕ) : _)*g T = 0 := by
    rw [← map_natCast g,← map_mul]
    apply (in_cutoff hv ht0 _).mpr
    change v (((2*m+1:ℕ):K)*t) < v t
    rw [map_mul]
    exact mul_lt_of_lt_one_left ht0 hp
  have hb' : f T^(2*m+1)*f b = d := hb
  apply compute_ratio f (Subring.subtype_injective _) g (t := T) ht hm ht2
    (mul_approx hv T ht0 b hb1) hp' u
  · apply Subring.subtype_injective (integralRing hv)
    have ha := hx' 1 le_rfl (by omega)
    rw [pow_one,hx] at ha
    change f (u 1) = f 1
    rw [map_one]
    exact mul_left_cancel₀ ht (ha.trans (mul_one t).symm)
  · exact fun i a b => (hu i a b).2
  · intro i hi hi'
    rw [hb',hx' i (by omega) hi',hx' (i-1) (by omega) (by omega)]
    split
    · subst i
      have ha := hr m (by omega) le_rfl
      rwa [hc] at ha
    · rw [hx' (i+1) (by omega) (by omega)]
      exact hr i hi hi'
  · rw [hb',hx' m (by omega) le_rfl,hx' (m-1) (by omega) (by omega)]
    exact he

end
end LocalOrbit

namespace LocalOrbit
noncomputable section
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)

include hv in
lemma residual_shell [CharZero K] [IsAlgClosed K] {m : ℕ} (hm3 : 3 ≤ m)
    {d : K} (hd : d ≠ 0) (h1 : v d < 1) (ε : ℝ) (he0 : 0 < ε)
    (hp : v ((2*m+1:ℕ):K) < 1) (hdε : v d ≤ ε^(2*m+1)) :
    let r := 1+1728*d
    ∃ u : ℕ → K, Near v ε ((-(u 1+1)/12) ^ (2*m+1)) d ∧
    u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
    4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
      (u (i+1) + u (i-1)) * (u i - u 1)^2 =
        2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
    u (m+1) = u m := by
  have hm : 2 ≤ m := by omega
  obtain ⟨t,h,hc⟩ := exists_collision hv hm hd h1
  obtain ⟨h0,ht,_⟩ := shell hd h1 h (by omega)
  have hd' := (denominator hv hd h1 h (by omega)).ne hv
  have hx (i : ℕ) (hi : 2 ≤ i) (hl : i ≤ m) : t ≠ iter d t i := by
    have he := iter_leading hv hm hd h1 h i (by omega) hl
    have hh : v (iter d t i) < v t := by
      rw [he.size hv,map_pow]
      simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ (v.pos h0) ht (show 1 < i by omega)
    exact fun he' => hh.ne' (congrArg v he')
  have hy (i : ℕ) (hi : 1 ≤ i) (hl : i ≤ m) : iter d t i ≠ 0 :=
    (iter_leading hv hm hd h1 h i hi hl).ne hv
  obtain ⟨ha,hb⟩ := iter_recurrence hm hd' hx hy hc
  obtain ⟨h₂,h₃⟩ := shift_double hd'
  refine ⟨fun i => shift (iter d t i),?_,h₂,h₃,?_,congrArg shift hb⟩
  · change Near v ε ((-(shift t + 1)/12) ^ (2*m+1)) d
    have htε : v t ≤ ε :=
      (pow_le_pow_iff_left₀ (v.nonneg _) he0.le (by omega : 2*m+1 ≠ 0)).mp (h.trans_le hdε)
    have hnear := final_close hv hm hd h1 h
    rw [hc,zero_add] at hnear
    have hprec := ratio_criterion hv hm3 h0 ht hp h hnear (iter d t) rfl
      (iter_leading hv hm hd h1 h) ha hb (sub_eq_zero.mp hc)
    rw [show -(shift t + 1)/12 = t by unfold shift; ring]
    exact lt_of_lt_of_le hprec (mul_le_mul_of_nonneg_left htε (v.nonneg _))
  · intro i hi hl
    exact ⟨fun he => (hx _ hi hl) (shift_inj he.symm),shift_sum (ha _ hi hl)⟩

end
end LocalOrbit

namespace LocalOrbit
noncomputable section
open scoped Classical


lemma near_j {v : AbsoluteValue (AlgebraicClosure ℚ) ℝ} (hv : IsNonarchimedean v) {ε : ℝ} (he : ε ≤ 1)
    {j x d : (AlgebraicClosure ℚ)} (hd : d ≠ 0) (hdε : v d < ε)
    (hjd : d = (j-1728)⁻¹) (hx : Near v ε x d) :
    Near v ε x (j⁻¹) := by
  have he0 := (v.nonneg _).trans_lt hdε
  have ht : Near v ε (1 + 1728 * d) 1 := by
    apply (identical one_ne_zero he0).plus hv
    rw [map_one,one_mul]
    exact int_small hv 1728 hdε
  have h₀ : Near v ε (j⁻¹) d := by
    have h := (identical hd he0).div hv ht he
    have h1 : j-1728 ≠ 0 := fun e => hd (by rw [hjd,e,inv_zero])
    have hj : j*d = 1+1728*d := by rw [hjd]; field_simp; ring
    rwa [div_one,← hj,div_mul_cancel_right₀ hd] at h
  unfold Near
  rw [(h₀.weak he).size hv,show x-j⁻¹ = (x-d)+(d-j⁻¹) by ring]
  exact sum_lt hv hx (by rw [map_sub_rev]; exact h₀)

lemma shell_bound {q p a : ℕ} [hq : Fact q.Prime] (hp : p.Prime) (ha : a ≠ 0)
    (hd : p ∣ a) :
    (q:ℝ)^(-(a:ℤ)) ≤ ‖(p:ℚ_[q])‖ ^ p := by
  rw [zpow_neg,zpow_natCast]
  have hq1 : 1 < (q:ℝ) := by exact_mod_cast hq.out.one_lt
  by_cases h : p = q
  · subst p
    rw [Padic.norm_p,inv_pow]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hq1.le (Nat.le_of_dvd (by omega) hd))
  · have hc := (Nat.coprime_primes hq.out hp).mpr (Ne.symm h)
    rw [Padic.norm_natCast_eq_one_iff.mpr hc,one_pow]
    exact (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 ha)).le

end
end LocalOrbit

namespace LocalOrbit
noncomputable section
open scoped Classical

lemma orbit_root {q : ℕ} [hq : Fact q.Prime] {v : AbsoluteValue (AlgebraicClosure ℚ) ℝ}
    (hv : IsNonarchimedean v)
    (hsize : ∀ r : ℚ, v (algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖(r : ℚ_[q])‖)
    (hfix : ∀ y : (AlgebraicClosure ℚ), (∀ σ ∈ fixingSize v, σ y = y) → ∃ z : ℚ_[q], ∀ (p : ℕ) (r : ℚ),
        v (y ^ p - algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖z ^ p - (r : ℚ_[q])‖)
    {p : ℕ} (hp : p.Prime) (hl : 2 < p) {r : ℚ} (hr : (r : ℚ_[q]) ≠ 0)
    (x : (AlgebraicClosure ℚ)) (hx : Near v ‖(p:ℚ_[q])‖ (x ^ p) (algebraMap ℚ (AlgebraicClosure ℚ) r))
    (hno : ¬ p ∣ (MulAction.orbit (fixingSize v) x).ncard) :
    ∃ z : ℚ_[q], z^p = (r:ℚ_[q]) := by
  by_cases h : p = q
  · subst p
    exact orbit_sharp hv hsize hfix hl hr x hx hno
  · have h₁ := Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hq.out hp).mpr (Ne.symm h))
    apply orbit_power hv hsize hfix hp hr x _ hno
    rwa [h₁,one_pow,← h₁]

lemma uniform_shell {q : ℕ} [hq : Fact q.Prime] {v : AbsoluteValue (AlgebraicClosure ℚ) ℝ}
    (hv : IsNonarchimedean v)
    (hsize : ∀ r : ℚ, v (algebraMap ℚ (AlgebraicClosure ℚ) r) = ‖(r : ℚ_[q])‖)
    {m : ℕ} (hm : 3 ≤ m) (hp : (2*m+1).Prime)
    {d : (AlgebraicClosure ℚ)} (hd : d ≠ 0) (h1 : v d < 1)
    (hdε : v d ≤ ‖((2*m+1:ℕ):ℚ_[q])‖^(2*m+1)) :
    let r := 1+1728*d
    ∃ u : ℕ → (AlgebraicClosure ℚ), Near v ‖((2*m+1:ℕ):ℚ_[q])‖ ((-(u 1+1)/12) ^ (2*m+1)) d ∧
    u 1 ^ 3 - 3*r*u 1 - 2*r ≠ 0 ∧
    4*(u 1 ^ 3 - 3*r*u 1 - 2*r)*(u 2 + 2*u 1) = 9*(u 1 ^ 2 - r)^2 ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ m → u i ≠ u 1 ∧
      (u (i+1) + u (i-1)) * (u i - u 1)^2 =
        2*u i*u 1*(u i+u 1) - 6*r*(u i+u 1) - 8*r) ∧
    u (m+1) = u m := by
  by_cases h : 2*m+1 = q
  · refine residual_shell hv hm hd h1 _ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) ?_ hdε
    have ht := hsize (q:ℚ)
    rw [map_natCast,Rat.cast_natCast] at ht
    rw [h,ht]
    exact Padic.norm_p_lt_one
  · have h₁ := Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hq.out hp).mpr (Ne.symm h))
    rw [h₁]
    exact accurate_shell hv (by omega) hd le_rfl zero_lt_one (by rwa [one_pow])

end
end LocalOrbit

namespace LocalOrbit
noncomputable section
open TorsionPlanes
open scoped Classical
open SerreUniformity WeierstrassCurve Affine
open scoped Classical

/-- A prime-to-p image forces j to be a p-th power in each completion
where it has a pole. This includes q = p, even for a pole of order p. -/
lemma j_local_power (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j ∉ cmJInvariants) {p : ℕ} (hp : p.Prime) (hl : 6 < p)
    (q : ℕ) [Fact q.Prime] (ha : padicValNat q E.j.den ≠ 0)
    {G : Type} [Group G] (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* G)
    (hr : ∀ σ, ρ σ = 1 → ∀ P : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type), Point.map (W' := E) σ.toAlgHom P.val = P.val)
    (hno : ¬p ∣ Nat.card ρ.range) :
    ∃ z : ℚ_[q], z^p = (E.j:ℚ_[q]) := by
  have hap : p ∣ padicValNat q E.j.den := by
    by_contra h
    exact hno (local_divides E hj hp (by omega) q h ρ hr)
  obtain ⟨m,rfl⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨v,hv,hq,hfix⟩ := lift_power_abs q
  let d := (algebraMap ℚ (AlgebraicClosure ℚ) E.j - 1728)⁻¹
  obtain ⟨hd,h1,he⟩ := parameter_size q v hv hq (j := E.j) ha
  have hm : 2 ≤ m := by omega
  have hsize := he.trans_le (shell_bound hp ha hap)
  obtain ⟨u,hu,hseq⟩ := uniform_shell hv hq (by omega) hp hd h1 hsize
  have hj' : 1+1728*d = algebraMap ℚ (AlgebraicClosure ℚ) E.j / (algebraMap ℚ (AlgebraicClosure ℚ) E.j - 1728) := by
    have hn : algebraMap ℚ (AlgebraicClosure ℚ) E.j - 1728 ≠ 0 := fun hz => hd (by rw [hz,inv_zero])
    dsimp only [d]
    field_simp
    ring
  rw [show 1+1728*(algebraMap ℚ (AlgebraicClosure ℚ) E.j - 1728)⁻¹ = _ from hj'] at hseq
  obtain ⟨s,hs,h4,h6,hs'⟩ := rational_normalization E hj
  have hWE : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  obtain ⟨P,hP,hP',hx⟩ := point_of_seq s _ h4 h6 hs m hm u hseq
  have hn : E.j ≠ 0 := by
    intro hz
    exact ha (by simp [hz])
  have hε : ‖((2*m+1:ℕ):ℚ_[q])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  have hdε : v d < ‖((2*m+1:ℕ):ℚ_[q])‖ := by
    rcases hε.eq_or_lt with hh | hh
    · rwa [hh]
    apply hsize.trans_lt
    simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀
      (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero : ((2*m+1:ℕ):ℚ_[q]) ≠ 0)) hh
      (by omega : 1 < 2*m+1)
  have ht := near_j hv hε hd hdε (j := algebraMap ℚ (AlgebraicClosure ℚ) E.j) rfl hu
  rw [← map_inv₀] at ht
  have hn' : ((E.j⁻¹:ℚ):ℚ_[q]) ≠ 0 := by exact_mod_cast inv_ne_zero hn
  suffices ho : ¬(2*m+1) ∣ (MulAction.orbit (fixingSize v) (-(u 1+1)/12)).ncard by
    obtain ⟨z,hz⟩ := orbit_root hv hq hfix hp (by omega) hn' _ ht ho
    exact ⟨z⁻¹,by rw [inv_pow,hz,Rat.cast_inv,inv_inv]⟩
  intro hdiv
  refine hno (hdiv.trans (orbit_dvd_image ρ _ ?_ _))
  intro σ hσ
  have hk := hr σ hσ ⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr hP'⟩
  change Point.map (W' := E) σ.toAlgHom P = P at hk
  rw [← hx,map_div₀,map_neg,map_add,map_one,map_ofNat,map_mul,map_add,map_mul,map_ofNat,
    (hs' σ).1,(hs' σ).2,xrep_galois E σ,hk]

end
end LocalOrbit

namespace LocalOrbit
noncomputable section

lemma numerator_root {p q : ℕ} (hp : p.Prime) [hq : Fact q.Prime] {j : ℚ}
    (ha : q ∣ j.den) {a : ℕ} (hden : j.den = a^p)
    {z : ℚ_[q]} (hz : z^p = (j:ℚ_[q])) :
    ∃ u : ℤ_[q], u^p = j.num ∧ IsUnit u := by
  have hn : ¬ q ∣ j.num.natAbs := hq.out.coprime_iff_not_dvd.mp
    (j.reduced.symm.coprime_dvd_left ha)
  have he : (z * a)^p = (j.num:ℚ_[q]) := by
    rw [mul_pow,hz,← Nat.cast_pow,← hden,Rat.cast_def,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr j.den_ne_zero)]
  have hn' : ‖(j.num:ℚ_[q])‖ = 1 := by
    apply le_antisymm (Padic.norm_int_le_one _)
    exact not_lt.mp (fun h => hn (Int.natCast_dvd.mp (Padic.norm_intCast_lt_one_iff.mp h)))
  have hu : ‖z*a‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.ne_zero).mp
    rw [← norm_pow,he,hn',one_pow]
  let u : ℤ_[q] := ⟨z*a,hu.le⟩
  refine ⟨u,?_,PadicInt.isUnit_iff.mpr hu⟩
  apply Subtype.ext
  rw [PadicInt.coe_pow,PadicInt.coe_intCast]
  exact he

lemma unit_test {q : ℕ} [hq : Fact q.Prime] {p : ℕ} {b : ℤ}
    {u : ℤ_[q]} (hu : u^p = b) (hs : IsUnit u)
    {n k : ℕ} (hn : 0 < n) (hk : p*k = q^(n-1)*(q-1)) :
    (b:ZMod (q^n))^k = 1 := by
  let f := PadicInt.toZModPow (p := q) n
  have h' := ZMod.pow_totient (hs.map f).unit
  have he : (f u)^((q^n).totient) = 1 :=
    by simpa only [Units.val_pow_eq_pow_val,Units.val_one,IsUnit.unit_spec] using congrArg Units.val h'
  rw [Nat.totient_prime_pow hq.out hn,← hk,pow_mul,← map_pow,hu,map_intCast] at he
  exact he

end
end LocalOrbit

namespace LocalOrbit
noncomputable section
open TorsionPlanes
open scoped Classical
open SerreUniformity WeierstrassCurve Affine
open scoped Classical

/-- Necessary congruences at all denominator primes of a prime-to-p image.
The test at q = p is a congruence modulo p². -/
lemma prime_free_congruences (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : E.j ∉ cmJInvariants) {p : ℕ} (hp : p.Prime) (hl : 6 < p)
    {G : Type} [Group G] (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* G)
    (hr : ∀ σ, ρ σ = 1 → ∀ P : (AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) : Type), Point.map (W' := E) σ.toAlgHom P.val = P.val)
    (hno : ¬p ∣ Nat.card ρ.range) :
    (∃ a : ℕ, E.j.den = a^p) ∧
    (p ∣ E.j.den → (E.j.num : ZMod (p^2))^(p-1) = 1) ∧
    (∀ q : ℕ, q.Prime → q ∣ E.j.den → p ∣ q-1 →
      (E.j.num : ZMod q)^((q-1)/p) = 1) := by
  obtain ⟨a,ha⟩ := (power_or_divides E hj hp (by omega) ρ hr).resolve_right hno
  have root (q : ℕ) [Fact q.Prime] (h : q ∣ E.j.den) :
      ∃ u : ℤ_[q], u^p = E.j.num ∧ IsUnit u := by
    obtain ⟨z,hz⟩ := j_local_power E hj hp hl q
      ((dvd_iff_padicValNat_ne_zero E.j.den_ne_zero).mp h) ρ hr hno
    exact numerator_root hp h ha hz
  refine ⟨⟨a,ha⟩,?_,?_⟩
  · intro h
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u,hu,hs⟩ := root p h
    exact unit_test hu hs (by decide) (by simp)
  · intro q hq h hd
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨u,hu,hs⟩ := root q h
    have hf := unit_test hu hs (n := 1) (k := (q-1)/p)
      (by decide) (by simpa using Nat.mul_div_cancel' hd)
    rw [pow_one] at hf
    exact hf

end
end LocalOrbit

theorem OMA.solution : OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro E _ hj p hp h G _ ρ hr hno
  exact LocalOrbit.prime_free_congruences E hj hp (by omega) ρ hr hno

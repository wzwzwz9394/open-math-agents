import OMAStatements.S_mo_244299

-- Problem: Is it clear that y³ = f(x) has bad reduction at 3?
-- Source: https://mathoverflow.net/questions/244299
-- Credit: @PythonProgrammer77

/-!
# Bad reduction at three for pure cubic curves

The key geometric input is the regular differential dx/(3y²). We work
with its reciprocal derivation, using dual numbers. Every valuation
trivial on the rationals admits a regular element whose derivative
has regular inverse. Normalize on finitely many étale charts by a
common power of three. Some vertical generic point then gives a residue
derivation with no zero, by properness. In particular its residue field
is transcendental and cannot be rational over any finite field.

The arithmetic inputs are a ruled residue theorem for the rational
function field and a direct Newton estimate on the pure cubic extension.
They force precisely the excluded alternatives for the residue field.

This uses the valuation strategy of Harry-Jing and the decomposition of
the problem in PR 358802. The irreducibility and characteristic-three
field lemmas at the end are adapted from that reduction.
-/

section
/-!
# Residues of a pure cubic extension at an unramified prime over three

For MathOverflow 244299 by @PythonProgrammer77 and Codex.
Motivated by @Harry-Jing's valuation argument and @csjune's reduction.
Use a direct Newton estimate when the residue of the normalized cubic
generator is in the base. Otherwise the residues of the three basis
elements are independent and no cancellation of negative orders occurs.
-/
open Polynomial IsLocalRing IsDiscreteValuationRing
noncomputable section
namespace CubicPlace
section
/-- A root of X³-c over a field of characteristic 3 satisfies no
quadratic relation over the field unless the root itself lies there. -/
lemma independent {k l : Type*} [Field k] [Field l] (f : k →+* l)
    (h3 : (3:l) = 0) (u : l) (hc : u^3 ∈ Set.range f) (hu : u ∉ Set.range f)
    (a b c : k) (e : f a + f b * u + f c * u^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨d,hd⟩ := hc
  have lin (x y : k) (h : f x + f y*u = 0) : x = 0 ∧ y = 0 := by
    by_cases hy : y = 0
    · subst y
      simp at h
      exact ⟨f.injective (by simpa using h),rfl⟩
    have hn : f y ≠ 0 := (map_ne_zero_iff f f.injective).mpr hy
    exact (hu ⟨-x/y,by rw [map_div₀,map_neg,div_eq_iff hn,mul_comm u];linear_combination -h⟩).elim
  by_cases he : c = 0
  · subst c
    have h := lin a b (by simpa using e)
    exact ⟨h.1,h.2,rfl⟩
  have h := lin (c^2*d-b*a) (c*a-b^2) (by
    simp only [map_sub,map_mul,map_pow,hd]
    linear_combination (f c*u-f b)*e)
  have heq : f c*f a = (f b)^2 := by rw [← map_mul,← map_pow,sub_eq_zero.mp h.2]
  have hz : (f c*u-f b)^2 = 0 := by
    linear_combination f c*e - heq - f c*f b*u*h3
  have hn : f c ≠ 0 := (map_ne_zero_iff f f.injective).mpr he
  exact (hu ⟨b/c,by rw [map_div₀,div_eq_iff hn,mul_comm u]
                    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hz)).symm⟩).elim
end

section
variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]

omit [IsDomain A] [IsLocalRing A] in
lemma threeMem (B : Subring A) : (3:A) ∈ B := by
  rw [show (3:A) = 1+1+1 by ring]
  exact B.add_mem (B.add_mem B.one_mem B.one_mem) B.one_mem

omit [IsDomain A] in
lemma threeResidue (hm : IsLocalRing.maximalIdeal A = Ideal.span {(3:A)}) :
    (3 : ResidueField A) = 0 := by
  have h : (3:A) ∈ IsLocalRing.maximalIdeal A := hm.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  simpa only [map_ofNat] using (residue_eq_zero_iff _).mpr h

omit [IsDomain A] in
lemma divide (hm : IsLocalRing.maximalIdeal A = Ideal.span {(3:A)}) (a : A) (ha : residue A a = 0) :
    ∃ b, a = 3*b := by
  rw [residue_eq_zero_iff,hm,Ideal.mem_span_singleton] at ha
  exact ha

/-- Hensel approximation even though the derivative vanishes in the residue
field. A first approximation modulo 3 makes the quadratic error small enough. -/
lemma refineUnit (hm : IsLocalRing.maximalIdeal A = Ideal.span {(3:A)}) (h3 : (3:A) ≠ 0)
    (B : Subring A) (sat : ∀ x y : A, x ∈ B → x ≠ 0 → x*y ∈ B → y ∈ B)
    (u : A) (hu : IsUnit u) (hc : u^3 ∈ B)
    (h : ∃ a ∈ B, residue A a = residue A u) (n : ℕ) :
    ∃ a ∈ B, ∃ b, u = a + 3^(n+1)*b := by
  induction n with
  | zero =>
    obtain ⟨a,ha,e⟩ := h
    obtain ⟨b,hb⟩ := divide hm (u-a) (by rw [map_sub,e,sub_self])
    exact ⟨a,ha,b,by rw [pow_one,← hb];ring⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb⟩ := ih
    have hua : IsUnit a := by
      apply (residue_ne_zero_iff_isUnit _).mp
      have hz := (residue_ne_zero_iff_isUnit _).mpr hu
      rw [hb,map_add,map_mul,map_pow,map_ofNat,threeResidue hm,zero_pow (by omega),
        zero_mul,add_zero] at hz
      exact hz
    obtain ⟨c,he⟩ : a^2 ∣ (3:A)^n*b^2*(a+3^n*b) := (hua.pow 2).dvd
    refine ⟨u + 3^(n+1+1)*c,?_, -c,by ring⟩
    apply sat (3*a^2) _ (B.mul_mem (threeMem B) (B.pow_mem ha _))
      (mul_ne_zero h3 (pow_ne_zero _ hua.ne_zero))
    have eq : 3*a^2*(u + 3^(n+1+1)*c) = u^3 + (a^3+a^3) := by
      rw [hb]
      simp only [pow_succ (3:A)]
      linear_combination -27*(3:A)^n*he
    rw [eq]
    exact B.add_mem hc (B.add_mem (B.pow_mem ha _) (B.pow_mem ha _))
end

section
variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
  {k : Type*} [Field k]

omit [IsDomain A] [IsLocalRing A] in
lemma cubeAdd {E : Type*} [Field E] (h : (3:E) = 0) (x y : E) :
    (x+y)^3 = x^3 + y^3 := by
  linear_combination (x*y*(x+y))*h

/-- Reduce a fraction with numerator quadratic in the cubic generator.
The proof works inside the given local domain, prior to choosing a
description of its fraction field. -/
lemma cubeResidue (hm : IsLocalRing.maximalIdeal A = Ideal.span {(3:A)}) (h3 : (3:A) ≠ 0)
    (B : Subring A) (sat : ∀ x y : A, x ∈ B → x ≠ 0 → x*y ∈ B → y ∈ B)
    (f : k →+* ResidueField A) (range : ∀ x, residue A x ∈ Set.range f ↔ ∃ a ∈ B, residue A a = residue A x)
    (u : A) (hu : IsUnit u) (hc : u^3 ∈ B)
    (x : A) (n : ℕ) (a b c : A) (ha : a ∈ B) (hb : b ∈ B) (hd : c ∈ B)
    (h : 3^n*x = a + b*u + c*u^2) :
    (residue A x)^3 ∈ Set.range f := by
  have ret (r : A) (hr : r ∈ B) := (range r).mpr ⟨r,hr,rfl⟩
  by_cases he : residue A u ∈ Set.range f
  · obtain ⟨v,hv,t,ht⟩ := refineUnit hm h3 B sat u hu hc ((range u).mp he) n
    let w := t * (b+c*(u+v))
    have hw : x - 3*w ∈ B := by
      apply sat (3^n) _ (B.pow_mem (threeMem B) _) (pow_ne_zero _ h3)
      have e : 3^n*(x-3*w) = a + b*v + c*v^2 := by
        unfold w
        linear_combination h + (b+c*(u+v))*ht
      rw [e]
      exact B.add_mem (B.add_mem ha (B.mul_mem hb hv)) (B.mul_mem hd (B.pow_mem hv _))
    have ex := ret _ hw
    rw [map_sub,map_mul,map_ofNat,threeResidue hm,zero_mul,sub_zero] at ex
    obtain ⟨r,hr⟩ := ex
    exact ⟨r^3,by rw [map_pow,hr]⟩
  have hc' := ret _ hc
  rw [map_pow] at hc'
  obtain ⟨d,hd'⟩ := hc'
  induction n generalizing a b c with
  | zero =>
    rw [pow_zero,one_mul] at h
    obtain ⟨r,hr⟩ := ret a ha
    obtain ⟨s,hs⟩ := ret b hb
    obtain ⟨t,ht⟩ := ret c hd
    refine ⟨r^3+s^3*d+t^3*d^2,?_⟩
    rw [h,map_add,map_add,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hd',hr,hs,ht,
      map_add,map_add,map_mul,map_mul,map_pow,cubeAdd (threeResidue hm),cubeAdd (threeResidue hm)]
    ring
  | succ n ih =>
    obtain ⟨r,hr⟩ := ret a ha
    obtain ⟨s,hs⟩ := ret b hb
    obtain ⟨t,ht⟩ := ret c hd
    have hh := congrArg (residue A) h
    rw [map_mul,map_pow,map_ofNat,threeResidue hm,zero_pow (by omega),zero_mul,map_add,
      map_add,map_mul,map_mul,map_pow,← hr,← hs,← ht] at hh
    obtain ⟨rfl,rfl,rfl⟩ := independent f (threeResidue hm) _ ⟨d,hd'⟩ he r s t hh.symm
    obtain ⟨a',ha'⟩ := divide hm a (hr.symm.trans (map_zero f))
    obtain ⟨b',hb'⟩ := divide hm b (hs.symm.trans (map_zero f))
    obtain ⟨c',hc'⟩ := divide hm c (ht.symm.trans (map_zero f))
    subst a b c
    refine ih a' b' c' (sat _ _ (threeMem B) h3 ha) (sat _ _ (threeMem B) h3 hb)
      (sat _ _ (threeMem B) h3 hd) (mul_left_cancel₀ h3 ?_)
    rw [pow_succ] at h
    linear_combination h
end

section
variable {F K : Type*} [Field F] [Field K]

def restrictMap (R : ValuationSubring K) (f : F →+* K) : R.comap f →+* R :=
  (f.comp (R.comap f).subtype).codRestrict R (fun x => x.property)

instance restrictLocal (R : ValuationSubring K) (f : F →+* K) :
    IsLocalHom (restrictMap R f) where
  map_nonunit a ha := by
    obtain ⟨b,hb⟩ := ha.exists_right_inv
    have hh : f a * (b:K) = 1 := congrArg (fun x : R => x.val) hb
    have inv : f (a.val⁻¹) = (b:K) := by
      rw [map_inv₀]
      exact inv_eq_of_mul_eq_one_right hh
    refine isUnit_iff_exists_inv.mpr ⟨⟨a.val⁻¹,ValuationSubring.mem_comap.mpr
      (inv.symm ▸ b.property)⟩,Subtype.ext ?_⟩
    change a.val*a.val⁻¹ = 1
    apply f.injective
    rw [map_mul,inv,map_one,hh]

lemma restrictResidue (R : ValuationSubring K) (f : F →+* K) (x : R) :
    residue R x ∈ Set.range (ResidueField.map (restrictMap R f)) ↔
    ∃ a ∈ f.fieldRange.toSubring.comap R.subtype, residue R a = residue R x := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨t,rfl⟩ := residue_surjective y
    rw [ResidueField.map_residue] at hy
    exact ⟨restrictMap R f t,show f t ∈ f.fieldRange from ⟨_,rfl⟩,hy⟩
  · rintro ⟨a,ha,he⟩
    obtain ⟨t,ht⟩ := RingHom.mem_fieldRange.mp (show a.val ∈ f.fieldRange from ha)
    let y : R.comap f := ⟨t,ValuationSubring.mem_comap.mpr (ht.symm ▸ a.property)⟩
    have hy : restrictMap R f y = a := Subtype.ext ht
    exact ⟨residue _ y,by rw [ResidueField.map_residue,hy,he]⟩

lemma saturated (R : ValuationSubring K) (E : Subfield K) (x y : R)
    (hx : x ∈ E.toSubring.comap R.subtype) (h : x ≠ 0) (hxy : x*y ∈ E.toSubring.comap R.subtype) :
    y ∈ E.toSubring.comap R.subtype := by
  have hn : R.subtype x ≠ 0 := fun e => h (Subtype.ext e)
  have hm : R.subtype (x*y) / R.subtype x ∈ E := E.div_mem hxy hx
  rw [map_mul,mul_div_cancel_left₀ _ hn] at hm
  exact hm
end

section
variable {K : Type*} [Field K] (R : ValuationSubring K) [IsDiscreteValuationRing R]

lemma clearThree (hm : IsLocalRing.maximalIdeal R = Ideal.span {(3:R)}) (x : K) :
    ∃ n : ℕ, (3:K)^n*x ∈ R := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective R x
  have hirr := (irreducible_iff_uniformizer _).mpr hm
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hb) hirr
  have hz : R.subtype (u.val*3^n) ≠ 0 := fun e => nonZeroDivisors.ne_zero hb (Subtype.ext e)
  refine ⟨n,?_⟩
  change R.subtype a / R.subtype (u.val*3^n) = x at h
  have e : (3:K)^n*x = R.subtype (a * (↑(u⁻¹) : R)) := by
    rw [← h,← mul_div_assoc,div_eq_iff hz,← map_mul]
    rw [show a * (↑(u⁻¹) : R) * (u.val*3^n) = 3^n*a by
      rw [← mul_assoc, mul_assoc a,Units.inv_mul, mul_one,mul_comm]]
    rw [map_mul,map_pow,map_ofNat]
  rw [e]
  exact (a * (↑(u⁻¹) : R)).property

lemma normalize (hm : IsLocalRing.maximalIdeal R = Ideal.span {(3:R)}) (h3 : (3:K) ≠ 0)
    (E : Subfield K) (y : K) (hy : y^3 ∈ E) :
    ∃ u : R, IsUnit u ∧ R.subtype u ^ 3 ∈ E ∧ ∃ c ∈ E, y = c*R.subtype u := by
  by_cases hz : y = 0
  · exact ⟨1,isUnit_one,by simp,0,E.zero_mem,by simp [hz]⟩
  obtain ⟨n,hn⟩ := clearThree R hm y
  let v : R := ⟨_,hn⟩
  have hv : v ≠ 0 := fun e => mul_ne_zero (pow_ne_zero n h3) hz (congrArg R.subtype e)
  obtain ⟨m,u,hu⟩ := eq_unit_mul_pow_irreducible hv ((irreducible_iff_uniformizer _).mpr hm)
  have e : (3:K)^n*y = R.subtype u.val*3^m := by
    change R.subtype v = _
    rw [hu,map_mul,map_pow,map_ofNat]
  have hE : (3:K) ∈ E := threeMem E.toSubring
  refine ⟨u.val,u.isUnit,?_,3^m/3^n,E.div_mem (E.pow_mem hE _) (E.pow_mem hE _),?_⟩
  · have he : R.subtype u.val = 3^n*y/3^m := (eq_div_iff (pow_ne_zero _ h3)).mpr e.symm
    rw [he,div_pow,mul_pow]
    exact E.div_mem (E.mul_mem (E.pow_mem (E.pow_mem hE _) _) hy) (E.pow_mem (E.pow_mem hE _) _)
  · rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ h3),mul_comm y,e,mul_comm]
end

section
variable {F K : Type*} [Field F] [Field K] (R : ValuationSubring K) [IsDiscreteValuationRing R]

lemma clearAll (hm : IsLocalRing.maximalIdeal R = Ideal.span {(3:R)}) (E : Subfield K)
    (a b c : K) (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) :
    ∃ n : ℕ, ∀ x ∈ ({a,b,c} : Set K), ∃ y : R, R.subtype y ∈ E ∧ R.subtype y = 3^n*x := by
  obtain ⟨i,hi⟩ := clearThree R hm a
  obtain ⟨j,hj⟩ := clearThree R hm b
  obtain ⟨k,hk⟩ := clearThree R hm c
  let n := i+j+k
  have lift (x : K) (hx : x ∈ E) (l : ℕ) (hl : l ≤ n) (h : 3^l*x ∈ R) :
      ∃ y : R, R.subtype y ∈ E ∧ R.subtype y = 3^n*x := by
    have h' : 3^n*x ∈ R := by
      have ht : (3:K) ∈ R := threeMem R.toSubring
      rw [← Nat.sub_add_cancel hl,pow_add,mul_assoc]
      exact R.toSubring.mul_mem (R.toSubring.pow_mem ht _) h
    exact ⟨⟨_,h'⟩,E.mul_mem (E.pow_mem (show (3:K) ∈ E from threeMem E.toSubring) n) hx,rfl⟩
  refine ⟨n,?_⟩
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl
  · exact lift x ha i (by unfold n;omega) hi
  · exact lift x hb j (by unfold n;omega) hj
  · exact lift x hc k (by unfold n;omega) hk

/-- At any DVR with uniformizer 3, the residue field of a pure
cubic field extension is purely inseparable of exponent at most one. -/
theorem pureCubic (f : F →+* K)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {(3:R)})
    (y : K) (hy : y^3 ∈ f.fieldRange)
    (gen : ∀ x : K, ∃ a ∈ f.fieldRange, ∃ b ∈ f.fieldRange, ∃ c ∈ f.fieldRange,
      x = a + b*y + c*y^2) :
    ∀ z : ResidueField R, z^3 ∈ Set.range (ResidueField.map (restrictMap R f)) := by
  have h3 := ((irreducible_iff_uniformizer _).mpr hm).ne_zero
  have hn : (3:K) ≠ 0 := by
    intro e
    apply h3
    apply Subtype.ext
    change R.subtype 3 = R.subtype 0
    rw [map_ofNat,e,map_zero]
  obtain ⟨u,hu,hc,d,hd,rfl⟩ := normalize R hm hn _ y hy
  intro z
  obtain ⟨x,rfl⟩ := residue_surjective z
  obtain ⟨a,ha,b,hb,c,hc',he⟩ := gen (R.subtype x)
  let E := f.fieldRange
  obtain ⟨n,h⟩ := clearAll R hm E a (b*d) (c*d^2) ha (E.mul_mem hb hd)
    (E.mul_mem hc' (E.pow_mem hd _))
  obtain ⟨r,hr,er⟩ := h a (by simp)
  obtain ⟨s,hs,es⟩ := h (b*d) (by simp)
  obtain ⟨t,ht,et⟩ := h (c*d^2) (by simp)
  refine cubeResidue hm h3 _ (saturated R E) _ (restrictResidue R f) u hu ?_ x n r s t hr hs ht ?_
  · change R.subtype (u^3) ∈ E
    rw [map_pow]
    exact hc
  · apply Subtype.ext
    change R.subtype (3^n*x) = R.subtype (r+s*u+t*u^2)
    simp only [map_mul,map_pow,map_ofNat,map_add,er,es,et,he]
    ring
end

section
lemma cubicRep {K : Type*} [Field K] (E : Subfield K) (y : K) (hy : y^3 ∈ E)
    (x : K) (hx : x ∈ Algebra.adjoin E ({y} : Set K)) :
    ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E, x = a + b*y + c*y^2 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p,rfl⟩ := hx
  induction p using Polynomial.induction_on with
  | C a =>
    exact ⟨a.val,a.property,0,E.zero_mem,0,E.zero_mem,by simp;rfl⟩
  | add p q hp hq =>
    obtain ⟨a,ha,b,hb,c,hc,h⟩ := hp
    obtain ⟨d,hd,e,he,f,hf,h'⟩ := hq
    refine ⟨a+d,E.add_mem ha hd,b+e,E.add_mem hb he,c+f,E.add_mem hc hf,?_⟩
    rw [map_add,h,h']
    ring
  | monomial n a ih =>
    obtain ⟨b,hb,c,hc,d,hd,h⟩ := ih
    refine ⟨d*y^3,E.mul_mem hd hy,b,hb,c,hc,?_⟩
    rw [pow_succ,← mul_assoc,map_mul,h,show (aeval y : E[X] →ₐ[E] K).toRingHom X = y from aeval_X y]
    ring

/-- Pass from the polynomial presentation to a cubic field over the
rational function field. The domain condition suffices here. -/
lemma cubicEmbedding {D F K : Type*} [CommRing D] [IsDomain D]
    [Field F] [Algebra D F] [IsFractionRing D F] (g : D)
    [IsDomain (AdjoinRoot (X^3 - C g))] [Field K]
    [Algebra (AdjoinRoot (X^3 - C g)) K] [IsFractionRing (AdjoinRoot (X^3 - C g)) K] :
    ∃ (f : F →+* K) (y : K), y^3 ∈ f.fieldRange ∧
      ∀ x : K, ∃ a ∈ f.fieldRange, ∃ b ∈ f.fieldRange, ∃ c ∈ f.fieldRange,
        x = a + b*y + c*y^2 := by
  let p := X^3 - C g
  let i := algebraMap (AdjoinRoot p) K
  let j := i.comp (AdjoinRoot.of p)
  have hinj : Function.Injective j := (IsFractionRing.injective _ K).comp
    (AdjoinRoot.of.injective_of_degree_ne_zero (f := p) (by
      rw [show p = _ from rfl,degree_X_pow_sub_C (by decide : 0 < 3)]
      norm_num))
  let f : F →+* K := IsFractionRing.lift hinj
  let E := f.fieldRange
  let y := i (AdjoinRoot.root p)
  have hj (a : D) : i (AdjoinRoot.of p a) ∈ E := RingHom.mem_fieldRange.mpr
    ⟨algebraMap D F a,IsFractionRing.lift_algebraMap hinj a⟩
  have hy : y^3 ∈ E := by
    have eq := AdjoinRoot.mk_self (f := p)
    change AdjoinRoot.mk p (X^3 - C g) = 0 at eq
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at eq
    unfold y
    rw [← map_pow,eq]
    exact hj g
  let S := Algebra.adjoin E ({y} : Set K)
  have hS (x : AdjoinRoot p) : i x ∈ S := by
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      induction q using Polynomial.induction_on with
      | C a =>
        rw [AdjoinRoot.mk_C]
        exact S.algebraMap_mem (⟨_,hj a⟩ : E)
      | add q r hq hr =>
        rw [map_add,map_add]
        exact S.add_mem hq hr
      | monomial n a h =>
        rw [pow_succ (X : D[X]) n,← mul_assoc,map_mul,map_mul,AdjoinRoot.mk_X]
        exact S.mul_mem h (Algebra.subset_adjoin (Set.mem_singleton y))
  have hi : IsIntegral E y := IsIntegral.of_pow (by decide : 0 < 3)
    (show IsIntegral E (algebraMap E K (⟨_,hy⟩ : E)) from isIntegral_algebraMap)
  refine ⟨f,y,hy,fun x => cubicRep E y hy x ?_⟩
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (AdjoinRoot p) x
  rw [div_eq_mul_inv]
  exact S.mul_mem (hS a) ((IsIntegral.of_mem_of_fg S hi.fg_adjoin_singleton _ (hS b)).inv_mem (hS b))
end

section
/-- Specialization to the exact cubic equation of MO 244299. -/
theorem cubicPlace (f : ℚ[X]) [IsDomain (AdjoinRoot (X^3 - C f))] {K : Type*}
    [Field K] [Algebra (AdjoinRoot (X^3 - C f)) K] [IsFractionRing (AdjoinRoot (X^3 - C f)) K]
    (R : ValuationSubring K) [IsDiscreteValuationRing R]
    (h : ∃ h3 : (3:K) ∈ R, IsLocalRing.maximalIdeal R = Ideal.span {⟨3,h3⟩}) :
    ∃ (V : ValuationSubring (RatFunc ℚ)), (3 : RatFunc ℚ) ∈ V ∧ (3 : RatFunc ℚ)⁻¹ ∉ V ∧
      ∃ φ : ResidueField V →+* ResidueField R, ∀ z : ResidueField R, z ^ 3 ∈ Set.range φ := by
  obtain ⟨h3,hm⟩ := h
  have hc : (⟨3,h3⟩ : R) = 3 := Subtype.ext (show (3:K) = R.subtype 3 from (map_ofNat _ _).symm)
  rw [hc] at hm
  obtain ⟨g,y,hy,hgen⟩ := cubicEmbedding (F := RatFunc ℚ) (K := K) f
  refine ⟨R.comap g,ValuationSubring.mem_comap.mpr (by rw [map_ofNat];exact h3),?_,
    ResidueField.map (restrictMap R g),pureCubic R g hm y hy hgen⟩
  rw [ValuationSubring.mem_comap,map_inv₀,map_ofNat]
  intro hdis
  have hne := (irreducible_iff_uniformizer _).mpr hm
  apply hne.not_isUnit
  refine isUnit_iff_exists_inv.mpr ⟨⟨_,hdis⟩,Subtype.ext ?_⟩
  have hn : (3:K) ≠ 0 := by
    intro hz
    apply hne.ne_zero
    rw [← hc]
    exact Subtype.ext hz
  change R.subtype (3*⟨_,hdis⟩) = R.subtype 1
  rw [map_mul,map_ofNat,map_one]
  exact mul_inv_cancel₀ hn
end

end CubicPlace
end
end

section
/-!
# Ruled residue theorem over the rationals at 3

For MO 244299 by @PythonProgrammer77 and Codex. This proves the
special case of the Nagata–Ohm theorem needed in @csjune's reduction.
Use a rational function of least degree with transcendental residue.
Taking powers of X below this degree gives a basis over the field
generated by the chosen function. Dividing by a largest coefficient
and comparing residues proves that every algebraic constant has a
representative in the corresponding finite-dimensional vector space.
-/
open IsLocalRing Polynomial IntermediateField
noncomputable section
namespace Ruled
section
lemma threeChar (V : ValuationSubring (RatFunc ℚ)) (h : (3:(RatFunc ℚ))⁻¹ ∉ V) : CharP (ResidueField V) 3 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
  have h₀ : (3:V) ∈ maximalIdeal V := by
    rw [← ValuationSubring.coe_mem_nonunits_iff,ValuationSubring.mem_nonunits_iff_or]
    right
    change (V.subtype 3)⁻¹ ∉ V
    rw [map_ofNat]
    exact h
  have he := (residue_eq_zero_iff _).mpr h₀
  simpa only [map_ofNat,Nat.cast_ofNat] using he

lemma integerRoot {L : Type*} [Field L] [Algebra (ZMod 3) L] {x : L} (h : IsAlgebraic (ZMod 3) x) :
    ∃ p : ℤ[X], (∃ i : ℕ, ¬ (3:ℤ) ∣ p.coeff i) ∧ eval₂ (Int.castRingHom L) x p = 0 := by
  obtain ⟨q,hq,e⟩ := h
  obtain ⟨p,rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod 3))
    (ZMod.ringHom_surjective _) q
  refine ⟨p,?_,?_⟩
  · by_contra! h
    apply hq
    ext i
    rw [coeff_map,coeff_zero,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h i
  · rw [aeval_def,eval₂_map] at e
    rwa [show (algebraMap (ZMod 3) L).comp (Int.castRingHom (ZMod 3)) = Int.castRingHom L by ext z;simp] at e

lemma rationalResidue (V : ValuationSubring (RatFunc ℚ)) [Algebra (ZMod 3) (ResidueField V)]
    (x : V) (q : ℚ) (h : x.val = algebraMap ℚ (RatFunc ℚ) q) :
    residue V x ∈ Set.range (algebraMap (ZMod 3) (ResidueField V)) := by
  have he : (q.den:V) * x = q.num := by
    apply Subtype.ext
    change V.subtype (q.den*x) = V.subtype q.num
    rw [map_mul,map_natCast,map_intCast,show V.subtype x = _ from h]
    rw [← map_natCast (algebraMap ℚ (RatFunc ℚ)),← map_mul,← map_intCast (algebraMap ℚ (RatFunc ℚ))]
    rw [Rat.den_mul_eq_num]
  have e := congrArg (residue V) he
  rw [map_mul,map_natCast,map_intCast] at e
  have hn : (q.den : ResidueField V) ≠ 0 := by
    intro hd
    rw [hd,zero_mul] at e
    obtain ⟨a,b,h⟩ := Rat.isCoprime_num_den q
    have t := congrArg (Int.castRingHom (ResidueField V)) h
    simp only [map_add,map_mul,map_one,Int.coe_castRingHom,Int.cast_natCast,e.symm,hd,
      mul_zero,zero_add] at t
    exact zero_ne_one t
  exact ⟨q.num/(q.den:(ZMod 3)),by rw [map_div₀,map_intCast,map_natCast,div_eq_iff hn,mul_comm,e]⟩
end

section
variable {ι : Type*} (V : ValuationSubring (RatFunc ℚ))

/-- Divide a finite list by a member of largest absolute value. -/
lemma scale (s : Finset ι) (a : ι → (RatFunc ℚ)) (i : ι) (hi : i ∈ s) (h : a i ≠ 0) :
    ∃ j ∈ s, a j ≠ 0 ∧ ∃ b : ι → V, b j = 1 ∧ ∀ l ∈ s, (b l).val * a j = a l := by
  classical
  obtain ⟨j,hj,hj'⟩ := s.exists_max_image (fun l => V.valuation (a l)) ⟨i,hi⟩
  have hn : a j ≠ 0 := by
    intro hj0
    have hh : V.valuation (a i) ≤ V.valuation (a j) := hj' i hi
    rw [hj0,map_zero,nonpos_iff_eq_zero] at hh
    exact h ((Valuation.zero_iff _).mp hh)
  choose! b hb using fun l hl => (V.valuation_le_iff _ _).mp (hj' l hl)
  exact ⟨j,hj,hn,b,Subtype.ext (mul_right_cancel₀ hn ((hb j hj).trans (one_mul _).symm)),hb⟩

lemma liftIndependent [Algebra (ZMod 3) (ResidueField V)] (x : ι → V)
    (h : LinearIndependent (ZMod 3) (fun i => residue V (x i))) :
    LinearIndependent ℚ (fun i => (x i).val) := by
  rw [linearIndependent_iff'] at h ⊢
  intro s g hg i hi
  by_contra hn
  let a (j : ι) := algebraMap ℚ (RatFunc ℚ) (g j)
  obtain ⟨j,hj,hne,b,hb,hb'⟩ := scale V s a i hi (by simpa [a] using hn)
  have hb0 : ∑ l ∈ s, b l * x l = 0 := by
    apply Subtype.ext
    change V.subtype _ = V.subtype 0
    rw [map_sum,map_zero]
    apply mul_left_cancel₀ hne
    rw [Finset.mul_sum,mul_zero,← hg]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul,← mul_assoc,mul_comm (a j) (V.subtype (b l))]
    exact congrArg (fun t => t * (x l).val) (hb' l hl)
  have he (l : ι) (hl : l ∈ s) : ∃ c : (ZMod 3), algebraMap (ZMod 3) (ResidueField V) c = residue V (b l) :=
    rationalResidue V _ (g l/g j) (by
      rw [map_div₀]
      exact (eq_div_iff hne).mpr (hb' l hl))
  choose! c hc using he
  have hcz : c j = 0 := h s c (by
    have hz := congrArg (residue V) hb0
    rw [map_sum,map_zero] at hz
    rw [← hz]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Algebra.smul_def,hc l hl,map_mul]) j hj
  have eq := hc j hj
  rw [hcz,hb,map_zero,map_one] at eq
  exact zero_ne_one eq
end

section
/-- Once constants lift to a bounded space of polynomials their field is finite. -/
lemma finiteConstants (V : ValuationSubring (RatFunc ℚ)) [Algebra (ZMod 3) (ResidueField V)]
    (W : Submodule ℚ (RatFunc ℚ)) [Module.Finite ℚ W]
    (h : ∀ z ∈ algebraicClosure (ZMod 3) (ResidueField V), ∃ x : V, x.val ∈ W ∧ residue V x = z) :
    Finite (algebraicClosure (ZMod 3) (ResidueField V)) := by
  let F := algebraicClosure (ZMod 3) (ResidueField V)
  let b := Module.Free.chooseBasis (ZMod 3) F
  choose x hx ex using fun i => h (b i).val (b i).property
  have hi : LinearIndependent (ZMod 3) (fun i => residue V (x i)) := by
    simp_rw [ex]
    exact b.linearIndependent.map' F.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr (fun _ _ h => Subtype.ext h))
  have hw : LinearIndependent ℚ (fun i => (⟨(x i).val,hx i⟩ : W)) :=
    LinearIndependent.of_comp W.subtype (liftIndependent V _ hi)
  have := hw.finite
  have : Module.Finite (ZMod 3) F := Module.Finite.of_basis b
  exact Module.finite_of_finite (ZMod 3)

lemma lowRatio (n : ℕ) (W : Submodule ℚ (RatFunc ℚ))
    (hw : W = (degreeLT ℚ n).map (IsScalarTower.toAlgHom ℚ ℚ[X] (RatFunc ℚ)).toLinearMap)
    (a b : (RatFunc ℚ)) (ha : a ∈ W) (hb : b ∈ W) (hn : b ≠ 0) (hx : a ≠ 0) :
    max (a/b).num.natDegree (a/b).denom.natDegree < n := by
  subst W
  obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp ha
  obtain ⟨q,hq,rfl⟩ := Submodule.mem_map.mp hb
  change algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 at hx
  change algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 at hn
  have hp0 : p ≠ 0 := fun h => hx (by rw [h,map_zero])
  have hq0 : q ≠ 0 := fun h => hn (by rw [h,map_zero])
  let x := algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q
  have hpn : x.num ∣ p := (RatFunc.num_dvd hp0).mpr ⟨q,hq0,rfl⟩
  have hqn : x.denom ∣ q := (RatFunc.denom_dvd hq0).mpr ⟨p,rfl⟩
  exact max_lt ((natDegree_le_of_dvd hpn hp0).trans_lt
    ((natDegree_lt_iff_degree_lt hp0).mpr (mem_degreeLT.mp hp)))
    ((natDegree_le_of_dvd hqn hq0).trans_lt
    ((natDegree_lt_iff_degree_lt hq0).mpr (mem_degreeLT.mp hq)))

lemma chooseParameter (V : ValuationSubring (RatFunc ℚ)) [Algebra (ZMod 3) (ResidueField V)]
    (hex : ∃ x : V, Transcendental (ZMod 3) (residue V x)) :
    ∃ (t : V) (W : Submodule ℚ (RatFunc ℚ)),
      Transcendental (ZMod 3) (residue V t) ∧ (¬ ∃ c : ℚ, t.val = RatFunc.C c) ∧
      Module.Finite ℚ W ∧
      (∀ i < max t.val.num.natDegree t.val.denom.natDegree, RatFunc.X^i ∈ W) ∧
      (∀ a ∈ W, ∀ b ∈ W, b ≠ 0 → ∀ x : V, x.val*b = a →
        residue V x ∈ algebraicClosure (ZMod 3) (ResidueField V)) := by
  classical
  let deg (x : V) := max x.val.num.natDegree x.val.denom.natDegree
  have ex : ∃ n : ℕ, ∃ x : V, Transcendental (ZMod 3) (residue V x) ∧ deg x = n := by
    obtain ⟨x,hx⟩ := hex
    exact ⟨deg x,x,hx,rfl⟩
  obtain ⟨t,ht,hd⟩ := Nat.find_spec ex
  let W := (degreeLT ℚ (deg t)).map (IsScalarTower.toAlgHom ℚ ℚ[X] (RatFunc ℚ)).toLinearMap
  have : Module.Finite ℚ (degreeLT ℚ (deg t)) := Module.Finite.of_surjective
    (degreeLTEquiv ℚ (deg t)).symm.toLinearMap (degreeLTEquiv ℚ (deg t)).symm.surjective
  refine ⟨t,W,ht,?_,Module.Finite.map _ _,?_,?_⟩
  · rintro ⟨c,hc⟩
    obtain ⟨z,hz⟩ := rationalResidue V t c (hc.trans
      (congrArg (fun f : ℚ →+* (RatFunc ℚ) => f c) (Subsingleton.elim _ _)))
    apply ht
    rw [← hz]
    exact isAlgebraic_algebraMap _
  · intro i hi
    refine Submodule.mem_map.mpr ⟨X^i,mem_degreeLT.mpr ?_,?_⟩
    · rw [degree_X_pow]
      exact_mod_cast (show i < deg t from hi)
    · change algebraMap ℚ[X] (RatFunc ℚ) (X^i) = _
      rw [map_pow,RatFunc.algebraMap_X]
  intro a ha b hb hn x h
  by_cases hx : a = 0
  · have he : x = 0 := Subtype.ext ((mul_eq_zero.mp (h.trans hx)).resolve_right hn)
    rw [he,map_zero]
    exact zero_mem _
  rw [mem_algebraicClosure_iff]
  by_contra hh
  have hl := Nat.find_min' ex (show ∃ y : V, Transcendental (ZMod 3) (residue V y) ∧ deg y = deg x
    from ⟨x,hh,rfl⟩)
  have hd' : deg x < deg t := by
    have e := lowRatio (deg t) W rfl a b ha hb hn hx
    rw [← (eq_div_iff hn).mpr h] at e
    exact e
  exact hd'.not_ge (hd.trans_le hl)
end

section
variable {L : Type*} [Field L]

lemma lowMul (W : Submodule L (RatFunc L)) (p : (RatFunc L)[X]) (h : ∀ i, p.coeff i ∈ W)
    (q : L[X]) (i : ℕ) : (p * q.map (algebraMap L (RatFunc L))).coeff i ∈ W := by
  rw [coeff_mul]
  apply Submodule.sum_mem
  intro x _
  rw [coeff_map,mul_comm,← Algebra.smul_def]
  exact W.smul_mem _ (h _)

/-- Expand in powers of the parameter with low-degree coefficients,
clearing a common denominator over the rational ground field. -/
lemma expansion (t : (RatFunc L)) (ht : ¬ ∃ c, t = RatFunc.C c) (W : Submodule L (RatFunc L))
    (hw : ∀ i < max t.num.natDegree t.denom.natDegree, RatFunc.X^i ∈ W) (x : (RatFunc L)) :
    ∃ p : (RatFunc L)[X], (∀ i, p.coeff i ∈ W) ∧
      ∃ q : L[X], aeval t q ≠ 0 ∧ x * aeval t q = p.eval t := by
  let E := IntermediateField.adjoin L ({t} : Set (RatFunc L))
  let pb : PowerBasis E (RatFunc L) := (IntermediateField.adjoin.powerBasis
    (t.isAlgebraic_adjoin_simple_X ht).isIntegral).map (RatFunc.IntermediateField.adjoinXEquiv E)
  have hg : pb.gen = RatFunc.X := by
    unfold pb
    rw [PowerBasis.map_gen,IntermediateField.adjoin.powerBasis_gen]
    rfl
  have hd : pb.dim = max t.num.natDegree t.denom.natDegree :=
    pb.finrank.symm.trans t.finrank_eq_max_natDegree
  let Good (u : (RatFunc L)) := ∃ p : (RatFunc L)[X], (∀ i, p.coeff i ∈ W) ∧
    ∃ q : L[X], aeval t q ≠ 0 ∧ u * aeval t q = p.eval t
  have hz : Good 0 := ⟨0,by simp,1,by simp,by simp⟩
  have step (i : Fin pb.dim) (r : E) : Good (r • pb.basis i) := by
    have hwi : (RatFunc.X : (RatFunc L))^i.val ∈ W := hw _ (i.isLt.trans_eq hd)
    rw [Algebra.smul_def,IntermediateField.algebraMap_apply,pb.basis_eq_pow,hg]
    obtain ⟨a,b,he⟩ := (IntermediateField.mem_adjoin_simple_iff L r.val).mp r.property
    by_cases hb : aeval t b = 0
    · rw [he,hb,div_zero,zero_mul]
      exact hz
    refine ⟨a.map (algebraMap L (RatFunc L))*C (RatFunc.X^i.val),?_,b,hb,?_⟩
    · intro j
      rw [coeff_mul_C,coeff_map,← Algebra.smul_def]
      exact W.smul_mem _ hwi
    · rw [he,eval_mul,eval_C,eval_map,← aeval_def,mul_right_comm,div_mul_cancel₀ _ hb]
  have add (u v : (RatFunc L)) (hu : Good u) (hv : Good v) : Good (u+v) := by
    obtain ⟨p,hp,a,ha,h⟩ := hu
    obtain ⟨q,hq,b,hb,h'⟩ := hv
    refine ⟨p * b.map (algebraMap L (RatFunc L)) + q * a.map (algebraMap L (RatFunc L)),fun i => ?_,
      a*b,by rw [map_mul];exact mul_ne_zero ha hb,?_⟩
    · rw [coeff_add]
      exact W.add_mem (lowMul W p hp b i) (lowMul W q hq a i)
    · rw [map_mul,eval_add,eval_mul,eval_mul,eval_map,eval_map,← aeval_def,← aeval_def,← h,← h']
      ring
  change Good x
  rw [← pb.basis.sum_repr x]
  exact Finset.sum_induction _ _ add hz (fun i _ => step i _)
end

section
variable (V : ValuationSubring (RatFunc ℚ))

lemma liftCoeffs (p : (RatFunc ℚ)[X]) (h : ∀ i, p.coeff i ∈ V) :
    ∃ u : V[X], u.map V.subtype = p := by
  exact (Polynomial.mem_map_range V.subtype).mpr fun i => ⟨⟨_,h i⟩,rfl⟩

lemma normalize (p : (RatFunc ℚ)[X]) (hp : p ≠ 0) :
    ∃ j : ℕ, p.coeff j ≠ 0 ∧ ∃ u : V[X], u.coeff j = 1 ∧
      u.map V.subtype * C (p.coeff j) = p := by
  obtain ⟨i,hi⟩ := Polynomial.support_nonempty.mpr hp
  obtain ⟨j,_,hj,b,_,hb⟩ := scale V p.support p.coeff i hi (mem_support_iff.mp hi)
  obtain ⟨u,hu⟩ := liftCoeffs V (p*C (p.coeff j)⁻¹) (by
    intro l
    rw [coeff_mul_C,← div_eq_mul_inv]
    by_cases hl : l ∈ p.support
    · rw [← (eq_div_iff hj).mpr (hb l hl)]
      exact (b l).property
    · rw [notMem_support_iff.mp hl,zero_div]
      exact V.zero_mem)
  have e : u.map V.subtype * C (p.coeff j) = p := by
    rw [hu,mul_assoc,← _root_.map_mul,inv_mul_cancel₀ hj,_root_.map_one,mul_one]
  refine ⟨j,hj,u,?_,e⟩
  have he := congrArg (fun r : (RatFunc ℚ)[X] => r.coeff j) e
  simp only [coeff_mul_C,coeff_map] at he
  exact Subtype.ext (mul_right_cancel₀ hj (he.trans (one_mul _).symm))

variable [Algebra (ZMod 3) (ResidueField V)]

lemma toConstants (u : V[X])
    (h : ∀ i, residue V (u.coeff i) ∈ algebraicClosure (ZMod 3) (ResidueField V)) :
    ∃ p : (algebraicClosure (ZMod 3) (ResidueField V))[X],
      p.map (algebraMap (algebraicClosure (ZMod 3) (ResidueField V)) (ResidueField V)) = u.map (residue V) := by
  apply (Polynomial.mem_map_range _).mpr
  intro i
  rw [coeff_map]
  exact ⟨⟨_,h i⟩,rfl⟩

lemma noCancel (t : V) (ht : Transcendental (ZMod 3) (residue V t)) (u : V[X]) (j : ℕ)
    (hj : u.coeff j = 1)
    (h : ∀ i, residue V (u.coeff i) ∈ algebraicClosure (ZMod 3) (ResidueField V)) :
    IsUnit (u.eval t) := by
  obtain ⟨p,hp⟩ := toConstants V u h
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [← eval_map_apply,← hp,eval_map,← aeval_def]
  intro he
  have htr := (Algebra.IsAlgebraic.transcendental_iff (ZMod 3)
    (algebraicClosure (ZMod 3) (ResidueField V))).mp ht
  have he' := congrArg (fun q : (ResidueField V)[X] => q.coeff j) hp
  simp only [(transcendental_iff.mp htr p he),Polynomial.map_zero,coeff_zero,coeff_map,
    hj,map_one] at he'
  exact zero_ne_one he'

/-- Integrality at t forces integrality of every low-degree coefficient. -/
lemma integralCoeffs (t : V) (ht : Transcendental (ZMod 3) (residue V t))
    (W : Submodule ℚ (RatFunc ℚ))
    (hw : ∀ a ∈ W, ∀ b ∈ W, b ≠ 0 → ∀ x : V, x.val*b = a →
      residue V x ∈ algebraicClosure (ZMod 3) (ResidueField V))
    (p : (RatFunc ℚ)[X]) (hp : ∀ i, p.coeff i ∈ W) (h : p.eval t.val ∈ V) :
    ∀ i, p.coeff i ∈ V := by
  by_cases hz : p = 0
  · simp [hz]
  obtain ⟨j,hj,u,hu,e⟩ := normalize V p hz
  have ee (i : ℕ) : (u.coeff i).val * p.coeff j = p.coeff i := by
    have he := congrArg (fun q : (RatFunc ℚ)[X] => q.coeff i) e
    rw [coeff_mul_C,coeff_map] at he
    exact he
  have ht' := noCancel V t ht u j hu (fun i => hw _ (hp i) _ (hp j) hj _ (ee i))
  obtain ⟨w,hw'⟩ := ht'.exists_right_inv
  have he : V.subtype (u.eval t) * p.coeff j = p.eval t.val := by
    rw [← eval_map_apply,← eval_C (x := V.subtype t) (a := p.coeff j),← eval_mul,e]
    rfl
  have hmem := V.toSubring.mul_mem h w.property
  rw [← he,mul_right_comm,show (w:(RatFunc ℚ)) = V.subtype w from rfl,← _root_.map_mul,hw',
    _root_.map_one,one_mul] at hmem
  intro i
  rw [← ee i]
  exact V.toSubring.mul_mem (u.coeff i).property hmem
end

section
variable (V : ValuationSubring (RatFunc ℚ)) [Algebra (ZMod 3) (ResidueField V)]

lemma reducedExpansion (t : V) (ht : Transcendental (ZMod 3) (residue V t))
    (ht' : ¬ ∃ c : ℚ, t.val = RatFunc.C c)
    (W : Submodule ℚ (RatFunc ℚ))
    (hpow : ∀ i < max t.val.num.natDegree t.val.denom.natDegree, RatFunc.X^i ∈ W)
    (hw : ∀ a ∈ W, ∀ b ∈ W, b ≠ 0 → ∀ x : V, x.val*b = a →
      residue V x ∈ algebraicClosure (ZMod 3) (ResidueField V))
    (x : V) :
    ∃ u v : V[X], (∃ j, v.coeff j = 1) ∧
      (∀ i, (u.coeff i).val ∈ W) ∧
      (∀ i, residue V (u.coeff i) ∈ algebraicClosure (ZMod 3) (ResidueField V)) ∧
      (∀ i, residue V (v.coeff i) ∈ algebraicClosure (ZMod 3) (ResidueField V)) ∧
      x * v.eval t = u.eval t := by
  have hx := expansion t.val ht'
  have eq : RatFunc.instAlgebraOfPolynomial ℚ ℚ = (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) :=
    Subsingleton.elim _ _
  rw [eq] at hx
  obtain ⟨p,hp,q,hq,he⟩ := hx W hpow x.val
  let g := algebraMap ℚ (RatFunc ℚ)
  have hne : q.map g ≠ 0 := by
    intro e
    apply hq
    rw [aeval_def,← eval_map,e,eval_zero]
  obtain ⟨j,hj,v,hv,hv'⟩ := normalize V (q.map g) hne
  rw [coeff_map] at hj hv'
  have hvq (i : ℕ) : (v.coeff i).val = g (q.coeff i/q.coeff j) := by
    rw [map_div₀,eq_div_iff hj]
    have h := congrArg (fun r : (RatFunc ℚ)[X] => r.coeff i) hv'
    rw [coeff_mul_C,coeff_map,coeff_map] at h
    exact h
  have hqv : aeval t.val q = V.subtype (v.eval t) * g (q.coeff j) := by
    rw [← eval_map_apply,aeval_def,← eval_map,← hv',eval_mul,eval_C]
    rfl
  let r := p * C (g (q.coeff j))⁻¹
  have hr (i : ℕ) : r.coeff i ∈ W := by
    unfold r
    rw [coeff_mul_C,← map_inv₀,mul_comm]
    exact W.smul_mem (q.coeff j)⁻¹ (hp i)
  have er : r.eval t.val = V.subtype (x * v.eval t) := by
    unfold r
    rw [eval_mul,eval_C,← he,hqv,← mul_assoc,mul_assoc _ (g (q.coeff j)),mul_inv_cancel₀ hj,
      mul_one,_root_.map_mul]
    rfl
  obtain ⟨u,hu⟩ := liftCoeffs V r (integralCoeffs V t ht W hw r hr
    (er.symm ▸ (show V.subtype (x * v.eval t) ∈ V from (x * v.eval t).property)))
  have hw' (i : ℕ) : (u.coeff i).val ∈ W := by
    have h := hr i
    rw [← hu,coeff_map] at h
    exact h
  have hpos : 0 < max t.val.num.natDegree t.val.denom.natDegree := by
    by_contra! h
    obtain ⟨c,e⟩ := (t.val.eq_C_iff).mpr (Nat.max_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h))
    exact ht' ⟨c,e⟩
  have h1 : (1:(RatFunc ℚ)) ∈ W := by simpa using hpow 0 hpos
  refine ⟨u,v,⟨j,hv⟩,hw',fun i => hw _ (hw' i) 1 h1 one_ne_zero _ (mul_one _),?_,?_⟩
  · intro i
    obtain ⟨a,ha⟩ := rationalResidue V _ _ (hvq i)
    rw [← ha]
    exact (algebraicClosure (ZMod 3) (ResidueField V)).algebraMap_mem a
  · apply Subtype.ext
    change V.subtype (x * v.eval t) = V.subtype (u.eval t)
    rw [← eval_map_apply,hu,← er]
    rfl
end

section
/-- Specialize a reduced expansion. If x is algebraic, compare
coefficients of the transcendental parameter to recover a lift. -/
lemma reducedRatio (V : ValuationSubring (RatFunc ℚ)) [Algebra (ZMod 3) (ResidueField V)]
    (t : V) (ht : Transcendental (ZMod 3) (residue V t))
    (W : Submodule ℚ (RatFunc ℚ)) (x : V) (u v : V[X]) (j : ℕ)
    (hj : v.coeff j = 1)
    (hu : ∀ i, (u.coeff i).val ∈ W)
    (hc : ∀ i, residue V (u.coeff i) ∈ algebraicClosure (ZMod 3) (ResidueField V))
    (hd : ∀ i, residue V (v.coeff i) ∈ algebraicClosure (ZMod 3) (ResidueField V))
    (he : x * v.eval t = u.eval t) :
    (∃ p q : (algebraicClosure (ZMod 3) (ResidueField V))[X],
      residue V x = aeval (residue V t) p / aeval (residue V t) q) ∧
    (residue V x ∈ algebraicClosure (ZMod 3) (ResidueField V) →
      ∃ y : V, y.val ∈ W ∧ residue V y = residue V x) := by
  let F := algebraicClosure (ZMod 3) (ResidueField V)
  obtain ⟨a,ha⟩ := toConstants V u hc
  obtain ⟨b,hb⟩ := toConstants V v hd
  have hn := (residue_ne_zero_iff_isUnit _).mpr (noCancel V t ht v j hj hd)
  have eq := congrArg (residue V) he
  rw [_root_.map_mul,← eval_map_apply,← eval_map_apply,← ha,← hb,eval_map,eval_map,
    ← aeval_def,← aeval_def] at eq
  rw [← eval_map_apply,← hb,eval_map,← aeval_def] at hn
  refine ⟨⟨a,b,(eq_div_iff hn).mpr eq⟩,fun hz => ?_⟩
  let z : F := ⟨_,hz⟩
  have ht' := (Algebra.IsAlgebraic.transcendental_iff (ZMod 3) F).mp ht
  have hc' : C z * b = a := (transcendental_iff_injective.mp ht') (by
    rw [_root_.map_mul,aeval_C]
    exact eq)
  refine ⟨u.coeff j,hu j,?_⟩
  have hv := congrArg (fun p : (ResidueField V)[X] => p.coeff j) ha
  rw [← hc',Polynomial.map_mul,map_C,hb,coeff_C_mul,coeff_map,coeff_map,hj,map_one,mul_one] at hv
  exact hv.symm
end

section
/-- Ruled residue theorem for rational functions over the rationals
at 3. No discreteness assumption on the valuation is required. -/
theorem ruled (V : ValuationSubring (RatFunc ℚ))
    (_ : (3 : RatFunc ℚ) ∈ V) (hn : (3 : RatFunc ℚ)⁻¹ ∉ V) :
    (∀ y : IsLocalRing.ResidueField V,
      ∃ p : Polynomial ℤ, (∃ i : ℕ, ¬ (3 : ℤ) ∣ p.coeff i) ∧
        Polynomial.eval₂ (Int.castRingHom (IsLocalRing.ResidueField V)) y p = 0) ∨
    (∃ (F : Type) (_ : Field F) (_ : Fintype F),
      CharP F 3 ∧ Nonempty (IsLocalRing.ResidueField V ≃+* RatFunc F)) := by
  classical
  have := threeChar V hn
  let := ZMod.algebra (ResidueField V) 3
  by_cases h : ∀ y : ResidueField V, IsAlgebraic (ZMod 3) y
  · exact Or.inl (fun y => integerRoot (h y))
  right
  push Not at h
  obtain ⟨y,hy⟩ := h
  obtain ⟨s,rfl⟩ := residue_surjective y
  obtain ⟨t,W,ht,hc,hfin,hpow,hw⟩ := chooseParameter V ⟨s,hy⟩
  let F := algebraicClosure (ZMod 3) (ResidueField V)
  let T := residue V t
  have all (z : ResidueField V) :
      (∃ p q : F[X], z = aeval T p / aeval T q) ∧ (z ∈ F → ∃ r : V, r.val ∈ W ∧ residue V r = z) := by
    obtain ⟨x,rfl⟩ := residue_surjective z
    obtain ⟨u,v,⟨j,hj⟩,hu,ha,hb,he⟩ := reducedExpansion V t ht hc W hpow hw x
    exact reducedRatio V t ht W x u v j hj hu ha hb he
  have hf : Finite F := finiteConstants V W (fun z => (all z).2)
  let : Fintype F := Fintype.ofFinite F
  have ht' : Transcendental F T := (Algebra.IsAlgebraic.transcendental_iff (ZMod 3) F).mp ht
  let f : F[X] →+* ResidueField V := (aeval T).toRingHom
  have hi : Function.Injective f := transcendental_iff_injective.mp ht'
  let g : RatFunc F →+* ResidueField V := IsFractionRing.lift hi
  have hsurj : Function.Surjective g := by
    intro z
    obtain ⟨p,q,hpq⟩ := (all z).1
    refine ⟨algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q,?_⟩
    unfold g
    rw [map_div₀,IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap]
    exact hpq.symm
  exact ⟨F,inferInstance,inferInstance,inferInstance,
    ⟨(RingEquiv.ofBijective g ⟨g.injective,hsurj⟩).symm⟩⟩
end

end Ruled
end
end

section
/-!
# Zeros of derivations on rational function fields

A derivation of a rational function field over a finite field of characteristic 3
vanishes at a place. For nonconstant numerator of D(X), choose a place at a
factor of that numerator. Otherwise use the coordinate 1/X at infinity.
The final criterion applies to residue fields without a given algebra structure.
-/
open IsLocalRing Polynomial IntermediateField
noncomputable section
namespace ZeroPlace

section
variable {K : Type*} [Field K]

lemma zero (D : K → K) (add : ∀ x y, D (x+y) = D x + D y) : D 0 = 0 :=
  add_left_cancel (by simpa only [add_zero] using (add 0 0).symm :
    D 0 + D 0 = D 0 + 0)

lemma one (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x) : D 1 = 0 := by
  have e := mul 1 1
  rw [one_mul,one_mul] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

lemma inverse (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (x : K) (hx : x ≠ 0) : D (x⁻¹) = -(x⁻¹)^2 * D x := by
  have e := mul x x⁻¹
  rw [mul_inv_cancel₀ hx,one D mul] at e
  apply mul_left_cancel₀ hx
  rw [← mul_assoc x,mul_neg,neg_mul, sq,← mul_assoc,mul_inv_cancel₀ hx,one_mul]
  linear_combination -e

lemma annihilate {F : Type*} [Field F] [Fintype F] (f : F →+* K)
    (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (h3 : (3:F) = 0) (x : F) : D (f x) = 0 := by
  have : CharP F 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
    (by simpa only [Nat.cast_ofNat] using h3)
  obtain ⟨z,rfl⟩ := surjective_frobenius F 3 x
  have h : (3:K) = 0 := by simpa only [map_ofNat,map_zero] using congrArg f h3
  change D (f (z^3)) = _
  rw [map_pow,pow_succ,pow_two,mul,mul]
  linear_combination (f z)^2*D (f z)*h

lemma times (V : ValuationSubring K) {x y : K} (hx : x ∈ V) (hy : y ∈ V.nonunits) :
    x*y ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr hx)) hy

lemma cancelUnit (V : ValuationSubring K) {x y : K} (_hx : x ∈ V)
    (hn : x ∉ V.nonunits) (h : x*y ∈ V.nonunits) : y ∈ V.nonunits := by
  have hz := mt ((V.mem_nonunits_iff_or (x := x)).mpr) hn
  have hi := not_or.mp hz
  have hm := times V (not_not.mp hi.2) h
  rwa [inv_mul_cancel_left₀ hi.1] at hm
end

section
variable {F K : Type*} [Field F] [Field K]
lemma notBad (V : ValuationSubring K) : (1:K) ∉ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff]
  simp

/-- A fraction in lowest terms in an integral coordinate has unit denominator. -/
lemma unitDen (V : ValuationSubring K) (e : F[X] →+* K) (hp : ∀ a, e a ∈ V)
    (a b : F[X]) (hab : IsCoprime a b) (x : K) (hx : x ∈ V) (he : x * e b = e a) :
    e b ∉ V.nonunits := by
  intro h
  have hn : e a ∈ V.nonunits := he ▸ times V hx h
  obtain ⟨u,v,huv⟩ := hab
  have hz := V.nonunits.add_mem (times V (hp u) hn) (times V (hp v) h)
  rw [← map_mul,← map_mul,← map_add,huv,map_one] at hz
  exact notBad V hz

lemma polynomials (V : ValuationSubring K) (e : F[X] →+* K)
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) (hc : ∀ c, e (C c) ∈ V ∧ D (e (C c)) = 0)
    (ht : e X ∈ V) (hdt : D (e X) ∈ V.nonunits) :
    ∀ p, e p ∈ V ∧ D (e p) ∈ V.nonunits := by
  have prod (a b : K) (ha : a ∈ V ∧ D a ∈ V.nonunits) (hb : b ∈ V ∧ D b ∈ V.nonunits) :
      a*b ∈ V ∧ D (a*b) ∈ V.nonunits := by
    rw [mul]
    exact ⟨V.toSubring.mul_mem ha.1 hb.1,V.nonunits.add_mem (times V ha.1 hb.2) (times V hb.1 ha.2)⟩
  intro p
  induction p using Polynomial.induction_on with
  | C c => exact ⟨(hc c).1,by rw [(hc c).2];exact V.nonunits.zero_mem⟩
  | add p q a b =>
    rw [map_add,add]
    exact ⟨V.toSubring.add_mem a.1 b.1,V.nonunits.add_mem a.2 b.2⟩
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul]
    exact prod _ _ ih ⟨ht,hdt⟩

lemma inCoordinate (V : ValuationSubring K) (e : RatFunc F →+* K) (hs : Function.Surjective e)
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (hc : ∀ c, e (RatFunc.C c) ∈ V ∧ D (e (RatFunc.C c)) = 0)
    (ht : e RatFunc.X ∈ V) (hdt : D (e RatFunc.X) ∈ V.nonunits) :
    ∀ x ∈ V, D x ∈ V.nonunits := by
  let f := e.comp (algebraMap F[X] (RatFunc F))
  have hC (c : F) : f (C c) ∈ V ∧ D (f (C c)) = 0 := by
    simpa only [f,RingHom.comp_apply,RatFunc.algebraMap_C] using hc c
  have hX : f X = e RatFunc.X := by simp [f]
  have H := polynomials V f D add mul hC (hX.symm ▸ ht) (hX.symm ▸ hdt)
  intro x hx
  obtain ⟨z,rfl⟩ := hs x
  have e' : e z * f z.denom = f z.num := by
    have he := z.num_div_denom
    rw [div_eq_iff (RatFunc.algebraMap_ne_zero z.denom_ne_zero)] at he
    have h := congrArg e he.symm
    rw [map_mul] at h
    exact h
  have h := unitDen V f (fun p => (H p).1) _ _ z.isCoprime_num_denom _ hx e'
  apply cancelUnit V (H z.denom).1 h
  have he' := congrArg D e'
  rw [mul] at he'
  rw [eq_sub_of_add_eq' he']
  exact V.nonunits.sub_mem (H z.num).2 (times V hx (H z.denom).2)
end

section
variable {F : Type*} [Field F]

lemma finitePlace (g : RatFunc F) (hd : g.num.natDegree ≠ 0) :
    ∃ V : ValuationSubring (RatFunc F), (∀ a, RatFunc.C a ∈ V) ∧ RatFunc.X ∈ V ∧
      g ∈ V.nonunits := by
  let i := algebraMap F[X] (RatFunc F)
  let A := i.range
  let x : A := i.rangeRestrict g.num
  have h : Ideal.span {x} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hx
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hx
    obtain ⟨a,rfl⟩ := i.rangeRestrict_surjective b
    apply hd
    apply natDegree_eq_zero_of_isUnit
    apply isUnit_iff_exists_inv.mpr
    refine ⟨a, RatFunc.algebraMap_injective F ?_⟩
    rw [map_mul,map_one]
    exact congrArg A.subtype hb
  obtain ⟨V,hV,hm⟩ := Ideal.image_subset_nonunits_valuationSubring _ h
  have hp (a : F[X]) : i a ∈ V := hV (show i a ∈ A from ⟨a,rfl⟩)
  refine ⟨V,fun a => by simpa only [i,RatFunc.algebraMap_C] using hp (C a),
    by simpa only [i,RatFunc.algebraMap_X] using hp X,?_⟩
  have hn : i g.num ∈ V.nonunits := hm ⟨x,Ideal.subset_span (Set.mem_singleton x),rfl⟩
  have hu : i g.denom ∉ V.nonunits := by
    intro hz
    obtain ⟨u,v,huv⟩ := g.isCoprime_num_denom
    have h1 := V.nonunits.add_mem (times V (hp u) hn) (times V (hp v) hz)
    rw [← map_mul,← map_mul,← map_add,huv,map_one] at h1
    exact notBad V h1
  apply cancelUnit V (hp g.denom) hu
  have he : i g.num = g * i g.denom :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero g.denom_ne_zero)).mp g.num_div_denom
  rwa [mul_comm,← he]

lemma inverted (F : Type*) [Field F] :
    ∃ e : RatFunc F ≃ₐ[F] RatFunc F, e RatFunc.X = (RatFunc.X)⁻¹ := by
  let t := (RatFunc.X : RatFunc F)⁻¹
  have ht : Transcendental F t := fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
  have h : F⟮t⟯ = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X,adjoin_simple_le_iff]
    simpa only [t,inv_inv] using (F⟮t⟯).inv_mem (mem_adjoin_simple_self F t)
  exact ⟨(RatFunc.algEquivOfTranscendental t ht).trans
    ((IntermediateField.equivOfEq h).trans IntermediateField.topEquiv),
    RatFunc.algEquivOfTranscendental_X t ht⟩
end

section
lemma rationalZero (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (D : RatFunc F → RatFunc F) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) :
    ∃ V : ValuationSubring (RatFunc F), ∀ x ∈ V, D x ∈ V.nonunits := by
  classical
  have h3 : (3:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  have hC := annihilate RatFunc.C D mul h3
  let g := D RatFunc.X
  by_cases hd : g.num.natDegree = 0
  · let V := (RatFunc.inftyValuation F).valuationSubring
    have hg : g ∈ V := by
      by_cases hn : g = 0
      · rw [hn]; exact V.toSubring.zero_mem
      apply (Valuation.mem_valuationSubring_iff _ _).mpr
      change RatFunc.inftyValuationDef F g ≤ WithZero.exp (0:ℤ)
      rw [RatFunc.inftyValuation_of_nonzero F hn,WithZero.exp_le_exp,RatFunc.intDegree,hd]
      simp
    have hx : (RatFunc.X : RatFunc F)⁻¹ ∈ V.nonunits := by
      apply V.inv_mem_nonunits_iff.mpr
      right
      rw [show V = _ from rfl,Valuation.mem_valuationSubring_iff,RatFunc.inftyValuation.X]
      change ¬ WithZero.exp (1:ℤ) ≤ WithZero.exp (0:ℤ)
      rw [WithZero.exp_le_exp]
      decide
    obtain ⟨e,he⟩ := inverted F
    refine ⟨V,inCoordinate V e.toRingEquiv.toRingHom e.surjective D add mul ?_ ?_ ?_⟩
    · intro c
      change e (algebraMap F (RatFunc F) c) ∈ V ∧ D (e (algebraMap F (RatFunc F) c)) = 0
      rw [e.commutes]
      refine ⟨?_,hC c⟩
      by_cases hz : c = 0
      · rw [hz,map_zero]; exact V.toSubring.zero_mem
      exact (Valuation.mem_valuationSubring_iff _ _).mpr (RatFunc.inftyValuation.C F hz).le
    · change e RatFunc.X ∈ V
      rw [he]
      exact ValuationSubring.nonunits_le hx
    · change D (e RatFunc.X) ∈ V.nonunits
      rw [he,inverse D mul _ RatFunc.X_ne_zero,sq,mul_comm]
      exact times V hg (V.nonunits.neg_mem (V.nonunits.mul_mem hx hx))
  · obtain ⟨V,hc,hx,hg⟩ := finitePlace g hd
    exact ⟨V,inCoordinate V (RingHom.id _) Function.surjective_id D add mul
      (fun c => ⟨hc c,hC c⟩) hx hg⟩
end

section
variable {K : Type*} [Field K]

lemma rationalZeroOfEquiv {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (e : K ≃+* RatFunc F) (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) :
    ∃ V : ValuationSubring K, ∀ x ∈ V, D x ∈ V.nonunits := by
  let d (x : RatFunc F) := e (D (e.symm x))
  obtain ⟨V,hV⟩ := rationalZero F d (by intros; simp only [d,map_add,add])
    (by intros; simp only [d,map_mul,mul,map_add,RingEquiv.apply_symm_apply])
  refine ⟨V.comap e.toRingHom,fun x hx => ?_⟩
  have h := hV (e x) hx
  rw [show d (e x) = e (D x) by simp [d], V.mem_nonunits_iff_or, map_eq_zero,
    ← map_inv₀] at h
  exact (ValuationSubring.mem_nonunits_iff_or _).mpr h

lemma algebraicZero [CharP K 3] (D : K → K)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (x : K) (p : ℤ[X]) (hp : ∃ i : ℕ, ¬ (3:ℤ) ∣ p.coeff i)
    (he : eval₂ (Int.castRingHom K) x p = 0) : D x = 0 := by
  classical
  let := ZMod.algebra K 3
  have h : IsAlgebraic (ZMod 3) x := by
    refine ⟨p.map (Int.castRingHom (ZMod 3)),?_,?_⟩
    · obtain ⟨i,hi⟩ := hp
      intro hz
      have eq := congrArg (fun q : (ZMod 3)[X] => q.coeff i) hz
      simp only [coeff_map,coeff_zero,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at eq
      exact hi (by exact_mod_cast eq)
    · rw [aeval_def,eval₂_map,show (algebraMap (ZMod 3) K).comp (Int.castRingHom (ZMod 3)) =
        Int.castRingHom K by ext z;simp]
      exact he
  let E := (ZMod 3)⟮x⟯
  have : FiniteDimensional (ZMod 3) E := adjoin.finiteDimensional h.isIntegral
  have : Finite E := Module.finite_of_finite (ZMod 3)
  let := Fintype.ofFinite E
  have h3 : (3:E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 3
  exact annihilate E.val.toRingHom D mul h3 ⟨x,mem_adjoin_simple_self (ZMod 3) x⟩

theorem obstruction [CharP K 3] (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (noZero : ∀ V : ValuationSubring K, ∃ x ∈ V, D x ∉ V.nonunits) :
    (∃ x : K, ∀ p : ℤ[X], (∃ i : ℕ, ¬ (3:ℤ) ∣ p.coeff i) →
      eval₂ (Int.castRingHom K) x p ≠ 0) ∧
    (∀ (F : Type) [Field F] [Fintype F], CharP F 3 → IsEmpty (K ≃+* RatFunc F)) := by
  constructor
  · obtain ⟨x,_,hx⟩ := noZero ⊤
    refine ⟨x,fun p hp he => hx ?_⟩
    rw [algebraicZero D mul x p hp he]
    exact NonUnitalSubring.zero_mem _
  · intro F _ _ h
    refine ⟨fun e => ?_⟩
    obtain ⟨V,hV⟩ := rationalZeroOfEquiv e D add mul
    obtain ⟨x,hx,hn⟩ := noZero V
    exact hn (hV x hx)
end
end ZeroPlace
end

/-!
# A scaling criterion at the special fibre

If a finite collection of Noetherian rings covers the valuations over three,
one can normalize a derivation simultaneously on these charts. A place
detecting nondivisibility on a chart gives a residue field derivation
which cannot have a zero, by lifting each place of the residue field.
-/
open IsLocalRing ZeroPlace
noncomputable section
namespace SpecialPlace
variable {K : Type*} [Field K]

lemma compose (R : ValuationSubring K) (W : ValuationSubring (ResidueField R)) :
    ∃ V : ValuationSubring K, V ≤ R ∧ ∀ x : K, x ∈ V →
      ∃ hx : x ∈ R, residue R ⟨x,hx⟩ ∈ W := by
  let A := (W.toSubring.comap (residue R)).map R.subtype
  have hzero (x : K) (hx : x ∈ R.nonunits) : x ∈ A := by
    obtain ⟨h,m⟩ := R.mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
    refine ⟨⟨x,h⟩,?_,rfl⟩
    change residue R ⟨x,h⟩ ∈ W
    rw [(residue_eq_zero_iff _).mpr m]
    exact W.toSubring.zero_mem
  have h (x : K) : x ∈ A ∨ x⁻¹ ∈ A := by
    by_cases hx : x ∈ R
    · by_cases hi : x⁻¹ ∈ R
      · by_cases hz : x = 0
        · exact .inl (hz.symm ▸ A.zero_mem)
        let a : R := ⟨x,hx⟩
        let b : R := ⟨x⁻¹,hi⟩
        have he : a*b = 1 := Subtype.ext (mul_inv_cancel₀ hz)
        have e : (residue R a)⁻¹ = residue R b := inv_eq_of_mul_eq_one_right (by
          rw [← map_mul,he,map_one])
        rcases W.mem_or_inv_mem (residue R a) with ha | hb
        · exact .inl ⟨a,ha,rfl⟩
        · rw [e] at hb
          exact .inr ⟨b,hb,rfl⟩
      · exact .inl (hzero _ (R.mem_nonunits_iff_or.mpr (.inr hi)))
    · exact .inr (hzero _ (R.inv_mem_nonunits_iff.mpr (.inr hx)))
  refine ⟨ValuationSubring.ofSubring A h,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩

lemma descend (R : ValuationSubring K) (hm : maximalIdeal R = Ideal.span {(3:R)})
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) (hD : ∀ x : R, D x ∈ R) :
    ∃ d : ResidueField R → ResidueField R,
      (∀ x y, d (x+y) = d x + d y) ∧ (∀ x y, d (x*y) = x*d y+y*d x) ∧
      (∀ x : R, d (residue R x) = residue R ⟨D x,hD x⟩) := by
  let f : R → R := fun x => ⟨D x,hD x⟩
  have hf (x y : R) : f (x+y) = f x + f y := Subtype.ext (add x y)
  have hg (x y : R) : f (x*y) = x*f y+y*f x := Subtype.ext (mul x y)
  have h3 : f 3 = 0 := by
    rw [show (3:R) = 1+1+1 by ring,hf,hf,show f 1 = 0 from Subtype.ext (one D mul),add_zero,add_zero]
  choose lift hl using (residue_surjective (R := R))
  let d := fun y => residue R (f (lift y))
  have he (x : R) : d (residue R x) = residue R (f x) := by
    have h : residue R (lift (residue R x) - x) = 0 := by rw [map_sub,hl,sub_self]
    rw [residue_eq_zero_iff,hm,Ideal.mem_span_singleton] at h
    obtain ⟨y,hy⟩ := h
    have h0 : residue R 3 = 0 := (residue_eq_zero_iff _).mpr
      (hm.symm ▸ Ideal.subset_span (Set.mem_singleton _))
    change residue R (f (lift (residue R x))) = _
    rw [sub_eq_iff_eq_add.mp hy,hf,hg,h3,mul_zero,add_zero,map_add,map_mul,h0,zero_mul,zero_add]
  refine ⟨d,?_,?_,he⟩
  · intro x y
    obtain ⟨u,rfl⟩ := residue_surjective x
    obtain ⟨v,rfl⟩ := residue_surjective y
    rw [← map_add,he,he,he,hf,map_add]
  · intro x y
    obtain ⟨u,rfl⟩ := residue_surjective x
    obtain ⟨v,rfl⟩ := residue_surjective y
    rw [← map_mul,he,he,he,hg,map_add,map_mul,map_mul]

lemma special [CharZero K] (R : ValuationSubring K) (hm : maximalIdeal R = Ideal.span {(3:R)})
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) (hD : ∀ x : R, D x ∈ R)
    (good : ∀ V : ValuationSubring K, (3:K)⁻¹ ∉ V →
      ∃ x ∈ V, ∃ y ∈ V, y * D x = 1) :
    (∃ x : ResidueField R, ∀ p : Polynomial ℤ, (∃ i : ℕ, ¬ (3:ℤ) ∣ p.coeff i) →
      Polynomial.eval₂ (Int.castRingHom (ResidueField R)) x p ≠ 0) ∧
    (∀ (F : Type) [Field F] [Fintype F], CharP F 3 →
      IsEmpty (ResidueField R ≃+* RatFunc F)) := by
  have h3 : (3:R) ∈ maximalIdeal R := hm.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hchar : CharP (ResidueField R) 3 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (by
      simpa only [map_ofNat,Nat.cast_ofNat] using (residue_eq_zero_iff _).mpr h3)
  obtain ⟨d,hd,hd',he⟩ := descend R hm D add mul hD
  apply obstruction d hd hd'
  intro W
  obtain ⟨V,hV,hW⟩ := compose R W
  have h : (3:K) ∈ R.nonunits := R.coe_mem_nonunits_iff.mpr h3
  obtain ⟨x,hx,y,hy,hxy⟩ := good V (fun h' =>
    (R.mem_nonunits_iff_or.mp h).elim (by norm_num) (fun hn => hn (hV h')))
  obtain ⟨hx',hxw⟩ := hW x hx
  obtain ⟨hy',hyw⟩ := hW y hy
  let a : R := ⟨x,hx'⟩
  let b : R := ⟨y,hy'⟩
  have e : b * (⟨D a,hD a⟩ : R) = 1 := Subtype.ext hxy
  refine ⟨residue R a,hxw,fun hn => notBad W ?_⟩
  have hb : residue R b ∈ W := hyw
  have hc := times W hb hn
  rwa [he,← map_mul,e,map_one] at hc

lemma overThree (K : Type*) [Field K] [CharZero K] :
    ∃ V : ValuationSubring K, (3:K)⁻¹ ∉ V := by
  let i := Int.castRingHom K
  let A := i.range
  have h : Ideal.span {(3:A)} ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top]
    intro h
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨a,rfl⟩ := i.rangeRestrict_surjective b
    apply Int.prime_three.not_isUnit
    apply isUnit_iff_exists_inv.mpr
    refine ⟨a,Int.cast_injective (α := K) ?_⟩
    rw [Int.cast_mul,Int.cast_ofNat,Int.cast_one]
    exact congrArg A.subtype hb
  obtain ⟨V,_,hv⟩ := Ideal.image_subset_nonunits_valuationSubring _ h
  have hv' : (3:K) ∈ V.nonunits := hv ⟨3,Ideal.subset_span (Set.mem_singleton _),rfl⟩
  exact ⟨V,(V.mem_nonunits_iff_or.mp hv').resolve_left (by norm_num)⟩

lemma bounded [CharZero K] (A : Subring K) [IsNoetherianRing A]
    (h : (3:K)⁻¹ ∉ A) {x : K} (hx : x ≠ 0) : ∃ n : ℕ, x/3^n ∉ A := by
  by_contra! h'
  have hx' : x ∈ A := by simpa using h' 0
  have he : Ideal.span {(3:A)} ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top,isUnit_iff_exists_inv]
    rintro ⟨y,hy⟩
    have hg : (3:K) * y.val = 1 := congrArg A.subtype hy
    exact h ((inv_eq_of_mul_eq_one_right hg).symm ▸ y.property)
  have hz : (⟨x,hx'⟩ : A) ∈ (⊥ : Ideal A) := by
    rw [← Ideal.iInf_pow_eq_bot_of_isDomain _ he,Ideal.mem_iInf]
    intro n
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    refine ⟨⟨_,h' n⟩,Subtype.ext ?_⟩
    change x = (3:K)^n * (x/3^n)
    rw [mul_div_cancel₀ _ (pow_ne_zero n (by norm_num : (3:K) ≠ 0))]
  exact hx (congrArg A.subtype (Ideal.mem_bot.mp hz))

lemma scale [CharZero K] {ι : Type*} [Finite ι] (A : ι → Subring K)
    [∀ i, IsNoetherianRing (A i)] (u : ι → K) (hu : ∀ i, u i ≠ 0)
    (cover : ∀ V : ValuationSubring K, (3:K)⁻¹ ∉ V → ∃ i, A i ≤ V.toSubring)
    (clear : ∀ i, ∃ n : ℕ, (3:K)^n / u i ∈ A i) :
    ∃ s : K, s ≠ 0 ∧ (∀ i, s / u i ∈ A i) ∧ ∃ i, (s / u i) / 3 ∉ A i := by
  classical
  choose m hm using clear
  obtain ⟨M,hM⟩ := Finite.bddAbove_range m
  have h0 (i : ι) : (3:K)^M / u i ∈ A i := by
    have h := (A i).mul_mem ((A i).pow_mem (show (3:K) ∈ A i from (3:A i).property)
      (M - m i)) (hm i)
    rwa [← mul_div_assoc, ← pow_add,Nat.sub_add_cancel (hM (Set.mem_range_self i))] at h
  let S (n : ℕ) := (3:K)^M/3^n
  have hs (n : ℕ) : S n ≠ 0 := div_ne_zero (pow_ne_zero M (by norm_num)) (pow_ne_zero n (by norm_num))
  let P (n : ℕ) := ∃ i, S n / u i ∉ A i
  have hp : ∃ n, P n := by
    obtain ⟨V,hV⟩ := overThree K
    obtain ⟨j,hj⟩ := cover V hV
    obtain ⟨n,hn⟩ := bounded (A j) (fun h => hV (hj h))
      (div_ne_zero (pow_ne_zero M (by norm_num : (3:K) ≠ 0)) (hu j))
    exact ⟨n,j,by rwa [div_right_comm] at hn⟩
  have hp0 : ¬ P 0 := by
    rintro ⟨i,hi⟩
    exact hi (by simpa only [S,pow_zero,div_one] using h0 i)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find hp ≠ 0 from fun he => hp0 (he ▸ Nat.find_spec hp))
  refine ⟨S n,hs n,fun i => by_contra fun h => Nat.find_min hp
    (by omega : n < Nat.find hp) ⟨i,h⟩,?_⟩
  obtain ⟨i,hi⟩ := hn ▸ Nat.find_spec hp
  refine ⟨i,?_⟩
  rw [div_right_comm]
  rw [show S n / 3 = S (n+1) from by simp only [S,pow_succ,div_div]]
  exact hi

theorem criterion [CharZero K] {ι : Type*} [Finite ι] (A : ι → Subring K)
    [∀ i, IsNoetherianRing (A i)] (t : ι → K) (ht : ∀ i, t i ∈ A i)
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) (hne : ∀ i, D (t i) ≠ 0)
    (cover : ∀ V : ValuationSubring K, (3:K)⁻¹ ∉ V → ∃ i, A i ≤ V.toSubring)
    (clear : ∀ i, ∃ n : ℕ, (3:K)^n / D (t i) ∈ A i)
    (vertical : ∀ i, ∀ x ∈ A i, x / 3 ∉ A i → ∃ R : ValuationSubring K,
      IsDiscreteValuationRing R ∧ maximalIdeal R = Ideal.span {(3:R)} ∧
      x⁻¹ ∈ R ∧ ∀ z : R, D z / D (t i) ∈ R) :
    ∃ R : ValuationSubring K, IsDiscreteValuationRing R ∧
      (∃ h3 : (3:K) ∈ R, maximalIdeal R = Ideal.span {⟨3,h3⟩}) ∧
      (∃ x : ResidueField R, ∀ p : Polynomial ℤ, (∃ i : ℕ, ¬ (3:ℤ) ∣ p.coeff i) →
        Polynomial.eval₂ (Int.castRingHom (ResidueField R)) x p ≠ 0) ∧
      (∀ (F : Type) [Field F] [Fintype F], CharP F 3 →
        IsEmpty (ResidueField R ≃+* RatFunc F)) := by
  obtain ⟨s,hs,hi,j,hj⟩ := scale A (fun i => D (t i)) hne cover clear
  obtain ⟨R,hR,hm,hx,hz⟩ := vertical j _ (hi j) hj
  refine ⟨R,hR,⟨(3:R).property,hm⟩,special R hm (fun x => D x / s) ?_ ?_ ?_ ?_⟩
  · intros; rw [add,add_div]
  · intros; rw [mul,add_div,mul_div_assoc,mul_div_assoc]
  · intro z
    have e : D z / s = D z / D (t j) * (s / D (t j))⁻¹ := by
      have := hne j
      field_simp
    rw [e]
    exact R.toSubring.mul_mem (hz z) hx
  · intro V hv
    obtain ⟨i,hiv⟩ := cover V hv
    exact ⟨t i,hiv (ht i),_,hiv (hi i),by
      have := hne i
      change s / D (t i) * (D (t i) / s) = 1
      field_simp⟩
end SpecialPlace
end

/-!
# Étale charts suffice

Localize at a prime containing a denominator ideal. In the horizontal case
the localized polynomial ring is a local PID. In the vertical case flatness
ensures we can take a prime lying over (3), using the denominator ideal
of x/3 when x is not divisible by 3. Formal unramifiedness gives the
maximal ideal equality and also controls derivatives via the quotient
by the submodule generated by the derivative of the parameter.
-/
open IsLocalRing
noncomputable section
namespace ChartPlace
variable {K : Type*} [Field K]

lemma atPrime (A : Subring K) [IsFractionRing A K] [IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] (hp : (maximalIdeal (Localization.AtPrime p)).IsPrincipal) :
    ∃ V : ValuationSubring K, A ≤ V.toSubring ∧
      (∀ b : A, b ∉ p → (b:K)⁻¹ ∈ V) ∧
      (∀ z ∈ V, ∃ a b : A, b ∉ p ∧ z * b = a) ∧
      (maximalIdeal (Localization.AtPrime p) = Ideal.span {(3:Localization.AtPrime p)} →
        maximalIdeal V = Ideal.span {(3:V)} ∧ IsNoetherianRing V) := by
  let B := Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
  have : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B p
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing p.primeCompl B inferInstance
  let e := (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) B).toRingEquiv
  have he : Ideal.map e (maximalIdeal (Localization.AtPrime p)) = maximalIdeal B :=
    map_ringEquiv_maximalIdeal e
  have hpr : (maximalIdeal B).IsPrincipal := by
    rw [← he]
    obtain ⟨x,hx⟩ := hp.principal
    rw [hx]
    have hx' : Ideal.map e (Ideal.span {x}) = Ideal.span {e x} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [hx']
    infer_instance
  have : ValuationRing B :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain B).out 4 1).mp hpr
  have hv (x : K) : x ∈ B.toSubring ∨ x⁻¹ ∈ B.toSubring := by
    rcases ValuationRing.isInteger_or_isInteger B x with ⟨b,rfl⟩|⟨b,hb⟩
    · exact .inl b.property
    · exact .inr (hb ▸ (show algebraMap B K b ∈ B.toSubring from b.property))
  let V := ValuationSubring.ofSubring B.toSubring hv
  refine ⟨V,?_,?_,?_,?_⟩
  · intro x hx
    exact B.algebraMap_mem (⟨x,hx⟩ : A)
  · intro b hb
    exact ⟨1,b,hb,by rw [map_one,one_mul];rfl⟩
  · rintro _ ⟨a,b,hb,rfl⟩
    have hb' : (b:K) ≠ 0 := fun h => hb (show b ∈ p from
      (show b = 0 from Subtype.ext h).symm ▸ p.zero_mem)
    exact ⟨a,b,hb,inv_mul_cancel_right₀ hb' a.val⟩
  · intro h3
    refine ⟨?_,(inferInstance : IsNoetherianRing B)⟩
    change maximalIdeal B = Ideal.span {(3:B)}
    rw [← he,h3,Ideal.map_span,Set.image_singleton,map_ofNat]

lemma denominators (A : Subring K) (x : K) (S : Submonoid A)
    (h : ∀ b ∈ S, (b:K) * x ∉ A) :
    ∃ p : Ideal A, p.IsPrime ∧ (∀ b ∈ S, b ∉ p) ∧
      ∀ b : A, (b:K) * x ∈ A → b ∈ p := by
  let I : Ideal A := {
    carrier := {a | (a:K) * x ∈ A}
    zero_mem' := by change (0:K) * x ∈ A;rw [zero_mul];exact A.zero_mem
    add_mem' := by
      intro a b ha hb
      change ((a:K)+b)*x ∈ A
      rw [add_mul]
      exact A.add_mem ha hb
    smul_mem' := by
      intro a b hb
      change (a:K)*b*x ∈ A
      rw [mul_assoc]
      exact A.mul_mem a.property hb }
  obtain ⟨p,hp,hle,hd⟩ := Ideal.exists_le_prime_disjoint I S
    (Set.disjoint_left.mpr (fun {b} hb hs => h b hs hb))
  exact ⟨p,hp,fun b hb h' => Set.disjoint_left.mp hd h' hb,fun _ hb => hle hb⟩

lemma localFailure (A : Subring K) (x : K) {p : Ideal A}
    (h : ∀ b : A, (b:K) * x ∈ A → b ∈ p)
    (V : ValuationSubring K) (hf : ∀ z ∈ V, ∃ a b : A, b ∉ p ∧ z * b = a) :
    x ∉ V := by
  intro hx
  obtain ⟨a,b,hb,he⟩ := hf x hx
  exact hb (h _ (by rw [mul_comm,he];exact a.property))

lemma localD (A : Subring K) (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (u : K) (hu : ∀ a : A, D a / u ∈ A) {p : Ideal A}
    (V : ValuationSubring K) (hV : A ≤ V.toSubring)
    (hinv : ∀ b : A, b ∉ p → (b:K)⁻¹ ∈ V)
    (hf : ∀ z ∈ V, ∃ a b : A, b ∉ p ∧ z * b = a) :
    ∀ z : V, D z / u ∈ V := by
  intro z
  obtain ⟨a,b,hb,he⟩ := hf z z.property
  have hb' : (b:K) ≠ 0 := fun h => hb ((show b = 0 from Subtype.ext h).symm ▸ p.zero_mem)
  have ha := hV (hu a)
  rw [← he,mul,add_div,mul_div_assoc,mul_div_assoc] at ha
  have hc := V.toSubring.sub_mem ha (V.toSubring.mul_mem z.property (hV (hu b)))
  rw [add_sub_cancel_left] at hc
  simpa only [inv_mul_cancel_left₀ hb'] using! V.toSubring.mul_mem (hinv b hb) hc

lemma flatCancellation (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] (p : Ideal R) [p.IsPrime] (r : R) (hr : r ∉ p)
    (x : A) (h : algebraMap R A r * x ∈ p.map (algebraMap R A)) :
    x ∈ p.map (algebraMap R A) := by
  let I := p.map (algebraMap R A)
  have : Module.Flat (R ⧸ p) (A ⧸ I) :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A p).toLinearEquiv
  have he : (Ideal.Quotient.mk p r) • (Ideal.Quotient.mk I x) = 0 := by
    rw [Algebra.smul_def,Ideal.Quotient.algebraMap_quotient_map_quotient,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((smul_eq_zero.mp he).resolve_left
    (fun he' => hr (Ideal.Quotient.eq_zero_iff_mem.mp he')))

lemma unramified (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FormallyUnramified R A] [Algebra.EssFiniteType R A]
    (q : Ideal R) [q.IsPrime] (p : Ideal A) [p.IsPrime] [p.LiesOver q] :
    letI := Localization.AtPrime.algebraOfLiesOver q p
    (maximalIdeal (Localization.AtPrime q)).map
      (algebraMap (Localization.AtPrime q) (Localization.AtPrime p)) =
        maximalIdeal (Localization.AtPrime p) := by
  let := Localization.AtPrime.algebraOfLiesOver q p
  have := Algebra.FormallyUnramified.of_isLocalization
    (Rₘ := Localization.AtPrime p) p.primeCompl
  have := Algebra.EssFiniteType.of_isLocalization (Localization.AtPrime p) p.primeCompl
  have := Algebra.FormallyUnramified.comp R A (Localization.AtPrime p)
  have := Algebra.EssFiniteType.comp R A (Localization.AtPrime p)
  have := Algebra.FormallyUnramified.of_restrictScalars R (Localization.AtPrime q) (Localization.AtPrime p)
  have := Algebra.EssFiniteType.of_comp R (Localization.AtPrime q) (Localization.AtPrime p)
  exact Algebra.FormallyUnramified.map_maximalIdeal

lemma third_mem [CharZero K] (A : Subring K) (z : A) :
    (z:K) / 3 ∈ A ↔ z ∈ Ideal.span {(3:A)} := by
  rw [Ideal.mem_span_singleton]
  constructor
  · intro hz
    refine ⟨⟨_,hz⟩,Subtype.ext ?_⟩
    change (z:K) = 3 * (z.val/3)
    rw [mul_div_cancel₀ _ (by norm_num : (3:K) ≠ 0)]
  · rintro ⟨w,rfl⟩
    change (3:K)*w / 3 ∈ A
    rw [mul_div_cancel_left₀ _ (by norm_num : (3:K) ≠ 0)]
    exact w.property

lemma verticalPrime [CharZero K] (A : Subring K) (R : Type*) [CommRing R] [Algebra R A]
    [Module.Flat R A] [Algebra.FormallyUnramified R A] [Algebra.EssFiniteType R A]
    (hR : (Ideal.span {(3:R)}).IsPrime)
    (x : A) (hx : (x:K) / 3 ∉ A) :
    ∃ (p : Ideal A) (_ : p.IsPrime),
      maximalIdeal (Localization.AtPrime p) = Ideal.span {(3:Localization.AtPrime p)} ∧
      ∀ b : A, (b:K) * ((x:K)/3) ∈ A → b ∈ p := by
  let q := Ideal.span {(3:R)}
  have : q.IsPrime := hR
  have eq : q.map (algebraMap R A) = Ideal.span {(3:A)} := by
    rw [show q = Ideal.span {(3:R)} from rfl,Ideal.map_span,Set.image_singleton,map_ofNat]
  let S := q.primeCompl.map (algebraMap R A)
  have h (b : A) (hb : b ∈ S) : (b:K) * ((x:K)/3) ∉ A := by
    obtain ⟨r,hr,rfl⟩ := hb
    intro h'
    have hg := flatCancellation R A q r hr x (eq.symm ▸ (third_mem A _).mp
      (by rwa [← mul_div_assoc] at h'))
    exact hx ((third_mem A x).mpr (eq ▸ hg))
  obtain ⟨p,hp,hs,hb⟩ := denominators A (x.val/3) S h
  have h3 : (3:A) ∈ p := by
    apply hb
    change (3:K) * (x.val/3) ∈ A
    rw [mul_div_cancel₀ _ (by norm_num : (3:K) ≠ 0)]
    exact x.property
  have hq : p.LiesOver q := by
    constructor
    apply le_antisymm
    · rw [show q = Ideal.span {(3:R)} from rfl,Ideal.span_singleton_le_iff_mem]
      change algebraMap R A 3 ∈ p
      rwa [map_ofNat]
    · intro r hr
      by_contra hn
      exact hs _ ⟨r,hn,rfl⟩ hr
  let := Localization.AtPrime.algebraOfLiesOver q p
  refine ⟨p,hp,?_,hb⟩
  have hq' : maximalIdeal (Localization.AtPrime q) = Ideal.span {(3:Localization.AtPrime q)} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q]
    unfold q
    rw [Ideal.map_span,Set.image_singleton,map_ofNat]
  rw [← unramified R A q p,hq',Ideal.map_span,Set.image_singleton,map_ofNat]

lemma vertical [CharZero K] (A : Subring K) [IsFractionRing A K] [IsNoetherianRing A]
    (R : Type*) [CommRing R] [Algebra R A] [Module.Flat R A]
    [Algebra.FormallyUnramified R A] [Algebra.EssFiniteType R A]
    (hR : (Ideal.span {(3:R)}).IsPrime)
    (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (u : K) (hu : ∀ a : A, D a / u ∈ A) (x : K) (hx : x ∈ A) (hx' : x/3 ∉ A) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧
      maximalIdeal V = Ideal.span {(3:V)} ∧ x⁻¹ ∈ V ∧ ∀ z : V, D z / u ∈ V := by
  obtain ⟨p,hp,hm,hh⟩ := verticalPrime A R hR ⟨x,hx⟩ hx'
  obtain ⟨V,hV,hb,hf,hm'⟩ := atPrime A p (by rw [hm];infer_instance)
  obtain ⟨h3,hn⟩ := hm' hm
  have hnf : ¬ IsField V := by
    rw [isField_iff_maximalIdeal_eq,h3,Ideal.span_singleton_eq_bot]
    exact fun h => (by norm_num : (3:K) ≠ 0) (congrArg V.subtype h)
  have hdvr : IsDiscreteValuationRing V :=
    ((IsDiscreteValuationRing.TFAE V hnf).out 4 0).mp (by rw [h3];infer_instance)
  refine ⟨V,hdvr,h3,?_,localD A D mul u hu V hV hb hf⟩
  by_contra hxinv
  have hn' := V.mem_nonunits_iff_or.mpr (.inr hxinv)
  have ha := (V.coe_mem_nonunits_iff (a := ⟨x,hV hx⟩)).mp hn'
  rw [h3] at ha
  exact localFailure A _ hh V hf ((third_mem V.toSubring _).mpr ha)

open Polynomial

lemma invertThree {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] (f : R →+* S) (h : Prime (3:R)) (h3 : IsUnit (3:S))
    {a : R} (ha : a ≠ 0) : IsUnit (f a) := by
  obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha h.irreducible
  exact (hn.map f).symm.isUnit (by rw [map_pow,map_ofNat]; exact h3.pow n)

lemma polynomialPrincipal (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (h : Prime (3:R)) (q : Ideal R[X]) [q.IsPrime] (hq : (3:R[X]) ∉ q) :
    (maximalIdeal (Localization.AtPrime q)).IsPrincipal := by
  let B := Localization.AtPrime q
  let i := algebraMap R[X] B
  have h3 : IsUnit (3:B) := by
    simpa only [map_ofNat] using (IsLocalization.AtPrime.isUnit_to_map_iff B q 3).mpr hq
  let f := i.comp C
  have hu (s : nonZeroDivisors R) : IsUnit (f s) :=
    invertThree f h h3 (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
  let g : FractionRing R →+* B := IsLocalization.lift hu
  let j := eval₂RingHom g (i X)
  let φ := mapRingHom (algebraMap R (FractionRing R))
  have hi : j.comp φ = i := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [j,φ,RingHom.comp_apply,coe_mapRingHom,map_C,coe_eval₂RingHom,eval₂_C]
      exact IsLocalization.lift_eq hu a
    · simp [j,φ]
  let m := maximalIdeal B
  have hm : m = Ideal.map j (Ideal.map φ q) := by
    rw [Ideal.map_map,hi]
    exact (IsLocalization.AtPrime.map_eq_maximalIdeal q B).symm
  change m.IsPrincipal
  rw [hm]
  infer_instance

lemma horizontalPrime (A : Subring K) (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R[X] A]
    [Algebra.FormallyUnramified R[X] A] [Algebra.EssFiniteType R[X] A]
    (hR : Prime (3:R)) (p : Ideal A) [p.IsPrime] (h3 : (3:A) ∉ p) :
    (maximalIdeal (Localization.AtPrime p)).IsPrincipal := by
  let q := p.under R[X]
  have hq : (3:R[X]) ∉ q := by
    change algebraMap R[X] A 3 ∉ p
    rwa [map_ofNat]
  let := Localization.AtPrime.algebraOfLiesOver q p
  rw [← unramified R[X] A q p]
  have := polynomialPrincipal R hR q hq
  infer_instance

open Polynomial
lemma rationals [CharZero K] (V : ValuationSubring K) {R : Type*}
    [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    (f : R →+* V) (h : Prime (3:R)) (hv : (3:K)⁻¹ ∈ V) (q : ℚ) : (q:K) ∈ V := by
  have h3 : IsUnit (3:V) := isUnit_iff_exists_inv.mpr ⟨⟨_,hv⟩,Subtype.ext
    (mul_inv_cancel₀ (by norm_num : (3:K) ≠ 0))⟩
  have hd : IsUnit (q.den:V) := by
    simpa only [map_natCast] using invertThree f h h3
      (Nat.cast_ne_zero.mpr q.den_ne_zero)
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hd
  have e : (q.den:K) * a.val = 1 := congrArg V.subtype ha
  rw [Rat.cast_def,div_eq_mul_inv,inv_eq_of_mul_eq_one_right e]
  exact V.toSubring.mul_mem (show (q.num:K) ∈ V from (q.num:V).property) a.property

lemma horizontal [CharZero K] (A : Subring K) [IsFractionRing A K] [IsNoetherianRing A]
    (R : Type*) [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    [Algebra R[X] A] [Algebra.FormallyUnramified R[X] A] [Algebra.EssFiniteType R[X] A]
    (hR : Prime (3:R)) (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (u : K) (hu : ∀ a : A, D a / u ∈ A)
    (good : ∀ V : ValuationSubring K, (∀ q : ℚ, (q:K) ∈ V) →
      ∃ x ∈ V, ∃ y ∈ V, y * D x = 1) :
    ∃ n : ℕ, (3:K)^n / u ∈ A := by
  by_contra! h
  have hs (b : A) (hb : b ∈ Submonoid.powers (3:A)) : (b:K) * (1/u) ∉ A := by
    obtain ⟨n,rfl⟩ := hb
    rw [← mul_div_assoc,mul_one]
    exact h n
  obtain ⟨p,hp,hn,hx⟩ := denominators A _ _ hs
  have h3 : (3:A) ∉ p := hn _ (Submonoid.mem_powers _)
  obtain ⟨V,hV,hb,hf,_⟩ := atPrime A p (horizontalPrime A R hR p h3)
  let f := (Subring.inclusion (show A ≤ V.toSubring from hV)).comp ((algebraMap R[X] A).comp C)
  obtain ⟨x,hx',y,hy,he⟩ := good V (rationals V f hR (hb 3 h3))
  have h' := localD A D mul u hu V hV hb hf ⟨x,hx'⟩
  have hg : y * (D x / u) ∈ V := V.toSubring.mul_mem hy h'
  rw [← mul_div_assoc,he] at hg
  exact localFailure A _ hx V hf hg

lemma constrain (A : Subring K) (R : Type*) [CommRing R] [Algebra R A]
    [Algebra.FormallyUnramified R A]
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (M : Submodule A K) (h : ∀ a : R, D (algebraMap R A a) ∈ M) :
    ∀ b : A, D b ∈ M := by
  let : Algebra R K := ((algebraMap A K).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq' rfl
  let f : A →ₗ[R] K ⧸ M := {
    toFun := fun a => M.mkQ (D a)
    map_add' := by
      intro a b
      change M.mkQ (D ((a:K)+b)) = _
      rw [add,map_add]
    map_smul' := by
      intro r a
      rw [Algebra.smul_def]
      change M.mkQ (D ((algebraMap R A r:K) * a)) = (algebraMap R A r) • M.mkQ (D a)
      have hz : M.mkQ (D (algebraMap R A r)) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr (h r)
      rw [mul,map_add]
      change M.mkQ ((algebraMap R A r) • D a) + M.mkQ (a • D (algebraMap R A r)) = _
      rw [map_smul,map_smul,hz,smul_zero,add_zero] }
  let d : Derivation R A (K ⧸ M) := Derivation.mk' f (by
    intro a b
    change M.mkQ (D ((a:K)*b)) = a • M.mkQ (D b) + b • M.mkQ (D a)
    rw [mul,map_add]
    change M.mkQ (a • D b) + M.mkQ (b • D a) = _
    rw [map_smul,map_smul])
  intro b
  have he : d b = 0 := by
    rw [← d.liftKaehlerDifferential_comp_D,Subsingleton.elim (KaehlerDifferential.D R A b) 0,map_zero]
  exact (Submodule.Quotient.mk_eq_zero M).mp he

lemma nonzero (A : Subring K) [IsFractionRing A K]
    (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (hne : ∃ x, D x ≠ 0) (u : K)
    (h : ∀ a : A, D a ∈ Submodule.span A {u}) :
    u ≠ 0 ∧ ∀ a : A, D a / u ∈ A := by
  have hu : u ≠ 0 := by
    rintro rfl
    have hz (a : A) : D a = 0 := by
      obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (h a)
      exact hb.symm.trans (smul_zero _)
    obtain ⟨x,hx⟩ := hne
    obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective A x
    have hb' : (b:K) ≠ 0 := fun hh => (mem_nonZeroDivisors_iff_ne_zero.mp hb) (Subtype.ext hh)
    apply hx
    have he := congrArg D ((div_eq_iff hb').mp e)
    change D a = D (x * b) at he
    rwa [hz,mul,hz,mul_zero,zero_add,eq_comm,mul_eq_zero,or_iff_right hb'] at he
  refine ⟨hu,fun a => ?_⟩
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (h a)
  rw [show D a = (b:K) * u from hb.symm,mul_div_cancel_right₀ _ hu]
  exact b.property


open Polynomial

lemma constants [CharZero K] {R : Type*} [CommRing R]
    (S : Submonoid ℤ) [IsLocalization S R] (f : R →+* K)
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) (r : R) : D (f r) = 0 := by
  let d : K →+ K := ⟨⟨D,ZeroPlace.zero D add⟩,add⟩
  have hi (n : ℤ) : D (n:K) = 0 := by
    change d (n:K) = _
    rw [← zsmul_one,map_zsmul,show d 1 = 0 from ZeroPlace.one D mul,smul_zero]
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj S r
  have he' := congrArg f he
  have hb := (IsLocalization.map_units R b).map f
  simp only [algebraMap_int_eq,Int.coe_castRingHom,map_mul,map_intCast] at he' hb
  have h := congrArg D he'
  rw [mul,hi,hi,mul_zero,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left hb.ne_zero

lemma parameter [CharZero K] (A : Subring K) [IsFractionRing A K]
    (R : Type*) [CommRing R] (S : Submonoid ℤ) [IsLocalization S R]
    [Algebra R[X] A] [Algebra.FormallyUnramified R[X] A]
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) (hne : ∃ x, D x ≠ 0) :
    ∃ t ∈ A, D t ≠ 0 ∧ ∀ a : A, D a / D t ∈ A := by
  let f := algebraMap R[X] A
  let M := Submodule.span A {D (f X)}
  refine ⟨_,(f X).property,nonzero A D mul hne _ (constrain A R[X] D add mul M ?_)⟩
  intro p
  change D (f p) ∈ M
  induction p using Polynomial.induction_on with
  | C c =>
    have h := constants S (A.subtype.comp (f.comp C)) D add mul c
    change D (f (C c)) = 0 at h
    rw [h]
    exact M.zero_mem
  | add p q hp hq =>
    rw [map_add]
    change D ((f p:K)+f q) ∈ M
    rw [add]
    exact M.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul]
    change D ((f (C a * X ^ n):K)*f X) ∈ M
    rw [mul]
    exact M.add_mem (M.smul_mem (f (C a * X ^ n)) (Submodule.subset_span
      (Set.mem_singleton (D (f X))))) (M.smul_mem (f X) ih)

open Polynomial

/-- The algebraic part of the smooth model argument. A finite cover by
étale coordinates suffices to detect a special component whose function
field is neither algebraic nor rational over a finite field. -/
theorem charts [CharZero K] (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    [IsDiscreteValuationRing R] (hR : Prime (3:R)) (S : Submonoid ℤ) [IsLocalization S R]
    {ι : Type*} [Finite ι] (A : ι → Subring K) [∀ i, IsFractionRing (A i) K]
    [∀ i, IsNoetherianRing (A i)] [∀ i, Algebra R[X] (A i)]
    [∀ i, Module.Flat R[X] (A i)] [∀ i, Algebra.FormallyUnramified R[X] (A i)]
    [∀ i, Algebra.EssFiniteType R[X] (A i)]
    (cover : ∀ V : ValuationSubring K, (3:K)⁻¹ ∉ V → ∃ i, A i ≤ V.toSubring)
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (good : ∀ V : ValuationSubring K, (∀ q : ℚ, (q:K) ∈ V) →
      ∃ x ∈ V, ∃ y ∈ V, y * D x = 1) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧
      (∃ h3 : (3:K) ∈ V, maximalIdeal V = Ideal.span {⟨3,h3⟩}) ∧
      (∃ x : ResidueField V, ∀ p : ℤ[X], (∃ i : ℕ, ¬ (3:ℤ) ∣ p.coeff i) →
        eval₂ (Int.castRingHom (ResidueField V)) x p ≠ 0) ∧
      (∀ (F : Type) [Field F] [Fintype F], CharP F 3 →
        IsEmpty (ResidueField V ≃+* RatFunc F)) := by
  obtain ⟨x,_,y,_,hy⟩ := good ⊤ (fun _ => ValuationSubring.mem_top _)
  have hn : ∃ z, D z ≠ 0 := ⟨x,fun h => zero_ne_one (by rwa [h,mul_zero] at hy)⟩
  choose t ht hne hdt using fun i => parameter (A i) R S D add mul hn
  have h3 : (Ideal.span {(3:R[X])}).IsPrime := by
    have h : Prime (3:R[X]) := by simpa only [map_ofNat] using prime_C_iff.mpr hR
    exact (Ideal.span_singleton_prime h.ne_zero).mpr h
  exact SpecialPlace.criterion A t ht D add mul hne cover
    (fun i => horizontal (A i) R hR D mul _ (hdt i) good)
    (fun i => vertical (A i) R[X] h3 D mul _ (hdt i))
end ChartPlace
end
end

section
/-!
# Standard smooth charts covering valuations over three

For the precise integral generic fibre assumption of MO 244299,
flatness makes the generic fibre schematically dense. Its inclusion
is open since inverting three gives the fraction field. Properness
then puts the closed point of each valuation over three on the special
fibre. Quasicompactness gives finitely many standard smooth charts.
-/
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
noncomputable section
namespace SmoothCover
open OMA.S_mo_244299

lemma fixFraction (A : Type) [CommRing A] [Algebra ℤ A] (S : Submonoid ℤ)
    [IsLocalization S A] :
    ∀ f : Algebra A (FractionRing A), letI := f; IsFractionRing A (FractionRing A) := by
  let a := (inferInstance : Algebra A (FractionRing A))
  have hf : IsFractionRing A (FractionRing A) := inferInstance
  intro f
  have h : f = a := by
    apply Algebra.algebra_ext
    apply DFunLike.congr_fun
    exact IsLocalization.ringHom_ext S (by ext n;simp)
  subst f
  exact hf

lemma fraction : IsFractionRing Z3 (FractionRing Z3) := fixFraction Z3 P3.primeCompl _

lemma z3char : CharZero Z3 := by
  have hi := IsLocalization.injective Z3 P3.primeCompl_le_nonZeroDivisors
  exact ⟨fun a b hab => Nat.cast_injective (R := ℤ) (hi (by simpa only [map_natCast] using hab))⟩

lemma maximal : IsLocalRing.maximalIdeal Z3 = Ideal.span {(3:Z3)} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P3]
  change Ideal.map (algebraMap ℤ Z3) (Ideal.span {(3:ℤ)}) = _
  rw [Ideal.map_span,Set.image_singleton,map_ofNat]

lemma dvr : IsDiscreteValuationRing Z3 := by
  have hn : P3 ≠ ⊥ := by rw [P3,Ne,Ideal.span_singleton_eq_bot];norm_num
  exact ((IsDiscreteValuationRing.TFAE Z3 (IsLocalization.AtPrime.not_isField ℤ hn Z3)).out
    4 0).mp (by rw [maximal];infer_instance)

lemma prime : Prime (3:Z3) := by
  have := dvr
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr maximal |>.prime

lemma openImmersion : IsOpenImmersion OMA.S_mo_244299.genericPoint := by
  have := dvr
  have hl : IsLocalization.Away (3:Z3) (FractionRing Z3) := by
    apply (IsLocalization.iff_of_le_of_exists_dvd (Submonoid.powers (3:Z3))
      (nonZeroDivisors Z3) ?_ ?_).mpr
    · exact fraction
    · rintro _ ⟨n,rfl⟩
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ prime.ne_zero)
    · intro a ha
      obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
        (mem_nonZeroDivisors_iff_ne_zero.mp ha) prime.irreducible
      exact ⟨_,⟨n,rfl⟩,hn.dvd⟩
  exact IsOpenImmersion.of_isLocalization 3

lemma integralModel {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of Z3))
    [Smooth π] [AlgebraicGeometry.IsIntegral (pullback π OMA.S_mo_244299.genericPoint)] :
    AlgebraicGeometry.IsIntegral X := by
  let g := OMA.S_mo_244299.genericPoint
  have := fraction
  have hg : IsDominant g := by
    rw [isDominant_iff]
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap Z3 (FractionRing Z3))).mpr
      (((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective Z3 (FractionRing Z3))).le.trans bot_le)
  have : IsSchemeTheoreticallyDominant g := .of_isDominant _
  let f := pullback.fst π g
  have : AlgebraicGeometry.IsReduced X := IsSchemeTheoreticallyDominant.isReduced f
  have : IrreducibleSpace X := by
    have hd : DenseRange f := IsDominant.denseRange
    have he := ((IrreducibleSpace.isIrreducible_univ _).image f f.continuous.continuousOn).closure
    rw [Set.image_univ,hd.closure_range] at he
    exact (irreducibleSpace_def _).mpr he
  exact isIntegral_of_irreducibleSpace_of_isReduced X

lemma restrictField {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] :
    Nonempty (X.functionField ≃+* Y.functionField) := by
  let e : X.functionField ≅ Y.functionField :=
    eqToIso (congrArg X.presheaf.stalk (genericPoint_eq_of_isOpenImmersion f).symm) ≪≫
      asIso (f.stalkMap (_root_.genericPoint Y))
  exact ⟨e.commRingCatIsoToRingEquiv⟩

open IsLocalRing

lemma trait {K : Type} [Field K] (V : ValuationSubring K) (hV : (3:K)⁻¹ ∉ V) :
    ∃ l : Z3 →+* V, Spec.map (CommRingCat.ofHom l) (closedPoint V) = closedPoint Z3 := by
  have hm : (3:V) ∈ maximalIdeal V := V.coe_mem_nonunits_iff.mp
    (V.mem_nonunits_iff_or.mpr (.inr hV))
  have : CharP (ResidueField V) 3 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (by
      simpa only [map_ofNat,Nat.cast_ofNat] using (residue_eq_zero_iff _).mpr hm)
  have h (a : P3.primeCompl) : IsUnit (Int.castRingHom V a) := by
    by_contra hn
    have he := (residue_eq_zero_iff _).mpr
      (show Int.castRingHom V a ∈ maximalIdeal V from hn)
    rw [Int.coe_castRingHom,map_intCast,CharP.intCast_eq_zero_iff _ 3] at he
    exact a.property (Ideal.mem_span_singleton.mpr (by exact_mod_cast he))
  let l : Z3 →+* V := IsLocalization.lift h
  refine ⟨l,?_⟩
  apply PrimeSpectrum.ext
  change (maximalIdeal V).comap l = maximalIdeal Z3
  symm
  apply (maximalIdeal.isMaximal Z3).eq_of_le Ideal.IsPrime.ne_top'
  rw [maximal,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_ofNat]
  exact hm

lemma center {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of Z3)) [IsProper π]
    (V : ValuationSubring X.functionField) (hV : (3:X.functionField)⁻¹ ∉ V) :
    ∃ l : Spec (CommRingCat.of V) ⟶ X, π (l (closedPoint V)) = closedPoint Z3 ∧
      Spec.map (CommRingCat.ofHom V.subtype) ≫ l = X.fromSpecStalk (_root_.genericPoint X) := by
  obtain ⟨f,hf⟩ := trait V hV
  let i := X.fromSpecStalk (_root_.genericPoint X)
  let j := Spec.map (CommRingCat.ofHom f)
  have he : i ≫ π = Spec.map (CommRingCat.ofHom V.subtype) ≫ j := by
    rw [← Spec.map_preimage (i ≫ π),show j = _ from rfl,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact IsLocalization.ringHom_ext P3.primeCompl (by ext n;simp)
  have h : IsProper π := inferInstance
  rw [IsProper.eq_valuativeCriterion] at h
  have vc : ValuativeCriterion.Existence π := h.1.1.1.existence
  let sq : CommSq i (Spec.map (CommRingCat.ofHom V.subtype)) π j := ⟨he⟩
  have : sq.HasLift := vc {
    R := V
    K := X.functionField
    i₁ := i
    i₂ := j
    commSq := sq }
  refine ⟨sq.lift,?_,sq.fac_left⟩
  exact (congrArg (fun g => (g : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of Z3))
    (closedPoint V)) sq.fac_right).trans hf


lemma containsChart {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (V : ValuationSubring X.functionField) (l : Spec (CommRingCat.of V) ⟶ X)
    (he : Spec.map (CommRingCat.ofHom V.subtype) ≫ l = X.fromSpecStalk (_root_.genericPoint X))
    (U : X.Opens) [Nonempty U] (ha : IsAffineOpen U) (hl : l (closedPoint V) ∈ U) :
    (X.germToFunctionField U).hom.range ≤ V.toSubring := by
  have hs : Set.range l ⊆ Set.range ha.fromSpec := by
    rw [ha.range_fromSpec]
    rintro _ ⟨x,rfl⟩
    exact ((specializes_closedPoint x).map l.continuous).mem_open U.2 hl
  let r := IsOpenImmersion.lift ha.fromSpec l hs
  let m : CommRingCat.of V ⟶ X.functionField := CommRingCat.ofHom V.subtype
  have eq : Spec.preimage r ≫ m = X.germToFunctionField U := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage]
    apply (cancel_mono ha.fromSpec).mp
    rw [Category.assoc,show r ≫ ha.fromSpec = l from IsOpenImmersion.lift_fac _ _ _]
    have hgu : _root_.genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
      (by simpa using (inferInstance : Nonempty U))
    exact he.trans (ha.fromSpecStalk_eq_fromSpecStalk hgu).symm
  rintro _ ⟨a,rfl⟩
  exact (show (Spec.preimage r ≫ m).hom a = (X.germToFunctionField U).hom a from
    congrArg (fun g => CommRingCat.Hom.hom g a) eq) ▸ ((Spec.preimage r).hom a).property

open IsLocalRing

lemma imageFraction (A K : Type) [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K] :
    IsFractionRing (algebraMap A K).range K := by
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A x
  exact ⟨(algebraMap A K).rangeRestrict a,(algebraMap A K).rangeRestrict b,rfl⟩

lemma chart {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of Z3)) [Smooth π]
    (x : X) (hx : π x = closedPoint Z3) :
    ∃ (U : X.Opens) (_ : x ∈ U) (A : Subring X.functionField), IsFractionRing A X.functionField ∧
      (∃ f : Z3 →+* A, f.IsStandardSmooth) ∧
      ∀ (V : ValuationSubring X.functionField) (l : Spec (CommRingCat.of V) ⟶ X),
        Spec.map (CommRingCat.ofHom V.subtype) ≫ l = X.fromSpecStalk (_root_.genericPoint X) →
        l (closedPoint V) ∈ U → A ≤ V.toSubring := by
  obtain ⟨W,_,U,hU,hxU,e,hs⟩ := Smooth.exists_isStandardSmooth π x
  have hw : W = ⊤ := (closedPoint_mem_iff _).mp (hx ▸ (show π x ∈ W from e hxU))
  subst W
  have : Nonempty U := ⟨x,hxU⟩
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  let i := (X.germToFunctionField U).hom
  let a := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => X.germToFunctionField_injective U (congrArg i.range.subtype h),
     i.rangeRestrict_surjective⟩
  let b := (Scheme.ΓSpecIso (CommRingCat.of Z3)).symm.commRingCatIsoToRingEquiv
  refine ⟨U,hxU,i.range,imageFraction Γ(X,U) X.functionField,?_,
    fun V l he hl => containsChart V l he U hU hl⟩
  exact ⟨_,RingHom.isStandardSmooth_respectsIso.1 _ a
    (RingHom.isStandardSmooth_respectsIso.2 _ b hs)⟩

theorem cover {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of Z3)) [Smooth π] [IsProper π] :
    ∃ (ι : Type) (_ : Finite ι) (A : ι → Subring X.functionField),
      (∀ i, IsFractionRing (A i) X.functionField ∧ ∃ f : Z3 →+* A i, f.IsStandardSmooth) ∧
      ∀ V : ValuationSubring X.functionField, (3:X.functionField)⁻¹ ∉ V →
        ∃ i, A i ≤ V.toSubring := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  let T : Set X := π ⁻¹' {closedPoint Z3}
  have hT : IsCompact T := IsClosed.isCompact (IsClosed.preimage π.continuous
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (maximalIdeal.isMaximal Z3)))
  choose U hu A hf hs hv using fun x : T => chart π x x.property
  obtain ⟨s,he⟩ := hT.elim_finite_subcover (fun x => (U x : Set X)) (fun x => (U x).2)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hu _⟩)
  refine ⟨s,inferInstance,fun i => A i.val,fun i => ⟨hf _,hs _⟩,fun V hV => ?_⟩
  obtain ⟨l,hl,he'⟩ := center π V hV
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (he (show l (closedPoint V) ∈ T from hl))
  exact ⟨⟨i,hi⟩,hv i V l he' hx⟩
end SmoothCover
end
end

section
/-!
# A derivation without zeros on the cubic curve

Use the dual numbers to construct D with D(x) = 3y² and D(y) = f'(x).
For every valuation of the function field trivial on the rationals there is a
regular element whose derivative has regular inverse. This encodes regularity
of the differential dx/(3y²), including at infinity by using the reverse polynomial.
-/
open Polynomial TrivSqZeroExt
noncomputable section
namespace CubicVector
variable {K : Type*} [Field K]

lemma jet (i : ℚ[X] →+* K) (u : K) :
    ∃ j : ℚ[X] →+* TrivSqZeroExt K K,
      ∀ p, (j p).fst = i p ∧ (j p).snd = i (derivative p) * u := by
  let j : ℚ[X] →+* TrivSqZeroExt K K := {
    toFun := fun p => (i p, i (derivative p) * u)
    map_zero' := TrivSqZeroExt.ext (map_zero i) (by simp)
    map_one' := TrivSqZeroExt.ext (map_one i) (by simp)
    map_add' := fun a b => TrivSqZeroExt.ext (map_add i _ _) (by
      change i (derivative (a+b)) * u = i (derivative a) * u + i (derivative b) * u
      rw [map_add,map_add,add_mul])
    map_mul' := fun a b => TrivSqZeroExt.ext (map_mul i _ _) (by
      change i (derivative (a*b)) * u = i a * (i (derivative b) * u) + i (derivative a) * u * i b
      rw [derivative_mul,map_add,map_mul,map_mul]
      ring) }
  exact ⟨j,fun p => ⟨rfl,rfl⟩⟩

lemma fractionJet {A : Type*} [CommRing A] [IsDomain A] [Algebra A K] [IsFractionRing A K]
    (j : A →+* TrivSqZeroExt K K) (hj : ∀ a : A, (j a).fst = algebraMap A K a) :
    ∃ D : K → K, (∀ x y, D (x+y) = D x + D y) ∧ (∀ x y, D (x*y) = x*D y+y*D x) ∧
      (∀ a, D (algebraMap A K a) = (j a).snd) := by
  have hu (a : nonZeroDivisors A) : IsUnit (j a) := by
    rw [isUnit_iff_isUnit_fst,hj]
    exact IsLocalization.map_units K a
  let e : K →+* TrivSqZeroExt K K := IsLocalization.lift hu
  have he (a : A) : e (algebraMap A K a) = j a := IsLocalization.lift_eq hu a
  have h : ((fstHom K K K).toRingHom.comp e) = RingHom.id K := by
    apply IsFractionRing.ringHom_ext (A := A)
    intro a
    change (e (algebraMap A K a)).fst = _
    rw [he,hj];rfl
  have hf (x : K) : (e x).fst = x := DFunLike.congr_fun h x
  refine ⟨fun x => (e x).snd,fun x y => ?_,fun x y => ?_,fun a => ?_⟩
  all_goals dsimp only
  · rw [map_add,snd_add]
  · rw [map_mul,snd_mul,hf,hf,smul_eq_mul,op_smul_eq_mul,mul_comm _ y]
  · rw [he]

lemma curveJet (f : ℚ[X]) [IsDomain (AdjoinRoot (X^3 - C f))]
    (K : Type*) [Field K] [Algebra (AdjoinRoot (X^3 - C f)) K]
    [IsFractionRing (AdjoinRoot (X^3 - C f)) K] :
    ∃ (i : ℚ[X] →+* K) (y : K) (D : K → K), y^3 = i f ∧
      (∀ x y, D (x+y) = D x + D y) ∧ (∀ x y, D (x*y) = x*D y+y*D x) ∧
      D (i X) = 3*y^2 ∧ D y = i (derivative f) := by
  let p := X^3 - C f
  let l := algebraMap (AdjoinRoot p) K
  let i := l.comp (AdjoinRoot.of p)
  let y := l (AdjoinRoot.root p)
  have hy : y^3 = i f := by
    have e := AdjoinRoot.mk_self (f := p)
    change AdjoinRoot.mk p (X^3 - C f) = 0 at e
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at e
    exact (map_pow l _ _).symm.trans (congrArg l e)
  obtain ⟨j,hj⟩ := jet i (3*y^2)
  let z : TrivSqZeroExt K K := (y, i (derivative f))
  have hz : eval₂ j z p = 0 := by
    rw [show p = X^3-C f from rfl,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
    apply TrivSqZeroExt.ext
    · rw [fst_pow,(hj f).1];exact hy
    · rw [(hj f).2,pow_succ,sq]
      change y*y*i (derivative f) + (y*i (derivative f) + i (derivative f)*y)*y = _
      ring
  let J := AdjoinRoot.lift j z hz
  have he : (fstHom K K K).toRingHom.comp J = l := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      change (AdjoinRoot.lift j z hz (AdjoinRoot.of p a)).fst = i a
      rw [AdjoinRoot.lift_of]
      exact (hj a).1
    · change (AdjoinRoot.lift j z hz (AdjoinRoot.root p)).fst = y
      rw [AdjoinRoot.lift_root];rfl
  obtain ⟨D,ha,hm,hd⟩ := fractionJet (K := K) J (fun a => DFunLike.congr_fun he a)
  refine ⟨i,y,D,hy,ha,hm,?_,?_⟩
  · change D (algebraMap (AdjoinRoot p) K (AdjoinRoot.of p X)) = _
    rw [hd,show J = _ from rfl,AdjoinRoot.lift_of,(hj X).2,derivative_X,map_one,one_mul]
  · change D (algebraMap (AdjoinRoot p) K (AdjoinRoot.root p)) = _
    rw [hd,show J = _ from rfl,AdjoinRoot.lift_root];rfl

open ZeroPlace

lemma poly_mem [CharZero K] (V : ValuationSubring K) (hV : ∀ q : ℚ, (q:K) ∈ V)
    (i : ℚ[X] →+* K) (hx : i X ∈ V) (p : ℚ[X]) : i p ∈ V := by
  induction p using Polynomial.induction_on with
  | C c =>
    have e : i.comp C = Rat.castHom K := Subsingleton.elim _ _
    exact (show i (C c) = (c:K) from DFunLike.congr_fun e c).symm ▸ hV c
  | add p q hp hq =>
    rw [map_add]
    exact V.toSubring.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul]
    exact V.toSubring.mul_mem ih hx

lemma cube_mem (V : ValuationSubring K) (x : K) (h : x^3 ∈ V) : x ∈ V := by
  rw [← V.valuation_le_one_iff,map_pow] at h
  exact (V.valuation_le_one_iff x).mp ((pow_le_one_iff_of_nonneg
    zero_le (by decide : (3:ℕ) ≠ 0)).mp h)

lemma witness (V : ValuationSubring K) (D : K → K) (x : K) (hx : x ∈ V)
    (h : D x ∉ V.nonunits) : ∃ z ∈ V, ∃ y ∈ V, y * D z = 1 := by
  rw [V.mem_nonunits_iff_or,not_or,not_not] at h
  exact ⟨x,hx,_,h.2,inv_mul_cancel₀ h.1⟩

lemma third [CharZero K] (V : ValuationSubring K) (hV : ∀ q : ℚ, (q:K) ∈ V) :
    (3:K)⁻¹ ∈ V := by simpa only [Rat.cast_inv,Rat.cast_ofNat] using hV 3⁻¹

lemma affine [CharZero K] (V : ValuationSubring K) (hV : ∀ q : ℚ, (q:K) ∈ V)
    (f : ℚ[X]) (hsf : Squarefree f) (i : ℚ[X] →+* K) (y : K) (hy : y^3 = i f)
    (D : K → K) (dx : D (i X) = 3*y^2) (dy : D y = i (derivative f))
    (hx : i X ∈ V) : ∃ z ∈ V, ∃ w ∈ V, w * D z = 1 := by
  have hp := poly_mem V hV i hx
  have hv : y ∈ V := cube_mem V _ (by rw [hy]; exact hp f)
  by_cases h : D (i X) ∈ V.nonunits
  · apply witness V D y hv
    rw [dy]
    rw [dx] at h
    have h' := times V (third V hV) h
    rw [inv_mul_cancel_left₀ (by norm_num : (3:K) ≠ 0)] at h'
    have hn := times V hv h'
    rw [← pow_succ',hy] at hn
    intro hd
    have hc : IsCoprime f (derivative f) := PerfectField.separable_iff_squarefree.mpr hsf
    obtain ⟨u,v,e⟩ := hc
    have he := V.nonunits.add_mem (times V (hp u) hn) (times V (hp v) hd)
    rw [← map_mul,← map_mul,← map_add,e,map_one] at he
    exact notBad V he
  · exact witness V D _ hx h

open ZeroPlace
lemma dominant [CharZero K] (V : ValuationSubring K) (hV : ∀ q : ℚ, (q:K) ∈ V)
    (f : ℚ[X]) (hf : f ≠ 0) (i : ℚ[X] →+* K) (hx : i X ∉ V) :
    ∃ a : K, a ≠ 0 ∧ a⁻¹ ∈ V ∧ a * i X ^ f.natDegree = i f := by
  let j := eval₂RingHom (i.comp C) (i X)⁻¹
  have hj : j X ∈ V.nonunits := by
    rw [show j X = (i X)⁻¹ by simp [j]]
    exact V.inv_mem_nonunits_iff.mpr (.inr hx)
  have h : j f.reverse ∉ V.nonunits := by
    intro h
    let c := f.leadingCoeff
    have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hf
    have hp := poly_mem V hV j (ValuationSubring.nonunits_le hj)
    have h' := times V (hp f.reverse.divX) hj
    have e := congrArg j (divX_mul_X_add f.reverse)
    rw [map_add,map_mul,coeff_zero_reverse] at e
    have hn : j (C c) ∈ V.nonunits := by
      rw [show c = f.leadingCoeff from rfl,eq_sub_of_add_eq' e]
      exact V.nonunits.sub_mem h h'
    have he := times V (hp (C c⁻¹)) hn
    rw [← map_mul,← map_mul,inv_mul_cancel₀ hc,map_one,map_one] at he
    exact notBad V he
  rw [V.mem_nonunits_iff_or,not_or,not_not] at h
  have hx' : i X ≠ 0 := fun hz => hx (hz.symm ▸ V.toSubring.zero_mem)
  let := invertibleOfNonzero hx'
  have he := eval₂_reverse_mul_pow (i.comp C) (i X) f
  rw [_root_.invOf_eq_inv] at he
  have e : eval₂RingHom (i.comp C) (i X) = i :=
    Polynomial.ringHom_ext (by intro a;rw [coe_eval₂RingHom,eval₂_C];rfl) (by simp)
  exact ⟨_,h.1,h.2,he.trans (DFunLike.congr_fun e f)⟩

lemma infinity [CharZero K] (V : ValuationSubring K) (hV : ∀ q : ℚ, (q:K) ∈ V)
    (f : ℚ[X]) (hdeg : 4 ≤ f.natDegree) (i : ℚ[X] →+* K) (y : K) (hy : y^3 = i f)
    (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (dx : D (i X) = 3*y^2) (hx : i X ∉ V) : ∃ z ∈ V, ∃ w ∈ V, w * D z = 1 := by
  have hn : i X ≠ 0 := fun hz => hx (hz.symm ▸ V.toSubring.zero_mem)
  have hx' : (i X)⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left hx
  have hf : f ≠ 0 := by rintro rfl; simp at hdeg
  obtain ⟨a,ha,hv,e⟩ := dominant V hV f hf i hx
  rw [← e] at hy
  have hy' : y ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 3 ≠ 0)] at hy
    exact mul_ne_zero ha (pow_ne_zero _ hn) hy.symm
  obtain ⟨n,hdeg'⟩ := Nat.exists_eq_add_of_le (show 3 ≤ f.natDegree by omega)
  have hb : i X / y ∈ V := by
    apply cube_mem
    rw [div_pow,hy,hdeg',pow_add,show i X ^ 3 / (a * (i X ^ 3 * i X ^ n)) =
      a⁻¹ * ((i X)⁻¹)^n by rw [inv_pow];field_simp]
    exact V.toSubring.mul_mem hv (V.toSubring.pow_mem hx' n)
  refine ⟨_,hx',_,V.toSubring.neg_mem (V.toSubring.mul_mem (third V hV)
    (V.toSubring.pow_mem hb 2)),?_⟩
  rw [inverse D mul _ hn,dx]
  field_simp


theorem noZeros (f : ℚ[X]) (hs : Squarefree f) (hd : 4 ≤ f.natDegree)
    [IsDomain (AdjoinRoot (X^3 - C f))]
    (K : Type*) [Field K] [CharZero K] [Algebra (AdjoinRoot (X^3 - C f)) K]
    [IsFractionRing (AdjoinRoot (X^3 - C f)) K] :
    ∃ D : K → K, (∀ x y, D (x+y) = D x + D y) ∧ (∀ x y, D (x*y) = x*D y+y*D x) ∧
    ∀ V : ValuationSubring K, (∀ q : ℚ, (q:K) ∈ V) →
      ∃ z ∈ V, ∃ w ∈ V, w * D z = 1 := by
  obtain ⟨i,y,D,hy,ha,hm,dx,dy⟩ := curveJet f K
  refine ⟨D,ha,hm,fun V hv => ?_⟩
  by_cases hx : i X ∈ V
  · exact affine V hv f hs i y hy D dx dy hx
  · exact infinity V hv f hd i y hy D hm dx hx
end CubicVector
end
end

section
open Polynomial
noncomputable section
namespace CubicDimension
open OMA.S_mo_244299
lemma absTrdeg (A B : Type) [CommRing A] [CharZero A] [CommRing B] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] :
    Algebra.trdeg ℤ A + Algebra.trdeg A B = Algebra.trdeg ℤ B :=
  trdeg_add_eq ℤ A

lemma fracTrdeg (A K : Type) [CommRing A] [IsDomain A] [CharZero A] [Field K]
    [Algebra A K] [IsFractionRing A K] :
    Algebra.trdeg ℤ K = Algebra.trdeg ℤ A := by
  have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  rw [← trdeg_add_eq ℤ A (A := K),trdeg_eq_zero (R := A) (A := K),add_zero]

lemma coverTrdeg (f : ℚ[X]) [IsDomain (curveRing f)] (K : Type) [Field K]
    [Algebra (curveRing f) K] [IsFractionRing (curveRing f) K] :
    Algebra.trdeg ℤ K = 1 := by
  let p := X^3 - C f
  have hm : p.Monic := monic_X_pow_sub_C f (by decide)
  have : Module.Finite ℚ[X] (curveRing f) := hm.finite_adjoinRoot
  have : FaithfulSMul ℚ[X] (curveRing f) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (AdjoinRoot.of.injective_of_degree_ne_zero (f := p) (by
        rw [show p = _ from rfl,degree_X_pow_sub_C (by decide : 0 < 3)]
        norm_num))
  have : CharZero (curveRing f) := by
    have hi := FaithfulSMul.algebraMap_injective ℚ[X] (curveRing f)
    exact ⟨fun a b hab => Nat.cast_injective (R := ℚ[X]) (hi (by simpa only [map_natCast] using hab))⟩
  have : Algebra.IsAlgebraic ℚ[X] (curveRing f) := Algebra.IsIntegral.isAlgebraic
  have hq : Algebra.trdeg ℤ ℚ = 0 := by
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact trdeg_eq_zero
  rw [fracTrdeg (curveRing f) K,← absTrdeg ℚ[X] (curveRing f),
    trdeg_eq_zero (R := ℚ[X]) (A := curveRing f),add_zero,← absTrdeg ℚ ℚ[X],
    Polynomial.trdeg_of_isDomain,hq,zero_add]

lemma atMostOne (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    (K : Type) [Field K] [CharZero K] (h : Algebra.trdeg ℤ K = 1)
    (A : Subring K) [IsFractionRing A K] {n : ℕ}
    (g : MvPolynomial (Fin n) R →+* A) (he : g.Etale) : n ≤ 1 := by
  let := g.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) R) A := RingHom.etale_algebraMap.mp he
  have : Module.Flat (MvPolynomial (Fin n) R) A := inferInstance
  have h₁ : Algebra.trdeg ℤ A = 1 := (fracTrdeg A K).symm.trans h
  rw [← trdeg_add_eq ℤ (MvPolynomial (Fin n) R) (A := A),
    ← trdeg_add_eq ℤ R (A := MvPolynomial (Fin n) R),MvPolynomial.trdeg_of_isDomain,
    Cardinal.lift_id,Cardinal.mk_fin] at h₁
  have h₂ : (n : Cardinal) ≤ 1 := by
    rw [← h₁]
    exact le_trans le_add_self le_self_add
  exact_mod_cast h₂

lemma oneParameter (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    (S : Submonoid ℤ) [IsLocalization S R] (K : Type) [Field K] [CharZero K]
    (h : Algebra.trdeg ℤ K = 1)
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) (hne : ∃ x, D x ≠ 0)
    (A : Subring K) [IsFractionRing A K] (f : R →+* A) (hf : f.IsStandardSmooth) :
    ∃ g : R[X] →+* A, g.Etale := by
  obtain ⟨n,g,_,he⟩ := hf.exists_etale_mvPolynomial
  have hle := atMostOne R K h A g he
  interval_cases n
  · let e := (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv
    let i := g.comp e.toRingHom
    have hi : i.Etale := RingHom.Etale.respectsIso.2 _ e he
    let := i.toAlgebra
    have : Algebra.Etale R A := RingHom.etale_algebraMap.mp hi
    have hD : ∀ a : A, D a ∈ Submodule.span A {(0:K)} := by
      apply ChartPlace.constrain A R D add mul
      intro r
      have hc := ChartPlace.constants S (A.subtype.comp (algebraMap R A)) D add mul r
      change D (algebraMap R A r) = 0 at hc
      rw [hc]
      exact Submodule.zero_mem _
    exact ((ChartPlace.nonzero A D mul hne 0 hD).1 rfl).elim
  · exact ⟨_,RingHom.Etale.respectsIso.2 g (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingEquiv he⟩

lemma canonical (R : Type) [CommRing R] (S : Submonoid ℤ)
    [a : Algebra ℤ R] [h : IsLocalization S R] :
    ∀ b : Algebra ℤ R, letI := b; IsLocalization S R := by
  intro b
  rw [Subsingleton.elim b a]
  exact h

lemma localization : ∀ b : Algebra ℤ Z3, letI := b; IsLocalization P3.primeCompl Z3 :=
  canonical Z3 P3.primeCompl

lemma intLoc (R : Type) [CommRing R] (S : Submonoid ℤ)
    (h : ∀ b : Algebra ℤ R, letI := b; IsLocalization S R) : IsLocalization S R := h _

lemma compareField {A K : Type} [CommRing A] [IsDomain A] [Field K]
    (e : FractionRing A ≃+* K) :
    ∃ _ : Algebra A K, IsFractionRing A K := by
  let := (e.toRingHom.comp (algebraMap A (FractionRing A))).toAlgebra
  let i : FractionRing A ≃ₐ[A] K := { e with commutes' := fun _ => rfl }
  exact ⟨_,IsFractionRing.of_algEquiv i⟩

lemma fromCover (f : ℚ[X]) (hs : Squarefree f) (hd : 4 ≤ f.natDegree)
    [IsDomain (curveRing f)] (K : Type) [Field K] (e : FractionRing (curveRing f) ≃+* K)
    {ι : Type} [Finite ι] (A : ι → Subring K)
    (hA : ∀ i, IsFractionRing (A i) K ∧ ∃ j : Z3 →+* A i, j.IsStandardSmooth)
    (hc : ∀ V : ValuationSubring K, (3:K)⁻¹ ∉ V → ∃ i, A i ≤ V.toSubring) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧
      (∃ h3 : (3:K) ∈ V, IsLocalRing.maximalIdeal V = Ideal.span {⟨3,h3⟩}) ∧
      (∃ x : IsLocalRing.ResidueField V, ∀ p : ℤ[X], (∃ i : ℕ, ¬ (3:ℤ) ∣ p.coeff i) →
        eval₂ (Int.castRingHom (IsLocalRing.ResidueField V)) x p ≠ 0) ∧
      (∀ (F : Type) [Field F] [Fintype F], CharP F 3 →
        IsEmpty (IsLocalRing.ResidueField V ≃+* RatFunc F)) := by
  obtain ⟨alg,hf⟩ := compareField e
  let i := (algebraMap (curveRing f) K).comp ((AdjoinRoot.of (X^3 - C f)).comp C)
  have : CharZero K := ⟨fun a b hab => Nat.cast_injective (R := ℚ)
    (i.injective (by simpa only [map_natCast] using hab))⟩
  have ht := coverTrdeg f K
  obtain ⟨D,ha,hm,hg⟩ := CubicVector.noZeros f hs hd K
  obtain ⟨x,_,_,_,hx⟩ := hg ⊤ (fun _ => ValuationSubring.mem_top _)
  have hn : ∃ x, D x ≠ 0 := ⟨x,fun h => zero_ne_one (by rwa [h,mul_zero] at hx)⟩
  have := SmoothCover.z3char
  have := SmoothCover.dvr
  have hfrac (i : ι) : IsFractionRing (A i) K := (hA i).1
  have hloc := intLoc Z3 P3.primeCompl localization
  have hp (k : ι) : ∃ g : Z3[X] →+* A k, g.Etale := by
    obtain ⟨j,hj⟩ := (hA k).2
    exact oneParameter Z3 P3.primeCompl K ht D ha hm hn (A k) j hj
  choose g hge using hp
  let a (k : ι) := (g k).toAlgebra
  have het (i : ι) : Algebra.Etale Z3[X] (A i) := RingHom.etale_algebraMap.mp (hge i)
  have hnoeth (i : ι) : IsNoetherianRing (A i) := Algebra.FiniteType.isNoetherianRing Z3[X] (A i)
  exact ChartPlace.charts Z3 SmoothCover.prime P3.primeCompl A hc D ha hm hg

end CubicDimension
end
end

open AlgebraicGeometry CategoryTheory Limits Polynomial
open OMA.S_mo_244299

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/358802
-- Credit: @csjune
-- Auxiliary lemmas on Eisenstein irreducibility and on subfields between
-- the rational function field and its cubes.
namespace CubicConclusion
private lemma curveRing_isDomain {f : ℚ[X]} (hsf : Squarefree f) (hdeg : 4 ≤ f.natDegree) :
    IsDomain (curveRing f) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hf_nu : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_nu hf0
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hP_prime : (Ideal.span ({q} : Set ℚ[X])).IsPrime :=
    (Ideal.span_singleton_prime hq_prime.ne_zero).mpr hq_prime
  let g : ℚ[X][X] := X ^ 3 - C f
  have hg_monic : g.Monic := by
    dsimp only [g]
    exact Polynomial.monic_X_pow_sub_C f (by decide)
  have hg_natDeg : g.natDegree = 3 := by
    dsimp only [g]
    exact Polynomial.natDegree_X_pow_sub_C
  have hg_deg : g.degree = 3 := by
    rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_natDeg]
    rfl
  have hg_irr : Irreducible g := by
    refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ hg_monic.isPrimitive
    · rw [hg_monic.leadingCoeff]
      exact hP_prime.one_notMem
    · intro n hn
      rw [hg_deg] at hn
      have hn3 : n < 3 := by exact_mod_cast hn
      dsimp only [g]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      have hne : n ≠ 3 := by omega
      simp only [if_neg hne, zero_sub]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [ite_true]
        exact Ideal.mem_span_singleton.mpr (dvd_neg.mpr hq_dvd)
      · simp only [if_neg hn0, neg_zero]
        exact Ideal.zero_mem _
    · rw [hg_deg]
      decide
    · dsimp only [g]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      simp only [show (0 : ℕ) ≠ 3 by decide, ite_false, ite_true, zero_sub]
      rw [Ideal.span_singleton_pow, Ideal.neg_mem_iff, Ideal.mem_span_singleton]
      intro hq2
      rw [pow_two] at hq2
      exact hq_irr.not_isUnit (hsf q hq2)
  have hg_prime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
  have hI_prime : (Ideal.span ({g} : Set ℚ[X][X])).IsPrime :=
    (Ideal.span_singleton_prime hg_prime.ne_zero).mpr hg_prime
  exact Ideal.Quotient.isDomain (Ideal.span ({g} : Set ℚ[X][X]))

private lemma three_eq_zero_of_char3 {A : Type*} [CommRing A] [CharP A 3] : (3 : A) = 0 := by
  exact_mod_cast CharP.cast_eq_zero A 3

private lemma add_cube_of_three_eq_zero {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (a b : A) :
    (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  linear_combination (a ^ 2 * b + a * b ^ 2) * h3

private lemma sub_cube_of_three_eq_zero {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (a b : A) :
    (a - b) ^ 3 = a ^ 3 - b ^ 3 := by
  linear_combination (-a ^ 2 * b + a * b ^ 2) * h3

private lemma residueField_three_eq_zero {K : Type*} [Field K] (R : ValuationSubring K)
    (h3 : (3 : K) ∈ R) (hmax : IsLocalRing.maximalIdeal R = Ideal.span {⟨3, h3⟩}) :
    (3 : IsLocalRing.ResidueField R) = 0 := by
  have hmem : (⟨3, h3⟩ : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [hmax]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hq : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (⟨3, h3⟩ : R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hcast : ((⟨3, h3⟩ : R) : R) = (3 : R) := rfl
  rw [hcast, map_ofNat] at hq
  exact hq

private lemma coeff_comp_X_pow_three (p : Polynomial ℤ) (i : ℕ) :
    (p.comp (X ^ 3)).coeff (3 * i) = p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq]
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_monomial]
    by_cases h : n = i
    · subst h; simp
    · have h3 : 3 * n ≠ 3 * i := by omega
      have h3' : 3 * i ≠ 3 * n := Ne.symm h3
      simp [h, h3']

private lemma algebraic_lift_cube {k1 k2 : Type*} [Field k1] [Field k2]
    (φ : k1 →+* k2) (hcube : ∀ z : k2, z ^ 3 ∈ Set.range φ)
    (halg : ∀ y : k1, ∃ p : Polynomial ℤ, (∃ i : ℕ, ¬ (3 : ℤ) ∣ p.coeff i) ∧
      Polynomial.eval₂ (Int.castRingHom k1) y p = 0)
    (t : k2) :
    ∃ q : Polynomial ℤ, (∃ j : ℕ, ¬ (3 : ℤ) ∣ q.coeff j) ∧
      Polynomial.eval₂ (Int.castRingHom k2) t q = 0 := by
  obtain ⟨y, hy⟩ := hcube t
  obtain ⟨p, ⟨i, hi⟩, hp⟩ := halg y
  refine ⟨p.comp (X ^ 3), ⟨3 * i, by rwa [coeff_comp_X_pow_three]⟩, ?_⟩
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, ← hy]
  have hcomp : Int.castRingHom k2 = φ.comp (Int.castRingHom k1) := by
    ext
    simp
  rw [hcomp, ← Polynomial.hom_eval₂, hp, map_zero]

private lemma poly_cube_decomp {F : Type} [Field F] [Fintype F] (hF3 : CharP F 3)
    (p : Polynomial F) :
    ∃ q0 q1 q2 : Polynomial F, p = q0 ^ 3 + q1 ^ 3 * X + q2 ^ 3 * X ^ 2 := by
  have h3F : (3 : F) = 0 := three_eq_zero_of_char3
  have h3P : (3 : Polynomial F) = 0 := by
    have : (3 : Polynomial F) = C (3 : F) := (map_ofNat C 3).symm
    rw [this, h3F, map_zero]
  have hsurj : Function.Surjective (fun a : F => a ^ 3) := by
    apply Finite.injective_iff_surjective.mp
    intro a b hab
    dsimp only at hab
    have hsub : (a - b) ^ 3 = 0 := by
      rw [sub_cube_of_three_eq_zero h3F, hab, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    obtain ⟨a0, a1, a2, rfl⟩ := ih1
    obtain ⟨b0, b1, b2, rfl⟩ := ih2
    refine ⟨a0 + b0, a1 + b1, a2 + b2, ?_⟩
    rw [add_cube_of_three_eq_zero h3P, add_cube_of_three_eq_zero h3P,
      add_cube_of_three_eq_zero h3P]
    ring
  | monomial n c =>
    obtain ⟨d, rfl⟩ := hsurj c
    let base : Polynomial F := C d * X ^ (n / 3)
    have hbase : base ^ 3 = C (d ^ 3) * X ^ (3 * (n / 3)) := by
      dsimp only [base]
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (n / 3) 3]
    have hmon : Polynomial.monomial n (d ^ 3) = C (d ^ 3) * X ^ n :=
      (Polynomial.C_mul_X_pow_eq_monomial).symm
    rw [hmon]
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
    · refine ⟨base, 0, 0, ?_⟩
      simp only [zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero, hbase]
      have hn : 3 * (n / 3) = n := by omega
      rw [hn]
    · refine ⟨0, base, 0, ?_⟩
      simp only [zero_pow (by decide : 3 ≠ 0), zero_add, zero_mul, add_zero, hbase]
      have hn : n = 3 * (n / 3) + 1 := by omega
      rw [mul_assoc, ← pow_succ]
      conv_lhs => rw [hn]
    · refine ⟨0, 0, base, ?_⟩
      simp only [zero_pow (by decide : 3 ≠ 0), zero_add, zero_mul, hbase]
      have hn : n = 3 * (n / 3) + 2 := by omega
      conv_lhs => rw [hn, pow_add]
      rw [mul_assoc]

private lemma ratFunc_cube_decomp {F : Type} [Field F] [Fintype F] (hF3 : CharP F 3)
    (w : RatFunc F) :
    ∃ a0 a1 a2 : RatFunc F,
      w = a0 ^ 3 + a1 ^ 3 * RatFunc.X + a2 ^ 3 * RatFunc.X ^ 2 := by
  obtain ⟨q0, q1, q2, hq⟩ := poly_cube_decomp hF3 (w.num * w.denom ^ 2)
  let emb : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hd_ne : emb w.denom ≠ 0 := by
    intro h0
    exact RatFunc.denom_ne_zero w (RatFunc.algebraMap_injective F (by simpa [emb] using h0))
  refine ⟨emb q0 / emb w.denom, emb q1 / emb w.denom, emb q2 / emb w.denom, ?_⟩
  have hw : w = emb w.num / emb w.denom := (RatFunc.num_div_denom w).symm
  have hmap := congrArg emb hq
  simp only [map_add, map_mul, map_pow] at hmap
  have hX : emb X = RatFunc.X := RatFunc.algebraMap_X
  rw [hX] at hmap
  conv_lhs => rw [hw]
  have hd3_ne : (emb w.denom) ^ 3 ≠ 0 := pow_ne_zero 3 hd_ne
  apply mul_right_cancel₀ hd3_ne
  calc (emb w.num / emb w.denom) * (emb w.denom) ^ 3
      = emb w.num * (emb w.denom) ^ 2 := by field_simp [hd_ne]
    _ = (emb q0) ^ 3 + (emb q1) ^ 3 * RatFunc.X + (emb q2) ^ 3 * RatFunc.X ^ 2 := hmap
    _ = ((emb q0 / emb w.denom) ^ 3 + (emb q1 / emb w.denom) ^ 3 * RatFunc.X +
          (emb q2 / emb w.denom) ^ 3 * RatFunc.X ^ 2) * (emb w.denom) ^ 3 := by
        field_simp [hd_ne]

private lemma ratFunc_X_not_cube {F : Type} [Field F] (w : RatFunc F) :
    w ^ 3 ≠ RatFunc.X := by
  intro h
  let emb : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hd_ne_p : w.denom ≠ 0 := RatFunc.denom_ne_zero w
  have hd_ne : emb w.denom ≠ 0 := fun h0 =>
    hd_ne_p (RatFunc.algebraMap_injective F (by simpa [emb] using h0))
  have hw : w = emb w.num / emb w.denom := (RatFunc.num_div_denom w).symm
  rw [hw, div_pow] at h
  have hmul : (emb w.num) ^ 3 = RatFunc.X * (emb w.denom) ^ 3 := by
    have hd3 : (emb w.denom) ^ 3 ≠ 0 := pow_ne_zero 3 hd_ne
    exact (div_eq_iff hd3).mp h
  have hpoly : w.num ^ 3 = Polynomial.X * w.denom ^ 3 := by
    apply RatFunc.algebraMap_injective F
    simpa [emb, map_mul, map_pow, RatFunc.algebraMap_X] using hmul
  have hnum_ne : w.num ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hpoly
    have hX : (Polynomial.X : Polynomial F) ≠ 0 := Polynomial.X_ne_zero
    have hd3 : w.denom ^ 3 ≠ 0 := pow_ne_zero 3 hd_ne_p
    exact mul_ne_zero hX hd3 hpoly.symm
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 3 hd_ne_p),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  omega

private lemma subfield_between_cubes_dichotomy {F : Type} [Field F] [Fintype F]
    (hF3 : CharP F 3) (L : Subfield (RatFunc F))
    (hcubes : ∀ w : RatFunc F, w ^ 3 ∈ L) :
    (∀ w : RatFunc F, w ∈ L) ∨ (∀ u ∈ L, ∃ w : RatFunc F, u = w ^ 3) := by
  by_cases hall : ∀ u ∈ L, ∃ w : RatFunc F, u = w ^ 3
  · exact Or.inr hall
  · left
    push Not at hall
    obtain ⟨u, huL, hunot⟩ := hall
    obtain ⟨a0, a1, a2, hu_eq⟩ := ratFunc_cube_decomp hF3 u
    have h3R : (3 : RatFunc F) = 0 := by
      have h3F : (3 : F) = 0 := three_eq_zero_of_char3
      have : (3 : RatFunc F) = algebraMap F (RatFunc F) 3 :=
        (map_ofNat (algebraMap F (RatFunc F)) 3).symm
      rw [this, h3F, map_zero]
    have hX_mem : RatFunc.X ∈ L := by
      have ha0L : a0 ^ 3 ∈ L := hcubes a0
      have ha1L : a1 ^ 3 ∈ L := hcubes a1
      have ha2L : a2 ^ 3 ∈ L := hcubes a2
      have hsubL : a1 ^ 3 * RatFunc.X + a2 ^ 3 * RatFunc.X ^ 2 ∈ L := by
        have : a1 ^ 3 * RatFunc.X + a2 ^ 3 * RatFunc.X ^ 2 = u - a0 ^ 3 := by
          rw [hu_eq]; ring
        rw [this]
        exact L.sub_mem huL ha0L
      by_cases ha2_zero : a2 = 0
      · have ha1_ne : a1 ≠ 0 := by
          intro h1
          rw [h1, ha2_zero] at hu_eq
          simp only [zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero] at hu_eq
          exact hunot a0 hu_eq
        rw [ha2_zero, zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero] at hsubL
        have hinvL : (a1 ^ 3)⁻¹ ∈ L := L.inv_mem ha1L
        have hmulL := L.mul_mem hinvL hsubL
        have ha13_ne : a1 ^ 3 ≠ 0 := pow_ne_zero 3 ha1_ne
        simpa [← mul_assoc, inv_mul_cancel₀ ha13_ne] using hmulL
      · have ha23_ne : a2 ^ 3 ≠ 0 := pow_ne_zero 3 ha2_zero
        let c : RatFunc F := a1 ^ 3 / a2 ^ 3
        have hcL : c ∈ L := L.div_mem ha1L ha2L
        let v : RatFunc F := RatFunc.X ^ 2 + c * RatFunc.X
        have hvL : v ∈ L := by
          have : v = (a2 ^ 3)⁻¹ * (a1 ^ 3 * RatFunc.X + a2 ^ 3 * RatFunc.X ^ 2) := by
            dsimp only [v, c]
            field_simp [ha23_ne]
            ring
          rw [this]
          exact L.mul_mem (L.inv_mem ha2L) hsubL
        have hX3L : RatFunc.X ^ 3 ∈ L := hcubes RatFunc.X
        have hc3L : c ^ 3 ∈ L := hcubes c
        have hcombL : (RatFunc.X ^ 3 - c ^ 3) * RatFunc.X ∈ L := by
          have hid : (RatFunc.X ^ 3 - c ^ 3) * RatFunc.X =
              v ^ 2 - c ^ 2 * v - 2 * c * RatFunc.X ^ 3 := by
            dsimp only [v]
            ring
          rw [hid]
          refine L.sub_mem (L.sub_mem (L.pow_mem hvL 2) (L.mul_mem (L.pow_mem hcL 2) hvL)) ?_
          have h2L : (2 : RatFunc F) ∈ L := by
            rw [show (2 : RatFunc F) = 1 + 1 by norm_num]
            exact L.add_mem L.one_mem L.one_mem
          exact L.mul_mem (L.mul_mem h2L hcL) hX3L
        have hdenom_ne : RatFunc.X ^ 3 - c ^ 3 ≠ 0 := by
          intro h0
          have hsub0 : (RatFunc.X - c) ^ 3 = 0 := by
            rw [sub_cube_of_three_eq_zero h3R, h0]
          have hXc : RatFunc.X = c := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0)
          exact ratFunc_X_not_cube (a1 / a2) (by
            rw [div_pow]
            exact hXc.symm)
        have hdenomL : RatFunc.X ^ 3 - c ^ 3 ∈ L := L.sub_mem hX3L hc3L
        have hmulL := L.mul_mem (L.inv_mem hdenomL) hcombL
        simpa [← mul_assoc, inv_mul_cancel₀ hdenom_ne] using hmulL
    intro w
    obtain ⟨b0, b1, b2, rfl⟩ := ratFunc_cube_decomp hF3 w
    exact L.add_mem (L.add_mem (hcubes b0) (L.mul_mem (hcubes b1) hX_mem))
      (L.mul_mem (hcubes b2) (L.pow_mem hX_mem 2))

private lemma iso_ratFunc_of_cube_range {F kR : Type} [Field F] [Fintype F] [Field kR]
    (hF3 : CharP F 3) (h3kR : (3 : kR) = 0)
    (ι : RatFunc F →+* kR) (hcube : ∀ z : kR, z ^ 3 ∈ Set.range ι) :
    Nonempty (kR ≃+* RatFunc F) := by
  classical
  have hι_inj : Function.Injective ι := ι.injective
  let f : kR → RatFunc F := fun z => Classical.choose (hcube z)
  have hf_spec : ∀ z : kR, ι (f z) = z ^ 3 := fun z => Classical.choose_spec (hcube z)
  let ψ : kR →+* RatFunc F :=
    { toFun := f
      map_one' := hι_inj (by rw [hf_spec, map_one, one_pow])
      map_mul' := fun x y => hι_inj (by rw [hf_spec, map_mul, hf_spec, hf_spec, mul_pow])
      map_zero' := hι_inj (by rw [hf_spec, map_zero, zero_pow (by decide : 3 ≠ 0)])
      map_add' := fun x y => hι_inj (by
        rw [hf_spec, map_add, hf_spec, hf_spec, add_cube_of_three_eq_zero h3kR]) }
  have hψ_inj : Function.Injective ψ := ψ.injective
  have hψ_ι : ∀ w : RatFunc F, ψ (ι w) = w ^ 3 := fun w =>
    hι_inj (by change ι (f (ι w)) = ι (w ^ 3); rw [hf_spec, map_pow])
  have hcubes : ∀ w : RatFunc F, w ^ 3 ∈ ψ.fieldRange := fun w =>
    ⟨ι w, hψ_ι w⟩
  rcases subfield_between_cubes_dichotomy hF3 ψ.fieldRange hcubes with hsurj | hcub
  · refine ⟨RingEquiv.ofBijective ψ ⟨hψ_inj, fun w => ?_⟩⟩
    exact hsurj w
  · refine ⟨(RingEquiv.ofBijective ι ⟨hι_inj, fun z => ?_⟩).symm⟩
    obtain ⟨w, hw⟩ := hcub (ψ z) ⟨z, rfl⟩
    refine ⟨w, ?_⟩
    have hcube_eq : (ι w) ^ 3 = z ^ 3 := by
      calc (ι w) ^ 3 = ι (w ^ 3) := (map_pow ι w 3).symm
        _ = ι (ψ z) := by rw [← hw]
        _ = z ^ 3 := hf_spec z
    have hsub : (ι w - z) ^ 3 = 0 := by
      rw [sub_cube_of_three_eq_zero h3kR, hcube_eq, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)


end CubicConclusion
open CubicConclusion

theorem OMA.solution : type_of% @OMA.S_mo_244299.main := by
  intro f hsf hdeg
  rintro ⟨X,π,hsm,hpr,hint,⟨e⟩⟩
  have hdom : IsDomain (curveRing f) := curveRing_isDomain hsf hdeg
  have := SmoothCover.integralModel π
  have := SmoothCover.openImmersion
  obtain ⟨e'⟩ := SmoothCover.restrictField (pullback.fst π OMA.S_mo_244299.genericPoint)
  let j := e.trans e'.symm
  obtain ⟨ι,hι,A,hA,hc⟩ := SmoothCover.cover π
  obtain ⟨R,hDVR,hm,⟨t,ht_trans⟩,hnot_rat⟩ :=
    CubicDimension.fromCover f hsf hdeg X.functionField j A hA hc
  obtain ⟨alg,fr⟩ := CubicDimension.compareField j
  obtain ⟨V,h3V,h3V_inv,φ,hcube⟩ := CubicPlace.cubicPlace f R hm
  obtain ⟨h3R,hmaxR⟩ := hm
  have h3kR : (3 : IsLocalRing.ResidueField R) = 0 := residueField_three_eq_zero R h3R hmaxR
  rcases Ruled.ruled V h3V h3V_inv with halg | ⟨F, hF_field, hF_fin, hF3, ⟨e⟩⟩
  · obtain ⟨q, hq_nz, hq_zero⟩ := algebraic_lift_cube φ hcube halg t
    exact ht_trans q hq_nz hq_zero
  · let ι : RatFunc F →+* IsLocalRing.ResidueField R := φ.comp e.symm.toRingHom
    have hcube' : ∀ z : IsLocalRing.ResidueField R, z ^ 3 ∈ Set.range ι := by
      intro z
      obtain ⟨y, hy⟩ := hcube z
      refine ⟨e y, ?_⟩
      change φ (e.symm (e y)) = z ^ 3
      rw [e.symm_apply_apply, hy]
    obtain ⟨iso⟩ := iso_ratFunc_of_cube_range hF3 h3kR ι hcube'
    exact (hnot_rat F hF3).false iso

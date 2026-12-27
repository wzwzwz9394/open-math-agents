import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2

-- Reduction OeisA215926.conjecture_1.R1.H2.R1.H2.R2.H1.R2 of step OeisA215926.conjecture_1.R1.H2.R1.H2.R2.H1
-- Credit: @kumagi
-- Source: https://oeis.org/A215926
/-!
# Finite bounds for the three-prime almost-perfect equation

I. A. N. Shnoudi, On the Almost Perfect Number Conjecture (2026),
https://doi.org/10.5281/zenodo.23674490, Theorem 4.1 and Computation 7.9,
reports an exact search through level 16. The assigned levels are 2 through 11.
Here we give an alternative way to make the search finite, and recover
the largest prime by the component identity. Neither its primality nor
its exponent needs to be checked in the residual tests. The finite tests remain open
in Lean.

At each of the six thresholds p, p^(2e), r, r^(2f), s, s^(2g), replace
the local divisor ratios by fractions with odd numerators. Their product
cannot give the even level ratio. Quantifying that separation bounds each
threshold by a constant times the product of all strictly smaller ones.

For a fast numerical check of H1 and H2, cover e,f ≥ 1 with e+f ≤ 92 by
boxes. The ratio B/A increases in each exponent. Its upper bound on a
variable axis uses p/(p-1) instead of the finite geometric sum divided by
the prime power. Discard a box if B ≥ A at the lower corner. Otherwise,
if A/(A-B) stays in [s,s+1) throughout the box, its fractional part D/Δ
is smallest at the lower corner. Thus r ≥ s or s·D ≥ Δ there excludes
the entire box. Bisect or peel a row off any remaining nonsingleton box.
An external integer check of the two tests covered 1,062,432 prime pairs.
The Lean argument below does not rely on that computation.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H1_R2

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma
open OMA.R_OeisA215926_conjecture_1_R1_H2_R1

lemma row {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 1 ≤ e) :
    let x := p^(2*e)
    let S := σ 1 x
    p ≤ x ∧ x ≤ S ∧ S ≤ 2*x ∧ Odd S ∧ (p-1)*S+1 = p*x := by
  intro x S
  have pp := hp.two_le
  have xp : p ≤ x := Nat.le_self_pow (by omega) _
  have eq : (p-1)*S+1 = p*x := by
    have z := sigma_prime_pow_mul p (2*e) hp
    rw [pow_succ] at z
    have h : ((p:ℤ)-1) * S + 1 = (p:ℤ) * x := by
      unfold S x
      push_cast
      linarith only [z]
    zify [show 1 ≤ p by omega]
    exact h
  have hb : x ≤ S := by
    by_contra! h
    have u := Nat.mul_le_mul_left (p-1) h
    have v := Nat.sub_add_cancel (show 1 ≤ p by omega)
    nlinarith
  have hu : S ≤ 2*x := by
    have h : p ≤ 2*(p-1) := by omega
    nlinarith [Nat.mul_le_mul_right x h, Nat.one_le_iff_ne_zero.mpr (show p-1 ≠ 0 by omega)]
  have odd : Odd S := by
    unfold S x
    rw [sigma_one_apply_prime_pow hp, Nat.odd_iff,geom_sum_mod_two p ho]
    omega
  exact ⟨xp,hb,hu,odd,eq⟩

/-- Exact below the power threshold, geometric limit in the middle, and
one when the prime has not yet been reached. -/
lemma approx (L p x S : ℕ) (hp : 2 ≤ p) (ho : Odd p)
    (hx : p ≤ x) (hs : x ≤ S) (hu : S ≤ 2*x) (odd : Odd S)
    (eq : (p-1)*S+1 = p*x) :
    ∃ u v : ℕ, Odd u ∧ 0 < v ∧ u ≤ 2*v ∧
      v ≤ (if p < L then p else 1) * (if x < L then x else 1) ∧
      L*(S*v) ≤ L*(u*x) + 2*(v*x) ∧ L*(u*x) ≤ L*(S*v) + 2*(v*x) := by
  by_cases h : x < L
  · refine ⟨S,x,odd,by omega,hu,?_,by nlinarith,by nlinarith⟩
    rw [if_pos (hx.trans_lt h),if_pos h]
    exact Nat.le_mul_of_pos_left _ (by omega)
  rw [if_neg h]
  by_cases k : p < L
  · rw [if_pos k,mul_one]
    refine ⟨p,p-1,ho,by omega,by omega,by omega,?_,?_⟩
    · nlinarith only [Nat.mul_le_mul_left L (show S*(p-1) ≤ p*x by nlinarith),Nat.zero_le ((p-1)*x)]
    · have u := Nat.le_mul_of_pos_left x (show 0 < p-1 by omega)
      nlinarith [congrArg (fun t : ℕ => L*t) eq]
  · rw [if_neg k]
    refine ⟨1,1,by decide,by decide,by decide,by decide,?_,?_⟩
    · have u := Nat.mul_le_mul_right (S-x) (show L ≤ p by omega)
      have v := Nat.mul_le_mul_left p (Nat.sub_add_cancel hs).le
      rw [Nat.mul_add] at v
      have w := congrArg (fun t : ℕ => t*S) (Nat.sub_add_cancel (show 1 ≤ p by omega))
      have z := Nat.mul_le_mul_left L (Nat.sub_add_cancel hs).ge
      rw [Nat.mul_add] at z
      nlinarith
    · nlinarith [Nat.mul_le_mul_left L hs]

lemma telescope {L a b c d e f x y z : ℕ}
    (ha : a ≤ 2*x) (hb : b ≤ 2*y) (he : e ≤ 2*y) (hf : f ≤ 2*z)
    (u : L*a ≤ L*d + 2*x) (v : L*b ≤ L*e + 2*y) (w : L*c ≤ L*f + 2*z) :
    L*(a*b*c) ≤ L*(d*e*f) + 24*(x*y*z) := by
  have ab := Nat.mul_le_mul ha hb
  have af := Nat.mul_le_mul ha hf
  have ef := Nat.mul_le_mul he hf
  linarith only [Nat.mul_le_mul_left (a*b) w, Nat.mul_le_mul_left (a*f) v,
    Nat.mul_le_mul_left (e*f) u, Nat.mul_le_mul_left z ab,
    Nat.mul_le_mul_left y af,Nat.mul_le_mul_left x ef]

lemma separate {L N q W S U V : ℕ} (hN : N = q+1) (hn : Even N) (hq : Odd q)
    (hu : Odd U) (hw : 0 < W) (hl : L ≤ W)
    (eq : 1 + q*S = N*W)
    (a : L*(S*V) ≤ L*(U*W) + 24*(V*W))
    (b : L*(U*W) ≤ L*(S*V) + 24*(V*W)) :
    L ≤ 24*N*V := by
  have ne : N*V ≠ q*U := by
    have h := hn.mul_right V
    have o := hq.mul hu
    rw [Nat.even_iff] at h
    rw [Nat.odd_iff] at o
    omega
  apply le_of_mul_le_mul_right _ hw
  have E := congrArg (fun t : ℕ => L*V*t) eq
  rcases lt_or_gt_of_ne ne with h|h
  · linarith only [Nat.mul_le_mul_left (L*W) (show N*V+1 ≤ q*U from h),
      E,Nat.mul_le_mul_left q b,congrArg (fun t : ℕ => t*V*W) hN,
      Nat.zero_le (L*V),Nat.zero_le (V*W)]
  · linarith only [Nat.mul_le_mul_left (L*W) (show q*U+1 ≤ N*V from h),
      E,Nat.mul_le_mul_left q a,congrArg (fun t : ℕ => t*V*W) hN,
      Nat.mul_le_mul_right V hl,Nat.zero_le (V*W)]

lemma accumulate {ι : Type} [DecidableEq ι] (F : ι → ℕ) (C : ℕ) (s : Finset ι)
    (pos : ∀ i, 0 < F i)
    (h : ∀ i ∈ s, F i ≤ C * ∏ j ∈ s with F j < F i, F j) :
    C * (∏ i ∈ s, F i) ≤ C^(2^s.card) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases emp : s.Nonempty
    · obtain ⟨i,hi,top⟩ := exists_max_image s F emp
      have drop (k : ι) (hk : k ∈ s) :
          (s.filter fun j => F j < F k) ⊆ s.erase i := by
        intro j hj
        obtain ⟨hj,lt⟩ := mem_filter.mp hj
        exact mem_erase.mpr ⟨fun e => (lt.trans_le (top k hk)).ne (congrArg F e),hj⟩
      have sub : F i ≤ C * (∏ j ∈ s.erase i, F j) :=
        (h i hi).trans (Nat.mul_le_mul_left _ (prod_le_prod_of_subset_of_one_le
          (drop i hi) (fun _ _ => Nat.zero_le _) (fun j _ _ => pos j)))
      have step := ih (s.erase i) (erase_ssubset hi) (by
        intro k hk
        have hks := mem_of_mem_erase hk
        have eq : (s.erase i).filter (fun j => F j < F k) = s.filter (fun j => F j < F k) := by
          ext j
          constructor
          · intro hj
            exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
          · intro hj
            exact mem_filter.mpr ⟨drop k hks hj,(mem_filter.mp hj).2⟩
        rw [eq]
        exact h k hks)
      calc
        _ = C * (∏ j ∈ s.erase i, F j) * F i := by rw [mul_assoc,prod_erase_mul _ _ hi]
        _ ≤ C^(2^(s.erase i).card) * C^(2^(s.erase i).card) := Nat.mul_le_mul step (sub.trans step)
        _ = _ := by rw [← sq,← pow_mul,← pow_succ,card_erase_add_one hi]
    · rw [not_nonempty_iff_eq_empty.mp emp]
      simp

lemma product_cap {N q p r s e f g : ℕ} (hN : N = q+1) (hn : Even N) (hq : Odd q)
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (op : Odd p) (orr : Odd r) (os : Odd s)
    (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (eq : 1 + q * (σ 1 (p^(2*e)) * σ 1 (r^(2*f)) * σ 1 (s^(2*g))) =
      N * (p^(2*e) * r^(2*f) * s^(2*g))) :
    24*N * (p * p^(2*e) * r * r^(2*f) * s * s^(2*g)) ≤ (24*N)^64 := by
  let x := p^(2*e)
  let y := r^(2*f)
  let z := s^(2*g)
  let F : Fin 6 → ℕ := ![p,x,r,y,s,z]
  obtain ⟨px,xS,xu,xo,xe⟩ := row hp op he
  obtain ⟨ry,yS,yu,yo,ye⟩ := row hr orr hf
  obtain ⟨sz,zS,zu,zo,ze⟩ := row hs os hg
  have xp : 0 < x := hp.pos.trans_le px
  have yp : 0 < y := hr.pos.trans_le ry
  have zp : 0 < z := hs.pos.trans_le sz
  have pos (i : Fin 6) : 0 < F i := by
    fin_cases i <;> simp [F] <;> first | exact hp.pos | exact hr.pos | exact hs.pos | exact xp | exact yp | exact zp
  have hh (i : Fin 6) (_ : i ∈ univ) :
      F i ≤ 24*N * ∏ j : Fin 6 with F j < F i, F j := by
    let L := F i
    have lw : L ≤ x*y*z := by
      have u : x ≤ x*y*z := (Nat.le_mul_of_pos_right x yp).trans (Nat.le_mul_of_pos_right _ zp)
      have v : y ≤ x*y*z := (Nat.le_mul_of_pos_left y xp).trans (Nat.le_mul_of_pos_right _ zp)
      have w : z ≤ x*y*z := Nat.le_mul_of_pos_left _ (Nat.mul_pos xp yp)
      unfold L
      fin_cases i <;> simp [F] <;> first | exact u | exact v | exact w | exact px.trans u | exact ry.trans v | exact sz.trans w
    obtain ⟨a,b,oa,_,ab,bb,lx,ux⟩ := approx L p x _ hp.two_le op px xS xu xo xe
    obtain ⟨c,d,oc,_,cd,dd,ly,uy⟩ := approx L r y _ hr.two_le orr ry yS yu yo ye
    obtain ⟨h,j,oh,_,hj,jj,lz,uz⟩ := approx L s z _ hs.two_le os sz zS zu zo ze
    have mul {a b : ℕ} (k : ℕ) (e : a ≤ 2*b) : a*k ≤ 2*(k*b) := by
      linarith only [Nat.mul_le_mul_right k e]
    have mul' {a b : ℕ} (k : ℕ) (e : a ≤ 2*b) : a*k ≤ 2*(b*k) := by
      linarith only [Nat.mul_le_mul_right k e]
    have sep : L ≤ 24*N*(b*d*j) := by
      refine separate hN hn hq ((oa.mul oc).mul oh) (by positivity) lw eq ?_ ?_
      · have w := telescope (mul b xu) (mul d yu)
          (mul' y cd) (mul' z hj) lx ly lz
        simp only [x,y,z] at w ⊢
        linarith only [w]
      · have w := telescope (mul' x ab) (mul' y cd)
          (mul d yu) (mul j zu) ux uy uz
        simp only [x,y,z] at w ⊢
        linarith only [w]
    refine sep.trans (Nat.mul_le_mul_left _ ?_)
    rw [Finset.prod_filter]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul bb dd) jj
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,mul_assoc] at hmul ⊢
    exact hmul
  have cap := accumulate F (24*N) univ pos hh
  simpa [F,Fin.prod_univ_succ,mul_assoc,x,y,z] using cap

/-- Shnoudi's component identity, with the exact remainder in the Euclidean division. -/
lemma component {A B s z T : ℕ} (ha : Even A) (ho : Odd s) (hs : 2 ≤ s)
    (hz : s ≤ z) (ht : z ≤ T) (geom : (s-1)*T+1 = s*z)
    (eq : 1+B*T = A*z) :
    0 < A-B ∧ A / (A-B) = s ∧
      0 < A-s*(A-B) ∧ (A-s*(A-B))*T+s = A := by
  have d : B < A := by
    by_contra! h
    exact (Nat.lt_irrefl _ ((Nat.mul_le_mul h ht).trans_lt (show B*T < A*z by omega)))
  let Δ := A-B
  have hΔ : Δ+B = A := Nat.sub_add_cancel d.le
  have base : s*Δ*T + A = A*T + s := by
    linarith only [congrArg (fun k : ℕ => k*T) (Nat.sub_add_cancel (by omega : 1 ≤ s)),
      congrArg (fun k : ℕ => k*A) geom, congrArg (fun k : ℕ => k*s) eq,
      congrArg (fun k : ℕ => k*s*T) hΔ,
      congrArg (fun k : ℕ => k*T*A) (Nat.sub_add_cancel (by omega : 1 ≤ s))]
  have st : s < T := by
    by_contra! h
    have ez : T = z := by omega
    rw [← ez] at geom
    nlinarith [congrArg (fun k : ℕ => k*T) (Nat.sub_add_cancel (by omega : 1 ≤ s))]
  have low : s*Δ ≤ A := by
    by_contra! lt
    nlinarith [Nat.mul_le_mul_right T (show A+1 ≤ s*Δ from lt)]
  have rem : (A-s*Δ)*T+s = A := by
    linarith only [base,congrArg (fun k : ℕ => k*T) (Nat.sub_add_cancel low)]
  have nz : 0 < A-s*Δ := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul,zero_add] at rem
    rw [rem,Nat.odd_iff] at ho
    rw [Nat.even_iff] at ha
    omega
  have hi : A < (s+1)*Δ := by
    have t := Nat.mul_le_mul_left (A-s*Δ) (show s+1 ≤ T from st)
    have h : A-s*Δ < Δ := by
      by_contra! bad
      nlinarith [Nat.sub_add_cancel low,Nat.mul_le_mul_left s bad]
    nlinarith [Nat.sub_add_cancel low]
  exact ⟨by omega,Nat.div_eq_of_lt_le low hi,nz,rem⟩

/-- The two smaller prime bases are in a short hyperbolic window. -/
lemma window {N q p r s x y z X Y Z : ℕ} (hN : N = q+1) (hq : 1 ≤ q)
    (hp : 2 ≤ p) (pr : p < r) (rs : r < s)
    (hy : r ≤ y) (hz : s ≤ z) (hY : y ≤ Y) (hZ : z ≤ Z)
    (xe : (p-1)*X+1 = p*x) (ye : (r-1)*Y+1 = r*y) (ze : (s-1)*Z+1 = s*z)
    (eq : 1+q*(X*Y*Z) = N*(x*y*z)) :
    p < 3*N ∧ p*r + 2*N < N*r + 2*N*p := by
  have xx : 0 < x := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at xe
    omega
  have dp := Nat.sub_add_cancel (show 1 ≤ p by omega)
  have dr := Nat.sub_add_cancel (show 1 ≤ r by omega)
  have ds := Nat.sub_add_cancel (show 1 ≤ s by omega)
  have ybig : p-1 < q*(Y*Z) := by
    have l := Nat.le_mul_of_pos_left (Y*Z) hq
    have m := Nat.le_mul_of_pos_right Y (by omega : 0 < Z)
    omega
  have h1 : (p-1)*N*(x*y*z) < q*(p*x)*Y*Z := by
    linarith only [ybig,congrArg (fun t : ℕ => (p-1)*t) eq,
      congrArg (fun t : ℕ => q*t*Y*Z) xe]
  have h2 : (r-1)*((p-1)*N*(x*y*z)) < q*(p*x)*(r*y)*Z := by
    linarith only [Nat.mul_lt_mul_of_pos_left h1 (show 0 < r-1 by omega),
      Nat.mul_le_mul_left (q*(p*x)*Z) (show (r-1)*Y ≤ r*y by omega)]
  have h3 : N*(p-1)*(r-1)*(s-1) < q*p*r*s := by
    apply Nat.lt_of_mul_lt_mul_right (a := x*y*z)
    linarith only [Nat.mul_lt_mul_of_pos_left h2 (show 0 < s-1 by omega),
      Nat.mul_le_mul_left (q*(p*x)*(r*y)) (show (s-1)*Z ≤ s*z by omega)]
  have u : N*(p-1)*(r-1)*s < q*p*r*s + N*(p-1)*s := by
    linarith only [h3,congrArg (fun t : ℕ => N*(p-1)*(r-1)*t) ds,
      Nat.mul_le_mul_left (N*(p-1)) (show r-1 ≤ s by omega)]
  have v : N*(p-1)*(r-1) < q*p*r + N*(p-1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := s)
    linarith only [u]
  have w : p*r + 2*N < N*r + 2*N*p := by
    linarith only [v,congrArg (fun t : ℕ => N*(p-1)*t) dr,
      congrArg (fun t : ℕ => N*t*r) dp,congrArg (fun t : ℕ => N*t) dp,
      congrArg (fun t : ℕ => t*p*r) hN]
  refine ⟨?_,w⟩
  apply Nat.lt_of_mul_lt_mul_right (a := r)
  linarith only [w,Nat.mul_le_mul_left N pr.le,Nat.zero_le N]

lemma exponent_cap {N p r s e f g : ℕ} (hn : 4 ≤ N) (hp : N < p)
    (pr : p < r) (rs : r < s)
    (cap : 24*N * (p * p^(2*e) * r * r^(2*f) * s * s^(2*g)) ≤ (24*N)^64) :
    e + f + g ≤ 93 := by
  have small : 24*N ≤ p^3 := by
    have u : 25 ≤ p^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left p u]
  have h : p^(2*e+2*f+2*g+3) ≤ p^(3*63) := by
    calc
      _ = p * p^(2*e) * p * p^(2*f) * p * p^(2*g) := by ring
      _ ≤ p * p^(2*e) * r * r^(2*f) * s * s^(2*g) := by gcongr <;> omega
      _ ≤ (24*N)^63 := by
        apply le_of_mul_le_mul_left _ (show 0 < 24*N by omega)
        rwa [← pow_succ' (24*N) 63]
      _ ≤ _ := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left small _
  have := (Nat.pow_le_pow_iff_right (by omega : 1 < p)).mp h
  omega

/-- Only the largest base can have a repeated factor in the square root.
The quotient s and remainder D are computed from those two bases. -/
def H1 : Prop :=
  ∀ a p r : ℕ, 1 ≤ a → a ≤ 10 → p.Prime → r.Prime → p < r →
    let N := 2^(a+1)
    let A := N * (p^2 * r^2)
    let B := (N-1) * ((p^2+p+1) * (r^2+r+1))
    let Δ := A-B
    let s := A / Δ
    let D := A-s*Δ
    N < p → p < 3*N → p*r + 2*N < N*r + 2*N*p →
    0 < Δ → r < s → 0 < D → D*s < Δ → ¬ D ∣ A-s

/-- At least one of the two smaller primes is repeated. All exponent loops
and both prime loops are bounded before the final divisibility test. -/
def H2 : Prop :=
  ∀ a p r e f : ℕ, 1 ≤ a → a ≤ 10 → p.Prime → r.Prime → p < r →
    1 ≤ e → 1 ≤ f → 2 < e+f → e+f ≤ 92 →
    let N := 2^(a+1)
    let A := N * (p^(2*e) * r^(2*f))
    let B := (N-1) * (σ 1 (p^(2*e)) * σ 1 (r^(2*f)))
    let Δ := A-B
    let s := A / Δ
    let D := A-s*Δ
    N < p → p < 3*N → p*r + 2*N < N*r + 2*N*p →
    0 < Δ → r < s → 0 < D → D*s < Δ → ¬ D ∣ A-s

lemma sorted_case (h1 : H1) (h2 : H2) {a p r s e f g : ℕ}
    (ha : 1 ≤ a) (ha' : a ≤ 10) (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (pr : p < r) (rs : r < s) (big : 2^(a+1) < p)
    (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (eq : 1 + (2^(a+1)-1) * (σ 1 (p^(2*e)) * σ 1 (r^(2*f)) * σ 1 (s^(2*g))) =
      2^(a+1) * (p^(2*e) * r^(2*f) * s^(2*g))) : False := by
  let N := 2^(a+1)
  let q := N-1
  have hn : 4 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ a+1 by omega)
  have hN : N = q+1 := by unfold q; omega
  have even : Even N := by unfold N; rw [pow_succ']; exact even_two_mul _
  have odd : Odd q := by
    rw [Nat.even_iff] at even
    rw [Nat.odd_iff]
    omega
  change N < p at big
  have op := hp.odd_of_ne_two (by omega)
  have orr := hr.odd_of_ne_two (by omega)
  have os := hs.odd_of_ne_two (by omega)
  obtain ⟨_,_,_,_,xe⟩ := row hp op he
  obtain ⟨ry,yS,_,_,ye⟩ := row hr orr hf
  obtain ⟨sz,zS,_,_,ze⟩ := row hs os hg
  have cap := product_cap hN even odd hp hr hs op orr os he hf hg eq
  have total := exponent_cap hn big pr rs cap
  obtain ⟨pw,rw'⟩ := window hN (by omega) hp.two_le pr rs ry sz yS zS xe ye ze eq
  let A := N * (p^(2*e) * r^(2*f))
  let B := q * (σ 1 (p^(2*e)) * σ 1 (r^(2*f)))
  let D := A-s*(A-B)
  have fac : 1+B*σ 1 (s^(2*g)) = A*s^(2*g) := by
    unfold A B
    simpa only [mul_assoc] using eq
  obtain ⟨delta,quot,pos,rem⟩ := component (even.mul_right _) os hs.two_le sz zS ze fac
  change 0 < A-B at delta
  change A / (A-B) = s at quot
  change 0 < D at pos
  change D*σ 1 (s^(2*g))+s = A at rem
  have narrow : D*s < A-B := by
    have u : s^2 ≤ s^(2*g) := Nat.pow_le_pow_right hs.pos (by omega)
    have st : s^(2*g) < σ 1 (s^(2*g)) := by
      by_contra! le
      have k := Nat.mul_le_mul_left (s-1) le
      have t := congrArg (fun i : ℕ => i*s^(2*g)) (Nat.sub_add_cancel hs.pos)
      have v := hs.two_le
      linarith
    have w : D+s*(A-B) = A := Nat.sub_add_cancel (by unfold D at pos; omega)
    apply Nat.lt_of_mul_lt_mul_left (a := s)
    linarith only [w,rem,Nat.mul_le_mul_left D (show s^2+1 ≤ σ 1 (s^(2*g)) from u.trans_lt st), hs.pos]
  have ident : A-s = D*σ 1 (s^(2*g)) := by omega
  have div : D ∣ A-s := ⟨_,ident⟩
  have reject : let Δ := A-B
      let s := A / Δ
      let D := A-s*Δ
      N < p → p < 3*N → p*r + 2*N < N*r + 2*N*p →
      0 < Δ → r < s → 0 < D → D*s < Δ → ¬ D ∣ A-s := by
    by_cases h : 2 < e+f
    · exact h2 a p r e f ha ha' hp hr pr he hf h (by omega)
    · obtain rfl : e = 1 := by omega
      obtain rfl : f = 1 := by omega
      unfold A B
      rw [show 2*1 = 2 by rfl, sigma_sq hp, sigma_sq hr]
      exact h1 a p r ha ha' hp hr pr
  dsimp only at reject
  rw [quot] at reject
  exact reject big pw rw' delta rs pos narrow div

lemma three_sorted {t : Finset ℕ} (h : t.card = 3) :
    ∃ p r s : ℕ, p < r ∧ r < s ∧ t = {p,r,s} := by
  have ne : t.Nonempty := card_pos.mp (by omega)
  let p := t.min' ne
  have hp : p ∈ t := min'_mem t ne
  have two : (t.erase p).card = 2 := by rw [card_erase_of_mem hp,h]
  obtain ⟨u,v,diff,pair⟩ := Finset.card_eq_two.mp two
  have gt (x : ℕ) (hx : x ∈ t.erase p) : p < x :=
    lt_of_le_of_ne (min'_le t x (mem_of_mem_erase hx)) (mem_erase.mp hx).1.symm
  have eq : t = {p,u,v} := by rw [← pair,insert_erase hp]
  rcases lt_or_gt_of_ne diff with lt|lt
  · exact ⟨p,u,v,gt u (by rw [pair]; simp),lt,eq⟩
  · exact ⟨p,v,u,gt v (by rw [pair]; simp),lt,by rw [eq,Finset.pair_comm u v]⟩

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 a b ha ha' odd card large eq
  have hb : b ≠ 0 := by rintro rfl; simp at odd
  have b2 : b^2 ≠ 0 := pow_ne_zero _ hb
  obtain ⟨p,r,s,pr,rs,supp⟩ := three_sorted card
  have data (t : ℕ) (h : t ∈ ({p,r,s} : Finset ℕ)) :
      t.Prime ∧ 1 ≤ b.factorization t := by
    rw [← supp] at h
    have ht := Nat.prime_of_mem_primeFactors h
    exact ⟨ht,ht.factorization_pos_of_dvd hb (Nat.dvd_of_mem_primeFactors h)⟩
  obtain ⟨hp,he⟩ := data p (by simp)
  obtain ⟨hr,hf⟩ := data r (by simp)
  obtain ⟨hs,hg⟩ := data s (by simp)
  have big := large p (by rw [supp]; simp)
  have supp2 : (b^2).primeFactors = {p,r,s} := by
    rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0),supp]
  have val (t : ℕ) : (b^2).factorization t = 2*b.factorization t := by
    rw [Nat.factorization_pow]
    simp
  have decomp : b^2 =
      p^(2*b.factorization p) * r^(2*b.factorization r) * s^(2*b.factorization s) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self b2]
    rw [Finsupp.prod,Nat.support_factorization,supp2,
      prod_insert (by simp [pr.ne,(pr.trans rs).ne]),prod_pair rs.ne,val,val,val,mul_assoc]
  have sig : σ 1 (b^2) = σ 1 (p^(2*b.factorization p)) *
      σ 1 (r^(2*b.factorization r)) * σ 1 (s^(2*b.factorization s)) := by
    rw [IsMultiplicative.multiplicative_factorization (σ 1) isMultiplicative_sigma b2,
      Finsupp.prod,Nat.support_factorization,supp2,
      prod_insert (by simp [pr.ne,(pr.trans rs).ne]),prod_pair rs.ne,val,val,val,mul_assoc]
  rw [sig] at eq
  conv_rhs at eq => rw [decomp]
  exact sorted_case h1 h2 ha ha' hp hr hs pr rs big he hf hg eq

end OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H1_R2

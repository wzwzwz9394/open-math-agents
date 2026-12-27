import OMAReductions.R_oeis_a338272_R1
import Mathlib

-- Credit: @para1lel
/-! A positive coefficient of the form k*t² yields a solution whenever the input
is represented by u²+(1+k²)v². The sixteen pairs always permit k=1 or k=2.
Integral binary form reduction and the Chinese remainder theorem settle every
squarefree input for which the corresponding local roots exist. -/
namespace SunBinaryMinimum

private theorem reduce (d p : ℤ) (hd : 0 < d) (n : ℕ) :
    ∀ b c x y : ℤ, 0 < (n : ℤ) → (n : ℤ) * c - b ^ 2 = d →
      (n : ℤ) * x ^ 2 + 2 * b * x * y + c * y ^ 2 = p →
      ∃ a b c u v : ℤ, 0 < a ∧ -a ≤ 2 * b ∧ 2 * b ≤ a ∧ a ≤ c ∧
        a * c - b ^ 2 = d ∧ a * u ^ 2 + 2 * b * u * v + c * v ^ 2 = p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b c x y ha hdisc hvalue
    let a : ℤ := n
    change 0 < a at ha
    change a * c - b ^ 2 = d at hdisc
    change a * x ^ 2 + 2 * b * x * y + c * y ^ 2 = p at hvalue
    -- Substitute x = u - k*y to center the middle coefficient.
    let k := (2 * b + a) / (2 * a)
    let b' := b - a * k
    let c' := c - 2 * b * k + a * k ^ 2
    let u := x + k * y
    have hdiv : 0 < 2 * a := by omega
    have hrem : (2 * b + a) % (2 * a) + 2 * a * k = 2 * b + a :=
      Int.emod_add_mul_ediv _ _
    have hlow : -a ≤ 2 * b' := by
      have h := Int.emod_nonneg (2 * b + a) hdiv.ne'
      dsimp only [b']
      linarith only [hrem, h]
    have hupp : 2 * b' ≤ a := by
      have h := Int.emod_lt_of_pos (2 * b + a) hdiv
      dsimp only [b']
      linarith only [hrem, h]
    have hdisc' : a * c' - b' ^ 2 = d := by
      dsimp only [b', c']
      linear_combination hdisc
    have hvalue' : a * u ^ 2 + 2 * b' * u * y + c' * y ^ 2 = p := by
      dsimp only [u, b', c']
      linear_combination hvalue
    by_cases hac : a ≤ c'
    · exact ⟨a, b', c', u, y, ha, hlow, hupp, hac, hdisc', hvalue'⟩
    · -- Swap the two variables to obtain a smaller leading coefficient.
      have hprod : 0 < a * c' := by nlinarith only [hdisc', sq_nonneg b', hd]
      have hc' : 0 < c' := by
        by_contra! hc'
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le hc')) hprod
      have hcast : (c'.toNat : ℤ) = c' := Int.toNat_of_nonneg hc'.le
      have hlt : c'.toNat < n := by omega
      apply ih c'.toNat hlt b' a y u
      · rwa [hcast]
      · rwa [hcast, mul_comm c' a]
      · rw [hcast]
        linear_combination hvalue'

private theorem small_multiple_of_dvd {d p r : ℤ} (hd : 0 < d) (hp : 0 < p)
    (hr : p ∣ r ^ 2 + d) :
    ∃ a x y : ℤ, 0 < a ∧ 3 * a ^ 2 ≤ 4 * d ∧ x ^ 2 + d * y ^ 2 = a * p := by
  obtain ⟨c, hc⟩ := hr
  have hcast : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp.le
  have hinit : (p.toNat : ℤ) * c - r ^ 2 = d := by rw [hcast]; linarith only [hc]
  have hvalue : (p.toNat : ℤ) * (1 : ℤ) ^ 2 + 2 * r * 1 * 0 + c * 0 ^ 2 = p := by
    simp [hcast]
  obtain ⟨a, b, c, u, v, ha, hlow, hupp, hac, hdisc, hrepr⟩ :=
    reduce d p hd p.toNat r c 1 0 (hcast ▸ hp) hinit hvalue
  refine ⟨a, a * u + b * v, v, ha, ?_, ?_⟩
  · have hsq : 0 ≤ (a - 2 * b) * (a + 2 * b) :=
      mul_nonneg (sub_nonneg.mpr hupp) (by linarith only [hlow])
    have hprod : 0 ≤ a * (c - a) := mul_nonneg ha.le (sub_nonneg.mpr hac)
    nlinarith only [hsq, hprod, hdisc]
  · linear_combination a * hrepr - v ^ 2 * hdisc

theorem norm_two_of_dvd {p r : ℤ} (hp : 0 < p) (hr : p ∣ r ^ 2 + 2) :
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = p := by
  obtain ⟨a, x, y, ha, hbound, hrepr⟩ := small_multiple_of_dvd (by norm_num) hp hr
  have hle : a ≤ 1 := by
    by_contra! h
    have hprod : 0 ≤ (a - 2) * (a + 2) := mul_nonneg (by omega) (by omega)
    nlinarith only [hbound, hprod]
  have heq : a = 1 := by omega
  exact ⟨x, y, by simpa [heq] using hrepr⟩

theorem norm_five_of_dvd {p r : ℤ} (hp : 0 < p) (hr : p ∣ r ^ 2 + 5) :
    ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = p ∨ x ^ 2 + 5 * y ^ 2 = 2 * p := by
  obtain ⟨a, x, y, ha, hbound, hrepr⟩ := small_multiple_of_dvd (by norm_num) hp hr
  have hle : a ≤ 2 := by
    by_contra! h
    have hprod : 0 ≤ (a - 3) * (a + 3) := mul_nonneg (by omega) (by omega)
    nlinarith only [hbound, hprod]
  have heq : a = 1 ∨ a = 2 := by omega
  rcases heq with heq | heq
  · exact ⟨x, y, Or.inl (by simpa [heq] using hrepr)⟩
  · exact ⟨x, y, Or.inr (heq ▸ hrepr)⟩

end SunBinaryMinimum
namespace SunRootCRT

theorem combine {n : ℕ} {d : ℤ} (hn : Squarefree n)
    (localRoot : ∀ p ∈ n.primeFactors, ∃ r : ℤ, (p:ℤ) ∣ r^2+d) :
    ∃ r : ℤ, (n:ℤ) ∣ r^2+d := by
  classical
  let e := ZMod.equivPi n hn.ne_zero
  have component (p : n.primeFactors) : ∃ x : ZMod ((p:ℕ)^n.factorization p), x^2+d=0 := by
    have hp := Nat.mem_primeFactors.mp p.property
    rw [Nat.factorization_eq_one_of_squarefree hn hp.1 hp.2.1,pow_one]
    obtain ⟨r,hr⟩ := localRoot p p.property
    exact ⟨r,by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (r^2+d) p).mpr hr⟩
  choose v hv using component
  obtain ⟨r,hr⟩ := ZMod.intCast_surjective (e.symm v)
  refine ⟨r,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  rw [hr]
  apply e.injective
  rw [map_add,map_pow,map_intCast,e.apply_symm_apply,map_zero]
  exact funext hv

end SunRootCRT
namespace SunSimultaneousNorm
open OMA.S_oeis_a338272

theorem left_norm {n k : ℕ} {a b t : ℤ} (ha : a = k*t^2)
    {u v : ℤ} (h : u^2+(1+(k:ℤ)^2)*v^2 = n) : (∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w)) := by
  refine ⟨k*v.natAbs,v.natAbs,u.natAbs,0,?_,(k:ℤ)*t*v.natAbs,?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    simp only [mul_pow,sq_abs]
    nlinarith only [h]
  · push_cast; rw [ha]; ring

theorem swap {n : ℕ} {a b : ℤ} (h : (∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w))) : (∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (b*x*y+a*z*w)) := by
  rcases h with ⟨x,y,z,w,hn,q,hq⟩
  exact ⟨z,w,x,y,by omega, q, by rw [add_comm]; exact hq⟩

theorem not_twice {n : ℕ} (hm : n % 4 = 1) (u v : ℤ) : u^2+5*v^2 ≠ 2*n := by
  intro h
  have hs (x : ℤ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
    rw [sq,Int.mul_emod]
    have hx := Int.emod_nonneg x (by decide : (8:ℤ)≠0)
    have hy := Int.emod_lt_of_pos x (by decide : (0:ℤ)<8)
    interval_cases x%8 <;> decide
  have hmod : (n:ℤ)%4=1 := by exact_mod_cast hm
  have := hs u; have := hs v
  omega

end SunSimultaneousNorm

namespace OMA.R_oeis_a338272_R1_H2_R1
open OMA.S_oeis_a338272 SunSimultaneousNorm

/-- A square coefficient is available, but some prime obstructs the norm of discriminant −8. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n%4=1 → Squarefree n →
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%4=3 ∧ q%4=3 ∧ p*q∣n) →
  ∀ a b : ℤ, (a,b)∈coefficientPairs →
  (∃ t : ℤ, a=t^2 ∨ b=t^2) →
  (∃ p ∈ n.primeFactors, ¬ ∃ r : ℤ, (p:ℤ)∣r^2+2) → (∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w))

/-- Only twice-square coefficients are available, and some prime obstructs the norm of discriminant −20. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n%4=1 → Squarefree n →
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%4=3 ∧ q%4=3 ∧ p*q∣n) →
  ∀ a b : ℤ, (a,b)∈coefficientPairs →
  (¬ ∃ t : ℤ, a=t^2 ∨ b=t^2) →
  (∃ p ∈ n.primeFactors, ¬ ∃ r : ℤ, (p:ℤ)∣r^2+5) → (∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w))

theorem main : H1 → H2 → OMA.R_oeis_a338272_R1.H2 := by
  classical
  intro h₁ h₂ n hn hm hs hpq a b hab
  have hpos : 0<(n:ℤ) := by exact_mod_cast hn
  by_cases hsq : ∃ t : ℤ, a=t^2 ∨ b=t^2
  · by_cases obs : ∃ p ∈ n.primeFactors, ¬ ∃ r : ℤ, (p:ℤ)∣r^2+2
    · exact h₁ n hn hm hs hpq a b hab hsq obs
    push_neg at obs
    obtain ⟨r,hr⟩ := SunRootCRT.combine hs obs
    obtain ⟨u,v,hv⟩ := SunBinaryMinimum.norm_two_of_dvd hpos hr
    obtain ⟨t,ht|ht⟩ := hsq
    · exact left_norm (k:=1) (t:=t) (by simpa using ht) (by simpa using hv)
    · exact swap (left_norm (k:=1) (t:=t) (by simpa using ht) (by simpa using hv))
  · by_cases obs : ∃ p ∈ n.primeFactors, ¬ ∃ r : ℤ, (p:ℤ)∣r^2+5
    · exact h₂ n hn hm hs hpq a b hab hsq obs
    push_neg at obs
    obtain ⟨r,hr⟩ := SunRootCRT.combine hs obs
    obtain ⟨u,v,hv⟩ := SunBinaryMinimum.norm_five_of_dvd hpos hr
    have h := hv.resolve_right (not_twice hm u v)
    have classify : ∀ z : ↥coefficientPairs, ∃ j : Fin 7,
        z.val.1=(j:ℤ)^2 ∨ z.val.2=(j:ℤ)^2 ∨ z.val.1=2*(j:ℤ)^2 ∨ z.val.2=2*(j:ℤ)^2 := by
      decide +kernel
    obtain ⟨j,hj⟩ := classify ⟨(a,b),hab⟩
    change a=_ ∨ b=_ ∨ a=_ ∨ b=_ at hj
    rcases hj with hh|hh|hh|hh
    · exact (hsq ⟨j,Or.inl hh⟩).elim
    · exact (hsq ⟨j,Or.inr hh⟩).elim
    · exact left_norm (k:=2) (t:=(j:ℤ)) (by simpa using hh) (by norm_num; exact h)
    · exact swap (left_norm (k:=2) (t:=(j:ℤ)) (by simpa using hh) (by norm_num; exact h))
end OMA.R_oeis_a338272_R1_H2_R1

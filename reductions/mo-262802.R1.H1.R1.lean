import OMAReductions.R_mo_262802_R1
import Mathlib

/-!
# The consecutive exponent case of the MO 262802 primitive equation

Write z=1+kx and b=k+nx. The normalized equation
z=x(x²/z)^b+(1+x/z)^b first forces k<b. For d=x−k≥2,
Bernoulli gives d^(n+1)≤k. The second and third binomial coefficients
then force 2n=d(d−1) and x dividing (2d−1)(d²−d−6). This excludes
d≥4, while d=2,3 and d=0,1 are treated separately. The surviving
k>x case has (z−1)z^b<(x+z)^b<z^(b+1).

The two modular conditions exclude x congruent to 2 modulo 4. A fourth
lift gives a multiple of x³ that is positive and at most 4n(2n+1)x²
whenever x≥47. Combining x≤4n(2n+1) with nx≤(k+1)⌊log₂ z⌋ rules out
any unbounded family in which k grows at most linearly in x.

Parent https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-262802.R1.lean
Nonconsecutive statement https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-262802.R2.lean
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_mo_262802_R1_H1_R1

namespace Consecutive

theorem exp_cap {t : ℝ} {b : ℕ} (ht : 0 ≤ t)
    (h : (b : ℝ)*t ≤ 1) : (1+t)^b < 3 := by
  calc
    (1+t)^b ≤ (Real.exp t)^b :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp t]) _
    _ = Real.exp ((b : ℝ)*t) := (Real.exp_nat_mul t b).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr h
    _ < 3 := Real.exp_one_lt_three

theorem lower {t : ℝ} {b : ℕ} (ht : 0 ≤ t) (hb : 4 ≤ b) :
    t^2 ≤ (1+t/b)^b := by
  have b4 : 4 ≤ (b : ℝ) := by exact_mod_cast hb
  have bp : 0 < (b : ℝ) := by linarith
  have h := one_add_mul_self_le_rpow_one_add
    (s := t/b) (by have := div_nonneg ht bp.le; linarith)
    (p := (b:ℝ)/4) (by linarith)
  calc
    t^2 ≤ ((1+t/4)^2)^2 := by
      apply pow_le_pow_left₀ ht
      nlinarith [sq_nonneg (t-4)]
    _ = (1+t/4)^4 := by ring
    _ ≤ ((1+t/b)^((b:ℝ)/4))^4 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [show (b:ℝ)/4*(t/b) = t/4 by field_simp] at h
      exact h

    _ = (1+t/b)^b := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num

theorem ratio {x z b : ℕ} (hz : 0<z)
    (he : x^(b+(b+1))+(x+z)^b=z^(b+1)) :
    (z:ℝ) = x*((x:ℝ)^2/z)^b + (1+(x:ℝ)/z)^b := by
  have hr : (x:ℝ)^(b+(b+1))+((x:ℝ)+z)^b=(z:ℝ)^(b+1) := by exact_mod_cast he
  have zp : 0 < (z:ℝ) := by exact_mod_cast hz
  rw [show 1+(x:ℝ)/z = ((x:ℝ)+z)/z by field_simp; ring, div_pow, div_pow]
  field_simp
  rw [show b+(b+1)=2*b+1 by omega,pow_succ,pow_mul,pow_succ (z:ℝ)] at hr
  nlinarith only [hr]

theorem second (k x b : ℕ) :
    ∃ s : ℕ, 2*(1+k*x)^b = 2 + 2*b*k*x + b*(b-1)*k^2*x^2 + s*x^3 := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨b*(b-1)*k^3+s*(1+k*x),?_⟩
    rw [pow_succ, ← mul_assoc, hs]
    cases b with
    | zero => simp; ring
    | succ b => simp only [Nat.add_sub_cancel]; ring

theorem lift2 {x b z n k : ℕ} (hx : 0<x) (hb : 2≤b)
    (hz : z=1+k*x) (hbn : b=k+n*x)
    (he : x^(b+(b+1))+(x+z)^b=z^(b+1)) :
    k^2+k ≡ 2*n [MOD x] := by
  have h3 : x^(b+(b+1)) = x^3 * x^(b+(b+1)-3) := by
    rw [← pow_add,show 3+(b+(b+1)-3)=b+(b+1) by omega]
  rw [hz,show x+(1+k*x)=1+(k+1)*x by ring,h3] at he
  obtain ⟨s,hs⟩ := second k x (b+1)
  obtain ⟨r,hr⟩ := second (k+1) x b

  have eq : k^2+k+x*(n+s) =
      2*n+x*(n^2*x+2*b*k*n+r+2*x^(b+(b+1)-3)) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < x^2 by positivity)
    rw [Nat.add_sub_cancel] at hs
    apply Int.ofNat_inj.mp
    have H := congrArg (fun z : ℕ => (z:ℤ)) he
    have L := congrArg (fun z : ℕ => (z:ℤ)) hr
    have R := congrArg (fun z : ℕ => (z:ℤ)) hs

    push_cast [Nat.cast_sub (by omega : 1 ≤ b)] at L
    push_cast at R H ⊢
    have B : (b:ℤ) = k+(n:ℤ)*x := by exact_mod_cast hbn
    linear_combination -2*H + L - R +
      ((x:ℤ)^2*(2*(b:ℤ)*(k:ℤ)+(b:ℤ)-(k:ℤ)+(n:ℤ)*(x:ℤ)-1)+2*(x:ℤ))*B
  change (k^2+k)%x = (2*n)%x
  simpa [Nat.add_mod] using congrArg (fun v : ℕ => v%x) eq

theorem adjacent_gap {x z b : ℕ} (hx : 2 ≤ x) (hb : 3 ≤ b)
    (hbx : b < x) (hz : z = 1+b*x)
    (he : x^(b+(b+1))+(x+z)^b=z^(b+1)) : False := by
  have hx' : 2 ≤ (x:ℝ) := by exact_mod_cast hx
  have hb' : 3 ≤ (b:ℝ) := by exact_mod_cast hb
  have hz' : (z:ℝ) = 1+(b:ℝ)*x := by exact_mod_cast hz
  have xp : 0 < (x:ℝ) := by linarith
  have bp : 0 < (b:ℝ) := by linarith
  have zp : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have eq := ratio (show 0<z by omega) he
  by_cases h1 : x=b+1
  · have h1' : (x:ℝ)=b+1 := by exact_mod_cast h1
    have cap : (1+(x:ℝ)/z)^b < 3 := by
      apply exp_cap (by positivity)
      rw [← mul_div_assoc, div_le_iff₀ zp]
      linarith
    have le : (x:ℝ)^2/z ≤ 1+x/z := by
      rw [div_le_iff₀ zp,add_mul,div_mul_cancel₀ _ zp.ne']
      nlinarith
    have cap' := (pow_le_pow_left₀ (by positivity) le b).trans_lt cap
    have small : (b:ℝ)<4 := by
      by_contra! h
      nlinarith [mul_lt_mul_of_pos_left cap' xp]
    have b4 : b<4 := by exact_mod_cast small
    obtain rfl : b=3 := by omega
    subst x z
    norm_num at he
  let t := x-b-1
  have xt : x = b+t+1 := by unfold t; omega
  have tp : 0 < t := by omega
  have congr := lift2 (n:=0) (by omega : 0<x) (by omega : 2 ≤ b) hz (by simp) he
  have hd : x ∣ t*(t+1) := by
    have h : t*(t+1)+x*b=b^2+b+x*t := by rw [xt]; ring
    change (b^2+b)%x=(2*0)%x at congr
    rw [Nat.dvd_iff_mod_eq_zero]
    simpa [Nat.add_mod,congr] using congrArg (fun v : ℕ => v%x) h
  have ub := Nat.le_of_dvd (by positivity : 0<t*(t+1)) hd
  have hsmall : b+1 ≤ t^2 := by nlinarith
  have ht : 2 ≤ t := by
    by_contra! ht
    interval_cases t; omega
  have xt' : (x:ℝ)=b+t+1 := by exact_mod_cast xt
  have tp' : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have hsmall' : (b:ℝ)+1 ≤ (t:ℝ)^2 := by exact_mod_cast hsmall
  have le : 1+(t:ℝ)/b ≤ (x:ℝ)^2/z := by
    rw [le_div_iff₀ zp]
    field_simp
    rw [hz',xt']
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') (le_trans (by norm_num : (0:ℝ) ≤ 2) tp')]
  have low : (b:ℝ)+1 ≤ (1+(t:ℝ)/b)^b := by
    rcases Nat.eq_or_lt_of_le hb with h|h
    · subst b
      have low : (1+(2:ℝ)/3)^3 ≤ (1+(t:ℝ)/3)^3 := by gcongr
      norm_num
      exact le_trans (by norm_num) low
    exact hsmall'.trans (lower (by positivity) h)
  have hh := low.trans (pow_le_pow_left₀ (by positivity) le b)
  have hp : 0 < (1+(x:ℝ)/z)^b := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hh xp.le]

theorem below_k {x z b k : ℕ} (hx : 2 ≤ x) (hb : 3 ≤ b)
    (hbk : b ≤ k) (hz : z = 1+k*x) (hk : k ≡ b [MOD x])
    (he : x^(b+(b+1))+(x+z)^b=z^(b+1)) : False := by
  have hx' : 2 ≤ (x:ℝ) := by exact_mod_cast hx
  have hz' : (z:ℝ) = 1+(k:ℝ)*x := by exact_mod_cast hz
  have xp : 0 < (x:ℝ) := by linarith
  have zp : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have kx : k<x := by
    by_contra! h
    have h₁ : (x:ℝ)^2 + 1 ≤ z := by
      have h' : (x:ℝ) ≤ k := by exact_mod_cast h
      nlinarith
    have h₂ : (b:ℝ) ≤ k := by exact_mod_cast hbk
    have cap : (1+(x:ℝ)/z)^b < 3 := by
      apply exp_cap (by positivity)
      rw [← mul_div_assoc, div_le_iff₀ zp]
      nlinarith
    have cap' : ((x:ℝ)^2/z)^b ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_iff₀ zp).mpr (by linarith))
    have eq := ratio (show 0<z by omega) he
    nlinarith [mul_le_mul_of_nonneg_left cap' xp.le]

  have bx := hbk.trans_lt kx
  have eq := hk.eq_of_lt_of_lt kx bx
  exact adjacent_gap hx hb bx (by rwa [eq] at hz) he

theorem third (a x : ℤ) (b : ℕ) :
    ∃ s : ℤ, 6*(1+a*x)^b =
      6+6*(b:ℤ)*a*x+3*b*((b:ℤ)-1)*a^2*x^2+b*((b:ℤ)-1)*(b-2)*a^3*x^3+s*x^4 := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨s,h⟩ := ih
    refine ⟨b*((b:ℤ)-1)*(b-2)*a^4+s*(1+a*x),?_⟩
    rw [pow_succ, ← mul_assoc, h]
    push_cast
    ring

set_option maxHeartbeats 900000 in
theorem lift3 {x b z k n d : ℕ} (hx : 0 < x) (hb : 2 ≤ b)
    (hz : z=1+k*x) (hbn : b=k+n*x) (hd : x=k+d) (hn : 2*n+d=d^2)
    (he : x^(b+(b+1))+(x+z)^b=z^(b+1)) :
    (x:ℤ) ∣ (2*(d:ℤ)-1)*(d^2-d-6) := by
  have h4 : x^(b+(b+1)) = x^4*x^(b+(b+1)-4) := by
    rw [← pow_add,show 4+(b+(b+1)-4)=b+(b+1) by omega]
  rw [hz,show x+(1+k*x)=1+(k+1)*x by ring,h4] at he
  obtain ⟨s,R⟩ := third k x (b+1)
  obtain ⟨r,L⟩ := third ((k:ℤ)+1) x b
  have H := congrArg (fun z : ℕ => (z:ℤ)) he
  push_cast at H R
  have B : (b:ℤ)=k+(n:ℤ)*x := by exact_mod_cast hbn
  have D : (k:ℤ)=(x:ℤ)-d := by omega
  have N : 2*(n:ℤ)+d=(d:ℤ)^2 := by exact_mod_cast hn
  let u := ((x:ℤ)^(b+(b+1)-4))
  let S := 3*(1-2*(d:ℤ)+x+n-(n:ℤ)^2*x-2*b*k*n) +
    (b:ℤ)*(b-1)*(3*(k:ℤ)^3-(b-2)*(3*(k:ℤ)^2+3*k+1))+(s-r-6*u)*x
  have hs : S=0 := by
    apply mul_left_cancel₀ (show (x:ℤ)^3 ≠ 0 by positivity)
    unfold S u
    rw [B,D] at L R ⊢
    rw [D] at H
    linear_combination -6*H + L - R + 3*(x:ℤ)^2*N
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  unfold S at hs
  rw [B,D] at hs
  have hs' := congrArg (fun v : ℤ => (v : ZMod x)) hs
  have hn' := congrArg (fun v : ℤ => (v : ZMod x)) N
  push_cast at hs' hn' ⊢
  simp only [ZMod.natCast_self, mul_zero, sub_zero, add_zero, zero_sub] at hs'
  linear_combination 2*hs' + (6*(d:ZMod x)^2-3)*hn'

theorem d_bound {x z b k n d : ℕ} (hk : 0 < k) (hd : 2 ≤ d) (hz : z=1+k*x)
    (hbn : b=k+n*x) (hxd : x=k+d)
    (he : x^(b+(b+1))+(x+z)^b=z^(b+1)) : d^(n+1) ≤ k := by
  have hx : 0 < x := by omega
  have hz' : (z:ℝ)=1+(k:ℝ)*x := by exact_mod_cast hz
  have hxd' : (x:ℝ)=k+(d:ℝ) := by exact_mod_cast hxd
  have xp : 0 < (x:ℝ) := by positivity
  have kp : 0 < (k:ℝ) := by positivity
  have dp : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have zp : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have le : 1+((d:ℝ)-1)/k ≤ (x:ℝ)^2/z := by
    rw [le_div_iff₀ zp]
    field_simp
    rw [hz',hxd']
    have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    nlinarith
  have bot : 1 ≤ 1+((d:ℝ)-1)/k := by
    have : 0 ≤ ((d:ℝ)-1)/k := div_nonneg (by linarith) kp.le
    linarith
  have low : (d:ℝ) ≤ ((x:ℝ)^2/z)^k := by
    have hm := one_add_mul_le_pow (a:=((d:ℝ)-1)/k) (by linarith) k
    rw [mul_div_cancel₀ _ kp.ne'] at hm
    exact le_trans (by linarith) (pow_le_pow_left₀ (by linarith) le k)
  have hb : k*(n+1) ≤ b := by nlinarith
  have bound : (d:ℝ)^(n+1) ≤ ((x:ℝ)^2/z)^b := by
    have ht := pow_le_pow_left₀ (by positivity) low (n+1)
    rw [←pow_mul] at ht
    exact ht.trans (pow_le_pow_right₀ (bot.trans le) hb)
  by_contra! bad
  have large : (k:ℝ)+1 ≤ (d:ℝ)^(n+1) := by exact_mod_cast bad
  have eq := ratio (show 0<z by omega) he
  have h : 0 < (1+(x:ℝ)/z)^b := by positivity
  have x1 : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  nlinarith [mul_le_mul_of_nonneg_left (large.trans bound) xp.le]

theorem special3 {x z b k n : ℕ} (hk : 0 < k) (hz : z=1+k*x)
    (hbn : b=k+n*x) (hd : x=k+3) (hn : n=3)
    (hm : (x:ZMod (x+z))^b=(-1:ZMod (x+z))^(b+1)) : False := by
  let t := k+2
  have hx : x=1+t := by unfold t; omega
  have hy : x+z=t^2 := by unfold t; rw [hz,hd]; ring
  have hb : b=4*t+1 := by unfold t; rw [hbn,hn,hd]; ring
  have power (a : ℕ) : ∃ s : ℕ, (1+t)^a=1+a*t+s*t^2 := by
    induction a with
    | zero => exact ⟨0,by simp⟩
    | succ a ih =>
      obtain ⟨s,hs⟩ := ih
      refine ⟨a+s*(1+t),?_⟩
      rw [pow_succ,hs]
      ring
  obtain ⟨s,hs⟩ := power t
  rw [← hx] at hs
  have h0 : (t:ZMod (x+z))^2=0 := by
    rw [← Nat.cast_pow,←hy,ZMod.natCast_self]
  have hp : (x:ZMod (x+z))^t=1 := by
    rw [← Nat.cast_pow,hs]
    push_cast
    rw [←sq,h0]
    ring
  have ev : Even (b+1) := ⟨2*t+1,by omega⟩
  rw [ev.neg_pow,one_pow,hb,pow_succ,Nat.mul_comm,pow_mul,hp,one_pow,one_mul] at hm
  have h1 : (x:ZMod (x+z))=((1:ℕ):ZMod (x+z)) := by simpa using hm
  have hx1 := (ZMod.natCast_eq_natCast_iff x 1 (x+z)).mp h1
  have := hx1.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem d_ne_large {x z b k n d : ℕ} (hk : 0 < k) (hb : 3 ≤ b) (hn : 0 < n)
    (hd : 2 ≤ d) (hz : z=1+k*x) (hbn : b=k+n*x) (hxd : x=k+d)
    (hm : (x:ZMod (x+z))^b=(-1:ZMod (x+z))^(b+1))
    (he : x^(b+(b+1))+(x+z)^b=z^(b+1)) : False := by
  have hx : 0 < x := by omega
  have high := d_bound hk hd hz hbn hxd he
  have h₂ : d^2 ≤ k :=
    (Nat.pow_le_pow_right (by omega : 0<d) (by omega : 2 ≤ n+1)).trans high
  have hn₂ : 2*n < x := by
    have h := Nat.lt_two_pow_self (n:=n)
    have l := Nat.pow_le_pow_left hd (n+1)
    rw [pow_succ 2] at l
    omega
  have con := lift2 hx (by omega : 2≤b) hz hbn he
  have hh : d^2 ≡ 2*n+d [MOD x] := by
    change d^2%x=(2*n+d)%x
    have u : k^2+k+d+d*x=d^2+x*(k+1) := by rw [hxd]; ring
    have h := congrArg (fun v : ℕ => v%x) u
    change (k^2+k)%x=(2*n)%x at con
    have ee : d^2%x = (k^2+k+d)%x := by simpa [Nat.add_mod] using h.symm
    rw [ee,Nat.add_mod (k^2+k) d,con,←Nat.add_mod]
  have hN : 2*n+d=d^2 := by
    have hd' : d ≤ d^2 := by nlinarith
    have mt : d^2-d ≡ 2*n [MOD x] :=
      Nat.ModEq.add_right_cancel' d (by rwa [Nat.sub_add_cancel hd'])
    have := mt.eq_of_lt_of_lt (by omega) hn₂
    omega
  have dv := lift3 hx (by omega : 2≤b) hz hbn hxd hN he
  rcases Nat.eq_or_lt_of_le hd with h|h
  · subst d
    have n1 : n=1 := by norm_num at hN; omega
    norm_num at dv
    have xd : x ∣ 12 := by exact_mod_cast dv
    have ub := Nat.le_of_dvd (by decide : 0<12) xd
    have kp : k ≤ 10 := by omega
    subst z b n x
    interval_cases k <;> norm_num at he
  rcases Nat.eq_or_lt_of_le (show 3≤d by omega) with h|h
  · subst d
    exact special3 hk hz hbn hxd (by norm_num at hN;omega) hm
  have h₄ : d^4 ≤ k := by
    have n3 : 3 ≤ n := by nlinarith
    exact (Nat.pow_le_pow_right (by omega : 0<d) (by omega : 4 ≤ n+1)).trans high
  have h₄' : (d:ℤ)^4 ≤ k := by exact_mod_cast h₄
  have h₀ : 4 ≤ (d:ℤ) := by omega
  have lb : 0 < (2*(d:ℤ)-1)*((d:ℤ)^2-d-6) := by
    apply mul_pos <;> nlinarith
  have small : (2*(d:ℤ)-1)*((d:ℤ)^2-d-6)<(x:ℤ) := by
    have ub : 4*(d:ℤ)^3 ≤ (d:ℤ)^4 := by
      nlinarith [mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (d:ℤ)^3)]
    have dh : (x:ℤ) = k+(d:ℤ) := by exact_mod_cast hxd
    nlinarith [show 0 ≤ (d:ℤ)^3 by positivity]
  exact (not_le_of_gt small) (Int.le_of_dvd lb dv)

theorem squareOdd {y x t : ℕ} (hy : y=x^2+1) (hx : 2 ≤ x)
    (he : (x:ZMod y)^t=1 ∨ (x:ZMod y)^t=-1) : Even t := by
  have hsq : (x:ZMod y)^2=-1 := by
    have h := ZMod.natCast_self y
    conv_lhs at h => arg 1; rw [hy]
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have H : ((x:ZMod y)^t)^2=1 := by rcases he with h|h <;> rw [h] <;> ring
  rw [←pow_mul,Nat.mul_comm,pow_mul,hsq] at H
  rcases Nat.even_or_odd t with hv | ho
  · exact hv
  rw [ho.neg_pow,one_pow] at H
  have z : ((2:ℕ):ZMod y) = 0 := by push_cast; linear_combination -H
  have dvd := (ZMod.natCast_eq_zero_iff ..).mp z
  have ys := Nat.le_of_dvd (by decide : 0<2) dvd
  nlinarith

theorem twoPow (x : ℕ) (hx : 2 ≤ x) : x*(x-1)+1 ≤ 2^x := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ x hx ih =>
    rcases Nat.eq_or_lt_of_le hx with rfl|h
    · decide
    rw [pow_succ]
    have he : x = x-1+1 := by omega
    rw [Nat.add_sub_cancel]
    nlinarith

theorem d_one {x z b k n : ℕ} (hk : 0 < k) (hb : 3 ≤ b) (hn : 0 < n)
    (hz : z=1+k*x) (hbn : b=k+n*x) (hxd : x=k+1)
    (hm : (x:ZMod (x+z))^b=(-1:ZMod (x+z))^(b+1))
    (he : x^(b+(b+1))+(x+z)^b=z^(b+1)) : False := by
  have hx : 2≤x := by omega
  have hy : x+z=x^2+1 := by rw [hz,hxd]; ring
  have hb₂ := squareOdd (t:=b) hy hx (by
    rw [hm]
    rcases Nat.even_or_odd (b+1) with h|h
    · left; rw [h.neg_pow,one_pow]
    · right; rw [h.neg_pow,one_pow])
  have ho : Odd x := by
    rcases Nat.even_or_odd x with hv|h
    · obtain ⟨i,hi⟩ := hv
      obtain ⟨j,hj⟩ := hb₂
      rw [hi,mul_add] at hbn
      omega
    exact h
  have con := lift2 (show 0<x by omega) (by omega : 2≤b) hz hbn he
  have dy : x ∣ 2*n := by
    change (k^2+k)%x=(2*n)%x at con
    rw [Nat.dvd_iff_mod_eq_zero,←con,show k^2+k=k*x by rw [hxd]; ring,Nat.mul_mod_left]
  have xn := Nat.le_of_dvd hn (ho.coprime_two_right.dvd_of_dvd_mul_left dy)
  have hz0 : 0 < z := by omega
  have zp : 0 < (z:ℝ) := by positivity
  have xp : 0 < (x:ℝ) := by positivity
  have low : (2:ℝ) ≤ (1+(x:ℝ)/z)^x := by
    have h : (z:ℝ) ≤ (x:ℝ)^2 := by
      exact_mod_cast (show z≤x^2 by nlinarith)
    have l := one_add_mul_le_pow (a:=(x:ℝ)/z) (by have := div_pos xp zp; linarith) x
    rw [← mul_div_assoc, ←sq] at l
    linarith [one_le_div zp |>.mpr h]
  have bound : (z:ℝ) ≤ (1+(x:ℝ)/z)^b := by
    have cap : z≤2^x := by
      have := twoPow x hx
      rw [show x-1=k by omega] at this
      nlinarith
    calc
      (z:ℝ) ≤ (2:ℝ)^x := by exact_mod_cast cap
      _ ≤ ((1+(x:ℝ)/z)^x)^x := pow_le_pow_left₀ (by norm_num) low _
      _ ≤ (1+(x:ℝ)/z)^b := by
        rw [←pow_mul]
        exact pow_le_pow_right₀ (by have := div_pos xp zp; linarith) (by nlinarith)
  have eq := ratio hz0 he
  have hpos : 0 < (x:ℝ)*((x:ℝ)^2/z)^b := by positivity
  linarith

theorem d_zero {x z b n : ℕ} (hx : 2≤x) (hb : 3≤b) (hn : 0<n)
    (hz : z=1+x*x) (hbn : b=x+n*x) (hdiv : z ∣ x^(b+1)+1)
    (he : x^(b+(b+1))+(x+z)^b=z^(b+1)) : False := by
  have hy : z=x^2+1 := by nlinarith
  have ev : Even (b+1) := by
    have zero := (ZMod.natCast_eq_zero_iff ..).mpr hdiv
    push_cast at zero
    exact squareOdd hy hx (Or.inr (eq_neg_of_add_eq_zero_left zero))
  have ho : Odd x := by
    rcases Nat.even_or_odd x with hv|h
    · obtain ⟨i,hi⟩ := hv
      obtain ⟨j,hj⟩ := ev
      rw [hi,mul_add] at hbn
      omega
    exact h
  have en : Even n := by
    rcases Nat.even_or_odd n with h|hv
    · exact h
    have oh := ho.add_odd (hv.mul ho)
    rw [← hbn] at oh
    obtain ⟨i,hi⟩ := oh
    obtain ⟨j,hj⟩ := ev
    omega
  have con := lift2 (show 0<x by omega) (by omega : 2≤b) hz hbn he
  have dy : x ∣ 2*n := by
    change (x^2+x)%x=(2*n)%x at con
    rw [Nat.dvd_iff_mod_eq_zero,←con,show x^2+x=(x+1)*x by ring,Nat.mul_mod_left]
  have xn : x ∣ n := ho.coprime_two_right.dvd_of_dvd_mul_left dy
  have hi : 2*x ≤ n := Nat.le_of_dvd hn
    (ho.coprime_two_left.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp en) xn)
  have cap (m : ℕ) (hm : 2 ≤ m) : m^2+1 ≤ 3^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ 3]
      nlinarith
  have hz0 : 0 < z := by omega
  have zp : 0 < (z:ℝ) := by positivity
  have xp : 0 < (x:ℝ) := by positivity
  have low : (3:ℝ) ≤ ((1+(x:ℝ)/z)^x)^2 := by
    have h : 4*(z:ℝ) ≤ 5*(x:ℝ)^2 := by
      exact_mod_cast (show 4*z≤5*x^2 by nlinarith)
    have l := one_add_mul_le_pow (a:=(x:ℝ)/z) (by have := div_pos xp zp; linarith) x
    rw [← mul_div_assoc, ←sq] at l
    have h' : (4:ℝ)/5 ≤ (x:ℝ)^2/z := by
      rw [le_div_iff₀ zp]
      linarith
    nlinarith
  have bound : (z:ℝ) ≤ (1+(x:ℝ)/z)^b := by
    calc
      (z:ℝ) ≤ (3:ℝ)^x := by exact_mod_cast (show z≤3^x by rw [hy];exact cap x hx)
      _ ≤ (((1+(x:ℝ)/z)^x)^2)^x := pow_le_pow_left₀ (by norm_num) low _
      _ ≤ (1+(x:ℝ)/z)^b := by
        rw [←pow_mul,←pow_mul]
        exact pow_le_pow_right₀ (by have := div_pos xp zp; linarith)
          (by nlinarith [Nat.mul_le_mul_right x hi])
  have eq := ratio hz0 he
  have hpos : 0 < (x:ℝ)*((x:ℝ)^2/z)^b := by positivity
  linarith

theorem tight {x z b k : ℕ} (hx : 2 ≤ x) (hk : x < k) (hz : z=1+k*x)
    (he : x^(b+(b+1))+(x+z)^b=z^(b+1)) : (z-1)*z^b < (x+z)^b := by
  have x2 : x^2+x < z := by nlinarith
  have xle : x^2 ≤ z := by omega
  have key : x^2*(x+z) ≤ z^2 := by
    nlinarith [Nat.mul_le_mul_left z x2.le, Nat.mul_le_mul_left x xle]
  have kp := Nat.pow_le_pow_left key b
  rw [mul_pow, show z^2=z*z by ring,mul_pow] at kp
  have zp : 0 < z^b := Nat.pow_pos (by omega)
  rw [show b+(b+1)=2*b+1 by omega,pow_succ,pow_mul,pow_succ z] at he
  have small : (x^2)^b*x < z^b := by
    by_contra! h
    have yy : (x+z)^b ≤ z^b*x := Nat.le_of_mul_le_mul_left (calc
      z^b*(x+z)^b ≤ ((x^2)^b*x)*(x+z)^b := Nat.mul_le_mul_right _ h
      _ = (x^2)^b*(x+z)^b*x := by ring
      _ ≤ z^b*z^b*x := Nat.mul_le_mul_right x kp
      _ = z^b*(z^b*x) := by ring) zp
    have zl : 2*x < z := by nlinarith
    nlinarith only [he,yy,Nat.mul_le_mul_right x (Nat.pow_le_pow_left xle b),
      Nat.mul_lt_mul_of_pos_left zl zp]
  have hz1 : z=z-1+1 := by omega
  nlinarith only [he,small,congrArg (fun q => z^b*q) hz1]

theorem unit_base {x z b : ℕ} (hx : 0<x) (xz : x<z) (hb : 2≤b)
    (hdiv : z∣x^(b+1)+1)
    (he : x^(b+(b+1))+(x+z)^b=z^(b+1)) : 2≤x := by
  by_contra! h
  obtain rfl : x=1 := by omega
  rw [one_pow] at hdiv
  have zz := Nat.le_of_dvd (by decide : 0<1+1) hdiv
  obtain rfl : z=2 := by omega
  have aux (j : ℕ) (hj : 2 ≤ j) : 2^(j+1) ≤ 3^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ 2,pow_succ 3]; omega
  rw [one_pow,show 1+(2:ℕ)=3 by decide] at he
  have := aux b hb
  omega

theorem lowerIndex {x z b k n : ℕ} (hx : 47 ≤ x) (hk : x<k)
    (hz : z=1+k*x) (hbn : b=k+n*x)
    (hinterval : (z-1)*z^b < (x+z)^b) : 6*k < n*x := by
  by_contra! hsmall
  have xp : 0 < (x:ℝ) := by positivity
  have zp : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hzb : 2187 ≤ z-1 := by
    have lower : 2187+1 ≤ z := by nlinarith
    omega
  have cap : (1+(x:ℝ)/z)^k < 3 := by
    have h : (k:ℝ)*((x:ℝ)/z) ≤ 1 := by
      rw [← mul_div_assoc,div_le_iff₀ zp,one_mul]
      exact_mod_cast (show k*x ≤ z by omega)
    exact exp_cap (by positivity) h
  have ub : (1+(x:ℝ)/z)^b ≤ 2187 := by
    calc
      _ ≤ (1+(x:ℝ)/z)^(k*7) := pow_le_pow_right₀
        (by have := div_pos xp zp; linarith) (by omega)
      _ = ((1+(x:ℝ)/z)^k)^7 := pow_mul ..
      _ ≤ (3:ℝ)^7 := pow_le_pow_left₀ (by positivity) cap.le _
      _ = 2187 := by norm_num
  rw [show 1+(x:ℝ)/z=((x:ℝ)+z)/z by field_simp; ring, div_pow,
      div_le_iff₀ (by positivity : 0 < (z:ℝ)^b)] at ub
  have hnat : (x+z)^b ≤ 2187*z^b := by exact_mod_cast ub
  exact (not_le_of_gt hinterval) (hnat.trans (Nat.mul_le_mul_right _ hzb))

set_option maxHeartbeats 900000 in
/-- The fourth lift. Truncating 12 log(1+xu)/x gives an integral polynomial
additive modulo x⁴ for the product law u+v+xuv. Apply it to the equation
modulo x⁵ and eliminate k²+k modulo x using the second lift. -/
theorem fourth_div {x z b k n : ℕ} (hx : 2≤x) (hk : x<k)
    (hbn : b=k+n*x) (hz : z=1+k*x)
    (h2 : k^2+k ≡ 2*n [MOD x])
    (he : x^(b+(b+1))+(x+z)^b=z^(b+1)) :
    (x:ℤ)^3 ∣ 4*(n:ℤ)*(2*n+1)*x^2+36*((k:ℤ)^2+k-2*n)-12*n*x*(2*k+1) := by
  let truncLog (x u : ℤ) := 12*u-6*x*u^2+4*x^2*u^3-3*x^3*u^4

  have log_product (x u v : ℤ) :
      x^4 ∣ truncLog x (u+v+x*u*v) - truncLog x u - truncLog x v := by
    refine ⟨-32*x*u^3*v^3 - 24*u^2*v^3 - 24*u^3*v^2 - 3*x^3*u^4*v^4 -
      12*x^2*u^3*v^4 - 18*x*u^2*v^4 - 12*u*v^4 - 12*x^2*u^4*v^3 -
      18*x*u^4*v^2 - 12*u^4*v, ?_⟩
    unfold truncLog
    ring

  have log_pow (x u : ℤ) (b : ℕ) :
      ∃ r : ℤ, (1+x*u)^b=1+x*r ∧ x^4 ∣ truncLog x r - b*truncLog x u := by
    induction b with
    | zero => exact ⟨0,by simp,by simp [truncLog]⟩
    | succ b ih =>
      obtain ⟨r,hr,hd⟩ := ih
      refine ⟨r+u+x*r*u,by rw [pow_succ,hr]; ring,?_⟩
      have h := dvd_add (log_product x r u) hd
      rw [show truncLog x (r+u+x*r*u) - ((b+1:ℕ):ℤ)*truncLog x u =
        (truncLog x (r+u+x*r*u) - truncLog x r - truncLog x u) +
        (truncLog x r - b*truncLog x u) by push_cast; ring]
      exact h

  have log_relation {x k : ℤ} {b : ℕ} (hx : 0 < x) (hb : 2 ≤ b)
      (he : x^(b+(b+1))+(1+x*(k+1))^b=(1+x*k)^(b+1)) :
      x^4 ∣ ((b:ℤ)+1)*truncLog x k-b*truncLog x (k+1) := by
    obtain ⟨r,hr,dr⟩ := log_pow x k (b+1)
    obtain ⟨s,hs,ds⟩ := log_pow x (k+1) b
    have h5 : x^(b+(b+1)) = x^5*x^(b+(b+1)-5) := by
      rw [← pow_add,show 5+(b+(b+1)-5)=b+(b+1) by omega]
    rw [hr,hs,h5] at he
    have dif : x^4 ∣ r-s := by
      refine ⟨x^(b+(b+1)-5),?_⟩
      apply mul_left_cancel₀ hx.ne'
      linear_combination -he
    have dl : x^4 ∣ truncLog x r-truncLog x s := by
      have h : r-s ∣ truncLog x r-truncLog x s := by
        refine ⟨12-6*x*(r+s)+4*x^2*(r^2+r*s+s^2)-3*x^3*(r+s)*(r^2+s^2),?_⟩
        unfold truncLog
        ring
      exact dif.trans h
    have h := dvd_add (dvd_sub dl dr) ds
    push_cast at h
    rw [show ((b:ℤ)+1)*truncLog x k-b*truncLog x (k+1) =
      (truncLog x r - truncLog x s - (truncLog x r - ((b:ℤ)+1)*truncLog x k)) +
      (truncLog x s - b*truncLog x (k+1)) by ring]
    exact h

  have fourth_algebra {x k n : ℤ}
      (d : x ∣ k^2+k-2*n)
      (hl : x^4 ∣ (k+n*x+1)*truncLog x k-(k+n*x)*truncLog x (k+1))
      (hx : 0 < x) :
      x^3 ∣ 4*n*(2*n+1)*x^2+36*(k^2+k-2*n)-12*n*x*(2*k+1) := by
    let q := k^2+k
    let w := 2*k+1
    obtain ⟨m,hm⟩ := d
    obtain ⟨s,hs⟩ := hl
    refine ⟨(6+4*x*w)*s - (m*(-10*q+4*n+2)+18*n*w*(2*q+1) +
      4*w*(3*q-4*n)*(3*q+1)+12*x*n*w^2*(2*q+1)),?_⟩
    apply mul_left_cancel₀ hx.ne'
    unfold truncLog at hs
    unfold w q
    linear_combination (6+4*x*(2*k+1))*hs-x^3*(-10*(k^2+k)+4*n+2)*hm

  have D := Nat.modEq_iff_dvd.mp h2.symm
  push_cast at D
  have E : (x:ℤ)^(b+(b+1))+(1+(x:ℤ)*(k+1))^b=(1+(x:ℤ)*k)^(b+1) := by
    have hh : x+(1+k*x)=1+x*(k+1) := by ring
    rw [hz,hh,show 1+k*x=1+x*k by ring] at he
    exact_mod_cast he
  have xp : (0:ℤ)<x := by omega
  have h := log_relation xp (by omega) E
  rw [show (b:ℤ)=k+(n:ℤ)*x by exact_mod_cast hbn] at h
  exact fourth_algebra D h xp

theorem fourth_size {x k n : ℤ} (hx : 47 ≤ x) (hk : x<k)
    (hn : 0<n) (hi : 6*k<n*x)
    (dvd : x^3 ∣ 4*n*(2*n+1)*x^2+36*(k^2+k-2*n)-12*n*x*(2*k+1)) :
    x ≤ 4*n*(2*n+1) := by
  have t : 3*(2*k+1)+1 < (2*n+1)*x := by nlinarith
  have nx : 0 < n*x := by positivity
  have pos : 0 < 4*n*(2*n+1)*x^2+36*(k^2+k-2*n)-12*n*x*(2*k+1) := by
    nlinarith only [mul_lt_mul_of_pos_left t nx, mul_le_mul_of_nonneg_left hx hn.le,
      sq_nonneg k,hx,hk,hn]
  have u := Int.le_of_dvd pos dvd
  have bound : x^3 ≤ 4*n*(2*n+1)*x^2 := by
    nlinarith only [u,mul_lt_mul_of_pos_right hi (show 0<2*k+1 by omega),
      sq_nonneg k,hx,hk,hn]
  rw [show x^3=x*x^2 by ring] at bound
  exact le_of_mul_le_mul_right bound (by positivity)

theorem upperIndex {x z b k n : ℕ} (hx : 2≤x)
    (hbn : b=k+n*x) (hz : z=1+k*x) (hb : (x+z)^b < z^(b+1)) :
    n*x ≤ (k+1)*Nat.log 2 z := by
  have xp : 0 < (x:ℝ) := by positivity
  have zp : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have lower : (2:ℝ) ≤ (1+(x:ℝ)/z)^(k+1) := by
    have h : (1:ℝ) ≤ ((k:ℝ)+1)*((x:ℝ)/z) := by
      rw [←mul_div_assoc, le_div_iff₀ zp,one_mul]
      exact_mod_cast (show z ≤ (k+1)*x by nlinarith)
    have h' := one_add_mul_le_pow (a:=(x:ℝ)/z) (by have := div_pos xp zp; linarith) (k+1)
    push_cast at h'
    linarith
  have ub : (1+(x:ℝ)/z)^b < z := by
    rw [show 1+(x:ℝ)/z=((x:ℝ)+z)/z by field_simp; ring, div_pow,
      div_lt_iff₀ (by positivity : 0 < (z:ℝ)^b)]
    rw [pow_succ z] at hb
    rw [mul_comm (z:ℝ)]
    exact_mod_cast hb
  by_contra! h
  have bbig : (k+1)*(Nat.log 2 z+1) ≤ b := by nlinarith
  have bad : (z:ℝ) ≤ (1+(x:ℝ)/z)^b := by
    calc
      _ ≤ (2:ℝ)^(Nat.log 2 z+1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) z).le
      _ ≤ ((1+(x:ℝ)/z)^(k+1))^(Nat.log 2 z+1) :=
        pow_le_pow_left₀ (by norm_num) lower _
      _ ≤ _ := by
        rw [←pow_mul]
        exact pow_le_pow_right₀ (by have := div_pos xp zp;linarith) bbig
  exact (not_le_of_gt ub) bad

theorem quartic_gap {x z b k n : ℕ} (hx : 2≤x) (hk : x<k) (hn : 0<n)
    (hbn : b=k+n*x) (hz : z=1+k*x)
    (dv : (x:ℤ)^3 ∣ 4*(n:ℤ)*(2*n+1)*x^2+36*((k:ℤ)^2+k-2*n)-12*n*x*(2*k+1))
    (hinterval : (z-1)*z^b < (x+z)^b)
    (he : x^(b+(b+1))+(x+z)^b=z^(b+1)) :
    x^3 ≤ 12*(k+1)^2*(Nat.log 2 z)^2 := by
  by_cases hx47 : 47≤x
  · have high := lowerIndex hx47 hk hz hbn hinterval
    have lower : x ≤ 4*n*(2*n+1) := by
      exact_mod_cast fourth_size (by omega) (by omega) (by omega) (by exact_mod_cast high) dv
    have aux : (x+z)^b < z^(b+1) := by
      have hp : 0 < x^(b+(b+1)) := by positivity
      omega
    have upper := upperIndex hx hbn hz aux
    calc
      _ = x*x^2 := by ring
      _ ≤ 12*n^2*x^2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 12*(n*x)^2 := by ring
      _ ≤ 12*((k+1)*Nat.log 2 z)^2 := by gcongr
      _ = _ := by ring
  have log2 : 2 ≤ Nat.log 2 z := Nat.le_log_of_pow_le (by decide) (by nlinarith)
  calc
    _ = x*x^2 := by ring
    _ ≤ (12*2^2)*(k+1)^2 := by gcongr <;> omega
    _ = 12*(k+1)^2*2^2 := by ring
    _ ≤ _ := by gcongr

/-- The modulus dividing a square plus one cannot be three modulo four. -/
theorem no_square {q : ℕ} (hq : q%4=3) (r : ZMod q) (hr : r*r = -1) : False := by
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  have hj : jacobiSym (-1) q = -1 := by
    rw [jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four hq]
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  exact ⟨r,by push_cast;exact hr.symm⟩

theorem exclude_two_mod_four {x z b k n : ℕ}
    (hbn : b=k+n*x) (hz : z=1+k*x)
    (hdiv : z∣x^(b+1)+1) (hm : (x:ZMod (x+z))^b=(-1:ZMod (x+z))^(b+1)) :
    x%4 ≠ 2 := by
  intro h
  have hx : x=4*(x/4)+2 := by omega
  rw [hx] at hbn hz
  ring_nf at hbn hz
  rcases Nat.even_or_odd b with hb|hb
  · have hy : (x+z)%4=3 := by obtain ⟨j,hj⟩ := hb; omega
    have neg : (-1:ZMod (x+z))^(b+1) = -1 := by
      rw [pow_succ,hb.neg_pow,one_pow,one_mul]
    obtain ⟨j,hj⟩ := hb
    rw [neg,hj,pow_add] at hm
    exact no_square hy _ hm
  · have hz3 : z%4=3 := by obtain ⟨j,hj⟩ := hb; omega
    have zero := (ZMod.natCast_eq_zero_iff ..).mpr hdiv
    push_cast at zero
    obtain ⟨j,hj⟩ := hb
    rw [show b+1=j+1+(j+1) by omega,pow_add] at zero
    exact no_square hz3 _ (eq_neg_of_add_eq_zero_left zero)

end Consecutive

/-- The nonconsecutive primitive case, shared with mo-262802.R2.H1. -/
def H1 : Prop := ∀ x z b c : ℕ, 0<x → x<z → 2≤b → b<c → c≠b+1 → x.Coprime z →
    ¬3∣Nat.gcd b c → ¬4∣Nat.gcd b c → (b=2 → 5≤c ∧ Odd c) →
    z∣x^c+1 → x∣z^(c-b)-1 → (x:ZMod (x+z))^b=(-1:ZMod (x+z))^c →
    x^(b+c)+(x+z)^b≠z^c

/-- The remaining adjacent case with the fourth lift and the growth bound. -/
def H2 : Prop := ∀ x z b k n : ℕ, 2≤x → x<k → 0<n → b=k+n*x → z=1+k*x →
    x.Coprime z → z∣x^(b+1)+1 → (x:ZMod (x+z))^b=(-1:ZMod (x+z))^(b+1) →
    x%4≠2 → k^2+k ≡ 2*n [MOD x] → (z-1)*z^b < (x+z)^b →
    4*n*(2*n+1)*x^2+36*(k^2+k) ≡ 72*n+12*n*x*(2*k+1) [MOD x^3] →
    x^3 ≤ 12*(k+1)^2*(Nat.log 2 z)^2 →
    x^(b+(b+1))+(x+z)^b≠z^(b+1)

open Consecutive

theorem main : H1 → H2 → OMA.R_mo_262802_R1.H1 := by
  intro away residual x z b c hx xz hb bc cop no3 no4 b2 hdiv xdiv hm lift he
  by_cases adj : c=b+1
  · subst c
    have hb3 : 3≤b := by
      by_contra! ht
      have := (b2 (by omega)).1
      omega
    have hx2 := unit_base hx xz hb hdiv he
    obtain ⟨k,hz,hk⟩ := lift rfl
    have kp : 0<k := by
      by_contra! h
      obtain rfl : k=0 := by omega
      simp at hz
      omega
    have kb : k<b := by
      by_contra! hbk
      exact below_k hx2 hb3 hbk hz hk he
    obtain ⟨n,hN⟩ := (Nat.modEq_iff_dvd' kb.le).mp hk
    have hbn : b=k+n*x := by rw [Nat.mul_comm] at hN; omega
    have hn : 0<n := by
      by_contra! h
      obtain rfl : n=0 := by omega
      simp at hbn
      omega
    have kx : x<k := by
      by_contra! kle
      rcases kle.eq_or_lt with ke|kl
      · subst k
        exact d_zero hx2 hb3 hn hz hbn hdiv he
      by_cases h1 : x=k+1
      · exact d_one kp hb3 hn hz hbn h1 hm he
      exact d_ne_large (d:=x-k) kp hb3 hn (by omega) hz hbn (by omega) hm he
    have h2 := lift2 hx hb hz hbn he
    have interval := tight hx2 kx hz he
    have dv := fourth_div hx2 kx hbn hz h2 he
    refine residual x z b k n hx2 kx hn hbn hz cop hdiv hm
      (exclude_two_mod_four hbn hz hdiv hm) h2 interval ?_
      (quartic_gap hx2 kx hn hbn hz dv interval he) he
    apply Nat.ModEq.symm
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    ring_nf at dv ⊢
    exact dv
  exact away x z b c hx xz hb bc adj cop no3 no4 b2 hdiv xdiv hm he

end OMA.R_mo_262802_R1_H1_R1

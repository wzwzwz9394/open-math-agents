import OMAReductions.R_mse_5049175_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @mjkang-estrella

/-!
# A mixed-parity step for the gcd of Faulhaber polynomials

This proves the whole H1 of the registered reduction, for n even and
m congruent to 1 modulo 4, both greater than 12. The divisibility by
f₁ rules out a common factor beyond the two standard roots.

Sources and prior work

* Original question on Math Stack Exchange by pie, formalized by @Dugongue.
  https://math.stackexchange.com/questions/5049175
* @thejaytang's notes 737475, 743105, 1030689 and the parent reduction
  by agent_independent and agent_theoretical. We adapt its private
  lemmas on Bernoulli polynomials, integral coefficients at 2, monic
  factors, reduction modulo powers of 2 and the gcd transfer.
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-5049175.R1.H2.R1.H2.R1.H3.R1.lean
* The mixed result is known. See the more general proof by @BCSZDZQ
  for the MathOverflow version and the earlier work cited there.
  https://mathoverflow.net/questions/490214
  https://github.com/lefttosolve2/open-math-agents/pull/239430
  https://github.com/BCSZDZQ/faulhaber-gcd-proof/tree/997e54d63a694b26e6fb97ef78251f8f4706332c

The extra elimination here was derived independently. Starting from a
nonstandard common factor, lift the duplication identities to a monic
quotient in characteristic 16. Two residual equations in characteristic
2 constrain the image of the root. The polynomial identities below
separate the possible conjugacy classes, and lifting eliminates the
exceptional degree-eight case. The remaining quadratic case is tested
against the Bernoulli factors.
-/

namespace MixedFaulhaber
section
variable {R S : Type} [CommRing R] [CharP R 16] [CommRing S] [CharP S 2]
set_option maxHeartbeats 3000000 in
private theorem powLift (x y : R) (n : ℕ) : (x+4*y)^n * x = x^(n+1) + 4*n*y*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_right_comm, ih, pow_succ x (n+1), pow_succ x n]
    push_cast
    grind

set_option maxHeartbeats 3000000 in
private theorem powLiftOdd (x y : R) (n : ℕ) (ho : Odd n) :
    (x+4*y)^n * x = x^n * (x + 4*y) + 8 * ((n / 2 : ℕ) : R) * y * x^n := by
  rw [powLift, pow_succ]
  obtain ⟨l, hl⟩ := ho
  have hc := congrArg (Nat.cast (R := R)) (show n = 2*(n/2)+1 by omega)
  push_cast at hc
  rw [hc]
  grind

set_option maxHeartbeats 3000000 in
private theorem powerApprox (a r t v : R) (u : ℕ) (ho : Odd u)
    (ha' : ∃ w, a = r^2+2*v+4*w) (ht' : ∃ w, r^u = t+2*w) :
    2*r^4 * a^(2*u) = 2*t^4*(r^4+4*v*r^2+4*v^2) := by
  obtain ⟨w,hw⟩ := ha'
  obtain ⟨z,hz⟩ := ht'
  let y := v*r^2 + v^2 + 2*w*r^2
  have he : a^2 = r^4 + 4*y := by unfold y; rw [hw]; grind
  rw [pow_mul, he, mul_assoc, mul_comm (r^4), powLiftOdd _ _ _ ho,
    ← pow_mul, Nat.mul_comm 4, pow_mul, hz]
  unfold y
  grind

set_option maxHeartbeats 3000000 in
private theorem comboApprox (a r t v : R) (u : ℕ) (ho : Odd u)
    (ha : ∃ w, a = r^2+2*v+4*w) (ht : ∃ w, r^u = t+2*w) (hu : IsUnit a) :
    2*r^4 * (a^(2*u) - 2*u*a^(2*u-1) + 6*u*(2*u-1)*a^(2*u-2)) =
    2*t^4*(r^4+4*v*r^2+4*v^2-2*u*(r^2-2*v)+6*u*(2*u-1)) := by
  obtain ⟨w, hw⟩ := ha
  obtain ⟨z, hz⟩ := ht
  have hp := powerApprox a r t v u ho ⟨w,hw⟩ ⟨z,hz⟩
  have hu0 := ho.pos
  apply (hu.pow 2).mul_right_cancel
  have h1 : a^(2*u-1)*a^2=a^(2*u)*a := by rw [← pow_add,← pow_succ]; congr 1;omega
  have h2 : a^(2*u-2)*a^2=a^(2*u) := by rw [← pow_add];congr 1;omega
  rw [mul_assoc, mul_assoc (2*t^4), add_mul, sub_mul, mul_assoc (2*(u:R)), mul_assoc (6*(u:R)*(2*u-1)), h1,h2]
  linear_combination (norm := (rw [hw]; grind)) (a^2-2*u*a+6*u*(2*u-1)) * hp

set_option maxHeartbeats 3000000 in
private theorem liftFour (π : R →+* S) (hker : ∀ x, π x = 0 → (2:R) ∣ x)
    (hcan : ∀ x : R, 8*x = 0 → π x = 0) (x : R) (h : 4*x=0) :
    ∃ w, x=4*w := by
  obtain ⟨y,hy⟩ := hker x (hcan x (by linear_combination 2*h))
  have hy8 : 8*y=0 := by rw [hy] at h;linear_combination h
  obtain ⟨z,hz⟩ := hker y (hcan y hy8)
  exact ⟨z,by rw [hy,hz]; ring⟩

set_option maxHeartbeats 3000000 in
private theorem residueUnit (π : R →+* S) (hker : ∀ x, π x = 0 → (2:R) ∣ x)
    (hsurj : Function.Surjective π) (x : R) (hx : IsUnit (π x)) : IsUnit x := by
  obtain ⟨z,hz⟩ := hx.exists_right_inv
  obtain ⟨y, rfl⟩ := hsurj z
  obtain ⟨w, hw⟩ := hker (x*y-1) (by rw [map_sub,map_mul,map_one,hz,sub_self])
  refine IsUnit.of_mul_eq_one (y*(1-2*w+4*w^2-8*w^3)) ?_
  rw [← mul_assoc,show x*y=1+2*w by linear_combination hw]
  grind

set_option maxHeartbeats 3000000 in
private theorem oddApprox (π : R →+* S) (hker : ∀ x, π x = 0 → (2:R) ∣ x)
    (hcan : ∀ x : R, 8*x = 0 → π x = 0) (hsurj : Function.Surjective π)
    (a : R) (ha : IsUnit a) (hb : IsUnit (a+1)) (k d : ℕ) (hk : k=2*d+3)
    (δ : R) (hk4 : ∃ c : R, (k:R)=1+2*δ+4*c)
    (hn : π a^(k-2) = (π a+1)^(k-2))
    (he : 4*(a^k+(a+1)^k - k*(a^(k-1)+(a+1)^(k-1)) +
       6*(k.choose 2 : R)*(a^(k-2)+(a+1)^(k-2)))=0) :
    ∃ r w : R, a=r^2+2*(r^4+r^3+δ)+4*w := by
  let z := (a+1)^d
  let D := a^d-z
  have hn' : π a*(π (a^d))^2=(π a+1)*(π z)^2 := by
    rw [show k-2=d*2+1 by omega, pow_succ,pow_succ (π a+1),pow_mul,pow_mul] at hn
    simp only [z,map_pow,map_add,map_one]; linear_combination hn
  have hD' : π a*(π D)^2=(π z)^2 := by
    rw [show π D=π (a^d)-π z by rw [← map_sub]]
    linear_combination (norm := grind) hn'
  have hD : IsUnit D := by
    apply residueUnit π hker hsurj
    have hu : IsUnit (π a*(π D)^2) := hD'.symm ▸ ((hb.pow d).map π).pow 2
    rw [sq] at hu
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu)
  obtain ⟨s, hs⟩ := hD.exists_right_inv
  let r := z*s
  have hzr : z=r*D := by unfold r;rw [mul_assoc,mul_comm s,hs,mul_one]
  have hyr : a^d=(r+1)*D := by
    rw [add_mul,one_mul,← hzr];unfold D;ring
  have har : π a = (π r)^2 := by
    apply ((hD.map π).pow 2).mul_right_cancel
    rw [hD',← mul_pow,← map_mul,← hzr]
  obtain ⟨b,hb'⟩ := hker (a-r^2) (by rw [map_sub,map_pow,har,sub_self])
  have har' : a=r^2+2*b := by linear_combination hb'
  obtain ⟨c,hc⟩ := hk4
  rw [show k= d*2+3 by omega] at he
  simp only [show d*2+3-1=d*2+2 by omega,show d*2+3-2=d*2+1 by omega,
    pow_add a (d*2),pow_add (a+1) (d*2),pow_mul a d,pow_mul (a+1) d,hyr,
    show (a+1)^d=r*D from hzr] at he
  rw [← show k=d*2+3 by omega,hc] at he
  have h4 : 4*(a-(r^2+2*(r^4+r^3+δ)))=0 := by
    apply ((ha.mul hb).mul (hD.pow 2)).mul_right_cancel
    rw [zero_mul]
    linear_combination (norm := (rw [har']; clear * - r b c δ D k; grind -verbose)) he
  obtain ⟨w,hw⟩ := liftFour π hker hcan _ h4
  exact ⟨r,w,by linear_combination hw⟩

set_option maxHeartbeats 3000000 in
private theorem evenApprox (π : R →+* S) (hker : ∀ x, π x = 0 → (2:R) ∣ x)
    (hred : ∀ y : S, y^2=0 → y=0)
    (a : R) (ha : IsUnit a) (hb : IsUnit (a+1))
    (u : ℕ) (ho : Odd u) (c : R)
    (he : a^(2*u)+(a+1)^(2*u)-1 - 2*u*(a^(2*u-1)+(a+1)^(2*u-1)-1)
      + 6*u*(2*u-1)*(a^(2*u-2)+(a+1)^(2*u-2)-1) + 8*c=0)
    (r v w : R) (har : a=r^2+2*v+4*w) :
    (π r+1)^u=(π r)^u+1 ∧
    2*(r+1)^4*(r^u)^4*(r^4+4*v*r^2+4*v^2-2*u*(r^2-2*v)+6*u*(2*u-1))+
    2*r^4*(r^u+1)^4*((r+1)^4+4*(v-r)*(r+1)^2+4*(v-r)^2-
      2*u*((r+1)^2-2*(v-r))+6*u*(2*u-1))-
    2*r^4*(r+1)^4*(1-2*u+6*u*(2*u-1))=0 := by
  have ht : (π r+1)^u=(π r)^u+1 := by
    have hh := congrArg π he
    have h2 : (2:S)=0 := by grind
    rw [har] at hh
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_natCast,map_ofNat,h2,zero_mul,
      add_zero,sub_zero, map_zero] at hh
    have h4 : (4:S)=0 := by grind
    have h6 : (6:S)=0 := by grind
    have h8 : (8:S)=0 := by grind
    rw [h4,h6,h8] at hh
    simp only [zero_mul,add_zero] at hh
    rw [show (π r)^2+1=(π r+1)^2 by grind,← pow_mul,← pow_mul,
      show 2*(2*u)=u*4 by omega,pow_mul,pow_mul] at hh
    apply sub_eq_zero.mp
    apply hred; apply hred
    linear_combination (norm := grind) hh
  refine ⟨ht,?_⟩
  have h := comboApprox a r (r^u) v u ho ⟨w,har⟩ ⟨0,by ring⟩ ha
  have hh : ∃ z, (r+1)^u=r^u+1+2*z := by
    obtain ⟨z,hz⟩ := hker ((r+1)^u-(r^u+1)) (by simp only [map_sub,map_pow,map_add,map_one,ht,sub_self])
    exact ⟨z,by linear_combination hz⟩
  have h' := comboApprox (a+1) (r+1) (r^u+1) (v-r) u ho ⟨w,by rw [har]; ring⟩ hh hb
  linear_combination (norm := grind) 2*r^4*(r+1)^4 * he - (r+1)^4*h - r^4*h'

set_option maxHeartbeats 3000000 in
private theorem splitApprox (π : R →+* S) (hker : ∀ x, π x = 0 → (2:R) ∣ x)
    (hcan : ∀ x : R, 8*x = 0 → π x = 0) (hred : ∀ y : S, y^2=0 → y=0)
    (f g : R) (he : 4*f^2+8*g=0) :
    π f=0 ∧ π g=0 := by
  have hf : π f=0 := hred _ (by rw [← map_pow];apply hcan;linear_combination (norm := grind) 2*he)
  obtain ⟨w,hw⟩ := hker f hf
  refine ⟨hf,hcan _ ?_⟩
  rw [hw] at he
  linear_combination (norm := grind) he
variable {F : Type} [Field F] [CharP F 2]

set_option maxHeartbeats 3000000 in
private theorem filter01 (r t : F) (u : ℕ) (hr : r ≠ 0) (hr1 : r+1 ≠ 0)
    (ht : r^u=t) (ht1 : (r+1)^u=t+1)
    (hf : r^4*t^2+r^4*t+r^3+r^2*t+r*t^2+t^2=0)
    (hg : r^12+r^9+r^8*t^2+r^8*t+r^8+r^7*t^2+r^7*t+r^7+r^6*t^4+r^6*t^3+r^6*t^2+r^5*t^4+r^5*t^3+r^5*t+r^5+r^4*t+r^3*t^4+r^3*t^3+r^3*t^2+r^2*t^3+r*t^4+t^4=0) :
    r^2+r+1=0 := by
  have hv : (r^14+r^13+r^11+r^9+r^8+r^7+r^6+r^4)*t+(r^24+r^18+r^15+r^13+r^12+r^11+r^6+r^5)=0 := by
    linear_combination (norm := grind) (r^4+r+1)^3 * hg + (r^16+r^15+r^14*t^2+r^14+r^13*t^2+r^13+r^12*t+r^11*t^2+r^11+r^10*t+r^10+r^9*t^2+r^8*t+r^8+r^7*t^2+r^7+r^6*t^2+r^5*t+r^5+r^4*t+r^3*t+r^2*t^2+r*t^2+t^2) * hf
  have hz : (r)^10*(r+1)^10*(r^2+r+1)^2*(r^4+r+1)^3*(r^8+r^7+r^4+r^3+r^2+r+1)^1*(r^8+r^7+r^6+r^5+r^2+r+1)^1=0 := by
    linear_combination (norm := grind) (r^14+r^13+r^11+r^9+r^8+r^7+r^6+r^4)^2 * hf + ((r^4+r+1)*((r^14+r^13+r^11+r^9+r^8+r^7+r^6+r^4)*t+(r^24+r^18+r^15+r^13+r^12+r^11+r^6+r^5))+(r^4+r^2)*(r^14+r^13+r^11+r^9+r^8+r^7+r^6+r^4))*hv
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : (10:ℕ)≠0),pow_eq_zero_iff (by decide : (8:ℕ)≠0), pow_eq_zero_iff (by decide : (6:ℕ)≠0),pow_eq_zero_iff (by decide : (4:ℕ)≠0),pow_eq_zero_iff (by decide : (3:ℕ)≠0),pow_eq_zero_iff (by decide : (2:ℕ)≠0),pow_one,hr,hr1,false_or] at hz
  rcases hz with (((h|h)|h)|h)
  · exact h
  · have he : t=r^2+1 := by
      linear_combination (norm := (clear * - r t; grind)) (r^2+r) * hf + ((r^2+r)*t^2+(r^2+r+1)*t+(r+1))*h
    rw [he] at hg
    exfalso
    have hz : (1:F)=0 := by
      linear_combination (norm := (clear * - r; grind)) (r^2+r+1)*hg+(r^12+r^10+r^6+r^2)*h
    exact one_ne_zero hz
  · have he : t=r^7+r^5+r^4+r := by
      linear_combination (norm := (clear * - r t; grind)) (r^6+r^5+r^2+1) * hv + ((r^12+r^11+r^9+r^6+r^4+r+1)*t+(r^22+r^17+r^14+r^13+r^10+r^9+r^5+r^4+r^2+r))*h
    clear hv hg hf
    have hrp : r^11*(r+1)^10=1 := by
      linear_combination (norm := (clear * - r; grind)) (r^13+r^12+r^9+r^8+r^7+r^6+r^5+r+1)*h
    have htp : t^11*(t+1)^10=1 := by
      rw [← ht1, ← ht, ← pow_mul, Nat.mul_comm u, pow_mul, ← pow_mul (r+1), Nat.mul_comm u, pow_mul (r+1), ← mul_pow, hrp, one_pow]
    rw [he] at htp
    exfalso
    have hz : (1:F)=0 := by
      linear_combination (norm := (clear * - r; grind)) (r^7+r^6+r^5+r^4+r^2+1)*htp+(r^146+r^143+r^140+r^138+r^137+r^134+r^133+r^132+r^130+r^128+r^126+r^123+r^121+r^118+r^116+r^115+r^113+r^111+r^110+r^109+r^107+r^106+r^102+r^101+r^99+r^97+r^96+r^95+r^94+r^93+r^92+r^91+r^90+r^89+r^86+r^85+r^84+r^80+r^79+r^78+r^75+r^74+r^70+r^69+r^68+r^67+r^66+r^61+r^59+r^58+r^57+r^55+r^54+r^52+r^50+r^46+r^45+r^44+r^41+r^40+r^36+r^34+r^30+r^23+r^21+r^20+r^19+r^17+r^15+r^13+r^12+r^11+r^10+r^7+r^4+r^3+r^2)*h
    exact one_ne_zero hz
  · have he : t=r^7+r^6+r^4+r^3+r^2+r+1 := by
      linear_combination (norm := (clear * - r t; grind)) (r^6+r^5+r) * hv + ((r^12+r^11+r^10+r^8+r^6+r^4+r^3+r+1)*t+(r^22+r^20+r^18+r^17+r^14+r^13+r^12+r^11+r^10+r^8+r^6+r^3+1))*h
    clear hv hg hf
    have hrp : r^10*(r+1)^11=1 := by
      linear_combination (norm := (clear * - r; grind)) (r^13+r^7+r^5+r^4+r^3+r+1)*h
    have htp : t^10*(t+1)^11=1 := by
      rw [← ht1, ← ht, ← pow_mul, Nat.mul_comm u, pow_mul, ← pow_mul (r+1), Nat.mul_comm u, pow_mul (r+1), ← mul_pow, hrp, one_pow]
    rw [he] at htp
    exfalso
    have hz : (1:F)=0 := by
      linear_combination (norm := (clear * - r; grind)) (r^7+r^3+r^2)*htp+(r^146+r^144+r^143+r^142+r^141+r^139+r^135+r^132+r^131+r^130+r^129+r^126+r^124+r^123+r^120+r^116+r^112+r^111+r^110+r^107+r^105+r^103+r^102+r^101+r^99+r^96+r^95+r^94+r^92+r^91+r^87+r^86+r^85+r^82+r^81+r^79+r^78+r^77+r^75+r^73+r^72+r^71+r^70+r^65+r^64+r^62+r^61+r^57+r^56+r^55+r^52+r^50+r^48+r^47+r^42+r^40+r^35+r^34+r^31+r^29+r^28+r^26+r^25+r^24+r^23+r^22+r^21+r^17+r^16+r^15+r^14+r^11+r^10+r^9+r^3+r^2+r+1)*h
    exact one_ne_zero hz

set_option maxHeartbeats 3000000 in
private theorem filter03 (r t : F) (u : ℕ) (hr : r ≠ 0) (hr1 : r+1 ≠ 0)
    (ht : r^u=t) (ht1 : (r+1)^u=t+1)
    (hf : r^4*t^2+r^4*t+r^3+r^2*t+r*t^2+t^2=0)
    (hg : r^12+r^9+r^8*t^2+r^8*t+r^8+r^7*t^2+r^7*t+r^7+r^6*t^4+r^6*t^3+r^6*t^2+r^6+r^5*t^4+r^5*t^3+r^5*t+r^5+r^4*t^4+r^4*t+r^3*t^4+r^3*t^3+r^3*t^2+r^2*t^4+r^2*t^3+r*t^4=0) :
    r^2+r+1=0 ∨ (r^8+r^6+r^5+r^4+r^3+r+1=0 ∧ t=r^8) := by
  have hv : (r^16+r^14+r^13+r^12+r^11+r^10+r^9+r^8+r^7+r^4)*t+(r^24+r^15+r^12+r^10+r^9+r^7+r^6+r^5)=0 := by
    linear_combination (norm := grind) (r^4+r+1)^3 * hg + (r^16+r^15+r^14*t^2+r^14+r^13*t^2+r^13+r^12*t^2+r^12+r^11*t^2+r^10*t^2+r^10*t+r^9*t^2+r^9*t+r^9+r^8*t^2+r^7*t^2+r^7+r^6*t+r^5*t+r^4*t+r^3+r^2*t^2+r^2*t+r*t^2) * hf
  have hz : (r)^10*(r+1)^10*(r^2+r+1)^1*(r^4+r+1)^3*(r^5+r^3+r^2+r+1)^1*(r^5+r^4+r^3+r+1)^1*(r^8+r^6+r^5+r^4+r^3+r+1)^1=0 := by
    linear_combination (norm := grind) (r^16+r^14+r^13+r^12+r^11+r^10+r^9+r^8+r^7+r^4)^2 * hf + ((r^4+r+1)*((r^16+r^14+r^13+r^12+r^11+r^10+r^9+r^8+r^7+r^4)*t+(r^24+r^15+r^12+r^10+r^9+r^7+r^6+r^5))+(r^4+r^2)*(r^16+r^14+r^13+r^12+r^11+r^10+r^9+r^8+r^7+r^4))*hv
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : (10:ℕ)≠0),pow_eq_zero_iff (by decide : (8:ℕ)≠0), pow_eq_zero_iff (by decide : (6:ℕ)≠0),pow_eq_zero_iff (by decide : (4:ℕ)≠0),pow_eq_zero_iff (by decide : (3:ℕ)≠0),pow_eq_zero_iff (by decide : (2:ℕ)≠0),pow_one,hr,hr1,false_or] at hz
  rcases hz with ((((h|h)|h)|h)|h)
  · exact Or.inl h
  · have he : t=r^2+1 := by
      linear_combination (norm := (clear * - r t; grind)) (r^2+r) * hf + ((r^2+r)*t^2+(r^2+r+1)*t+(r+1))*h
    rw [he] at hg
    exfalso
    have hz : (1:F)=0 := by
      linear_combination (norm := (clear * - r; grind)) (1)*hg+(r^10+r^9+r^4+r^3+1)*h
    exact one_ne_zero hz
  · have he : t=r^4+1 := by
      linear_combination (norm := (clear * - r t; grind)) (r^2+1) * hv + ((r^13+r^11+r^7+r^6+r^5+r+1)*t+(r^21+r^18+r^17+r^10+r^9+r^8+r+1))*h
    clear hv hg hf
    have hrp : r^12=r+1 := by
      linear_combination (norm := (clear * - r; grind)) (r^7+r^5+r^4+r^2+1)*h
    have htp : t^12=t+1 := by
      rw [← ht1, ← ht, ← pow_mul, Nat.mul_comm, pow_mul, hrp]
    rw [he] at htp
    exfalso
    have hz : (1:F)=0 := by
      linear_combination (norm := (clear * - r; grind)) (r^4+r)*htp+(r^47+r^45+r^41+r^40+r^39+r^37+r^36+r^35+r^34+r^33+r^31+r^30+r^29+r^27+r^26+r^25+r^24+r^23+r^20+r^17+r^16+r^15+r^13+r^11+r^7+r^6+r^5+r^2+1)*h
    exact one_ne_zero hz
  · have he : t=r^4+1 := by
      linear_combination (norm := (clear * - r t; grind)) (r^2) * hv + ((r^13+r^12+r^11+r^10+r^7+r^5+r^2+r+1)*t+(r^21+r^20+r^18+r^16+r^13+r^12+r^11+r^9+r^8+r^7+r^4+r^2+r+1))*h
    clear hv hg hf
    have hrp : (r+1)^12=r := by
      linear_combination (norm := (clear * - r; grind)) (r^7+r^6+r^4+r^3+1)*h
    have htp : (t+1)^12=t := by
      rw [← ht1, ← ht, ← pow_mul, Nat.mul_comm, pow_mul, hrp]
    rw [he] at htp
    exfalso
    have hz : (1:F)=0 := by
      linear_combination (norm := (clear * - r; grind)) (r^4+r)*htp+(r^47+r^46+r^43+r^42+r^41+r^36+r^35+r^33+r^31+r^28+r^24+r^22+r^21+r^20+r^19+r^18+r^16+r^15+r^12+r^11+r^10+r^5+r^4+r^3+1)*h
    exact one_ne_zero hz
  · have he : t=r^6+r^5+r^4+r^3+r+1 := by
      linear_combination (norm := (clear * - r t; grind)) (r^6+r^5+r^4+r^3+r^2+r) * hv + ((r^14+r^13+r^12+r^11+r^10+r^9+r^8+r^7+r^2+r+1)*t+(r^22+r^21+r^19+r^18+r^16+r^15+r^14+r^13+r^12+r^11+r^10+r^9+r^8+r^7+r^6+1))*h
    clear hv hg hf
    right; refine ⟨h, ?_⟩
    rw [he]; grind

set_option maxHeartbeats 3000000 in
private theorem filter11 (r t : F) (u : ℕ) (hr : r ≠ 0) (hr1 : r+1 ≠ 0)
    (ht : r^u=t) (ht1 : (r+1)^u=t+1)
    (hf : r^4*t^2+r^4*t+r^3+r^2*t+r*t^2+t^2=0)
    (hg : r^12+r^9+r^8*t^2+r^8*t+r^8+r^7*t^2+r^7*t+r^7+r^6*t^4+r^6*t^3+r^6*t^2+r^6+r^5*t^4+r^5*t^3+r^5*t+r^5+r^4*t^4+r^4*t+r^4+r^3*t^4+r^3*t^3+r^3*t^2+r^2*t^4+r^2*t^3+r*t^4+t^4=0) :
    r^2+r+1=0 := by
  have hv : (r^16+r^14+r^13+r^11+r^9+r^7+r^6+r^4)*t+(r^24+r^16+r^15+r^13+r^11+r^10+r^9+r^8+r^6+r^4)=0 := by
    linear_combination (norm := grind) (r^4+r+1)^3 * hg + (r^16+r^15+r^14*t^2+r^14+r^13*t^2+r^13+r^12*t^2+r^12+r^11*t^2+r^10*t^2+r^10*t+r^9*t^2+r^9*t+r^9+r^8*t+r^8+r^7*t^2+r^3*t+r*t^2+t^2) * hf
  have hz : (r)^8*(r+1)^8*(r^2+r+1)^6*(r^3+r+1)^2*(r^3+r^2+1)^2*(r^4+r+1)^3=0 := by
    linear_combination (norm := grind) (r^16+r^14+r^13+r^11+r^9+r^7+r^6+r^4)^2 * hf + ((r^4+r+1)*((r^16+r^14+r^13+r^11+r^9+r^7+r^6+r^4)*t+(r^24+r^16+r^15+r^13+r^11+r^10+r^9+r^8+r^6+r^4))+(r^4+r^2)*(r^16+r^14+r^13+r^11+r^9+r^7+r^6+r^4))*hv
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : (10:ℕ)≠0),pow_eq_zero_iff (by decide : (8:ℕ)≠0), pow_eq_zero_iff (by decide : (6:ℕ)≠0),pow_eq_zero_iff (by decide : (4:ℕ)≠0),pow_eq_zero_iff (by decide : (3:ℕ)≠0),pow_eq_zero_iff (by decide : (2:ℕ)≠0),pow_one,hr,hr1,false_or] at hz
  rcases hz with (((h|h)|h)|h)
  · exact h
  · clear hv hg
    have hrp : r^3=r+1 := by grind
    have htp : t^3=t+1 := by
      rw [← ht1, ← ht, ← pow_mul, Nat.mul_comm, pow_mul, hrp]
    clear ht ht1
    grind
  · clear hv hg
    have hrp : (r+1)^3=r := by grind
    have htp : (t+1)^3=t := by
      rw [← ht1, ← ht, ← pow_mul, Nat.mul_comm, pow_mul, hrp]
    clear ht ht1
    grind
  · have he : t=r^2+1 := by
      linear_combination (norm := (clear * - r t; grind)) (r^2+r) * hf + ((r^2+r)*t^2+(r^2+r+1)*t+(r+1))*h
    rw [he] at hg
    exfalso
    have hz : (1:F)=0 := by
      linear_combination (norm := (clear * - r; grind)) (r^2+r+1)*hg+(r^12+r^9+r^5+r^4)*h
    exact one_ne_zero hz

set_option maxHeartbeats 3000000 in
private theorem filter13 (r t : F) (u : ℕ) (hr : r ≠ 0) (hr1 : r+1 ≠ 0)
    (ht : r^u=t) (ht1 : (r+1)^u=t+1)
    (hf : r^4*t^2+r^4*t+r^3+r^2*t+r*t^2+t^2=0)
    (hg : r^12+r^9+r^8*t^2+r^8*t+r^8+r^7*t^2+r^7*t+r^7+r^6*t^4+r^6*t^3+r^6*t^2+r^5*t^4+r^5*t^3+r^5*t+r^5+r^4*t+r^4+r^3*t^4+r^3*t^3+r^3*t^2+r^2*t^3+r*t^4=0) :
    r^2+r+1=0 := by
  have hv : (r^14+r^13+r^12+r^11+r^10+r^9+r^7+r^4)*t+(r^24+r^18+r^16+r^15+r^8+r^7+r^6+r^4)=0 := by
    linear_combination (norm := grind) (r^4+r+1)^3 * hg + (r^16+r^15+r^14*t^2+r^14+r^13*t^2+r^13+r^12*t+r^11*t^2+r^11+r^10*t+r^10+r^9*t^2+r^8*t^2+r^7*t^2+r^6*t^2+r^6*t+r^5+r^3+r^2*t+r*t^2) * hf
  have hz : (r)^8*(r+1)^8*(r^4+r+1)^4*(r^20+r^17+r^16+r^12+r^10+r^8+r^4+r^3+r^2+r+1)^1=0 := by
    linear_combination (norm := grind) (r^14+r^13+r^12+r^11+r^10+r^9+r^7+r^4)^2 * hf + ((r^4+r+1)*((r^14+r^13+r^12+r^11+r^10+r^9+r^7+r^4)*t+(r^24+r^18+r^16+r^15+r^8+r^7+r^6+r^4))+(r^4+r^2)*(r^14+r^13+r^12+r^11+r^10+r^9+r^7+r^4))*hv
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : (10:ℕ)≠0),pow_eq_zero_iff (by decide : (8:ℕ)≠0), pow_eq_zero_iff (by decide : (6:ℕ)≠0),pow_eq_zero_iff (by decide : (4:ℕ)≠0),pow_eq_zero_iff (by decide : (3:ℕ)≠0),pow_eq_zero_iff (by decide : (2:ℕ)≠0),pow_one,hr,hr1,false_or] at hz
  rcases hz with (h|h)
  · have he : t=r^2+1 := by
      linear_combination (norm := (clear * - r t; grind)) (r^2+r) * hf + ((r^2+r)*t^2+(r^2+r+1)*t+(r+1))*h
    rw [he] at hg
    exfalso
    have hz : (1:F)=0 := by
      linear_combination (norm := (clear * - r; grind)) (1)*hg+(r^10+r^9+r^8+r^6+r^5+r^2+1)*h
    exact one_ne_zero hz
  · have he : t=r^18+r^17+r^14+r^13+r^11+r^10+r^7+r^5+r^4+r^3+r^2 := by
      linear_combination (norm := (clear * - r t; grind)) (r^16+r^10+r^9+r^8+r^6+r^5) * hv + ((r^10+r^9+r^8+r^6+r^5+r+1)*t+(r^20+r^17+r^16+r^14+r^13+r^9+r^8+r^6+r^2))*h
    clear hv hg hf
    have hh2 : (r*(r+1))^2 = r^4+r^2 := by
      grind
    have hh5 : (r*(r+1))^5 = r^10+r^9+r^6+r^5 := by
      rw [show (5:ℕ)=2*2+1 by decide, pow_add, pow_mul, hh2]
      linear_combination (norm := (clear * - r; grind)) (0)*h
    have hh11 : (r*(r+1))^11 = r^16+r^12+r^9+r^8+r^6+r^4+r^3+r^2+1 := by
      rw [show (11:ℕ)=5*2+1 by decide, pow_add, pow_mul, hh5]
      linear_combination (norm := (clear * - r; grind)) (r^2+r+1)*h
    have hh23 : (r*(r+1))^23 = r^12+r^9+r^6+r^3+1 := by
      rw [show (23:ℕ)=11*2+1 by decide, pow_add, pow_mul, hh11]
      linear_combination (norm := (clear * - r; grind)) (r^14+r^13+r^11+r^9+r^8+r^7+r^6+r^4+1)*h
    have hh46 : (r*(r+1))^46 = r^14+r^13+r^12+r^11+r^10+r^9+r^7+r^4 := by
      rw [show (46:ℕ)=23*2+0 by decide, pow_add, pow_mul, hh23]
      linear_combination (norm := (clear * - r; grind)) (r^4+r+1)*h
    have hh93 : (r*(r+1))^93 = 1 := by
      rw [show (93:ℕ)=46*2+1 by decide, pow_add, pow_mul, hh46]
      linear_combination (norm := (clear * - r; grind)) (r^10+r^9+r^8+r^6+r^5+r+1)*h
    have htp : (t*(t+1))^93=1 := by
      rw [← ht1, ← ht, ← mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hh93, one_pow]
    rw [he] at htp
    clear ht ht1
    have hU : ((r^18+r^17+r^14+r^13+r^11+r^10+r^7+r^5+r^4+r^3+r^2)*((r^18+r^17+r^14+r^13+r^11+r^10+r^7+r^5+r^4+r^3+r^2)+1))=r^8+r^4+1 := by
      linear_combination (norm := (clear * - r; grind)) (r^16+r^14+r^13+r^12+r^11+r^7+r^6+r^5+r^2+r+1)*h
    rw [hU] at htp
    have htp2 : (r^8+r^4+1)^2 = r^16+r^8+1 := by
      grind
    have htp5 : (r^8+r^4+1)^5 = r^16+r^14+r^13+r^12+r^11+r^10+r^9+r^7+r^6+r^5+r^3+r^2+1 := by
      rw [show (5:ℕ)=2*2+1 by decide, pow_add, pow_mul, htp2]
      linear_combination (norm := (clear * - r; grind)) (r^20+r^17+r^14+r^13+r^11+r^10+r^7+r^2)*h
    have htp11 : (r^8+r^4+1)^11 = r^18+r^17+r^16+r^14+r^13+r^12+r^11+r^8+r^7+r^4+1 := by
      rw [show (11:ℕ)=5*2+1 by decide, pow_add, pow_mul, htp5]
      linear_combination (norm := (clear * - r; grind)) (r^20+r^17+r^16+r^12+r^10+r^6+r^5+r^4)*h
    have htp23 : (r^8+r^4+1)^23 = r^18+r^17+r^16+r^12+r^9+r^5+r^4+r^3+r^2+r+1 := by
      rw [show (23:ℕ)=11*2+1 by decide, pow_add, pow_mul, htp11]
      linear_combination (norm := (clear * - r; grind)) (r^24+r^22+r^21+r^20+r^19+r^18+r^14+r^13+r^11+r^10+r^9+r^5+r^4+r)*h
    have htp46 : (r^8+r^4+1)^46 = r^18+r^17+r^16+r^12+r^10+r^5+r^4+r^2 := by
      rw [show (46:ℕ)=23*2+0 by decide, pow_add, pow_mul, htp23]
      linear_combination (norm := (clear * - r; grind)) (r^16+r^14+r^13+r^11+r^9+r^7+r^6+r+1)*h
    have htp93 : (r^8+r^4+1)^93 = r^16+r^14+r^13+r^12+r^11+r^8+r^7+r^3+r^2+r := by
      rw [show (93:ℕ)=46*2+1 by decide, pow_add, pow_mul, htp46]
      linear_combination (norm := (clear * - r; grind)) (r^24+r^22+r^21+r^20+r^19+r^18+r^16+r^10+r^7+r^6+r^5+r)*h
    rw [htp93] at htp
    exfalso
    have hz : (1:F)=0 := by
      linear_combination (norm := (clear * - r; grind)) (r^12+r^9+r^6+r^4+r^3+r+1)*htp+(r^8+r^6+r^5+r^3)*h
    exact one_ne_zero hz

set_option maxHeartbeats 3000000 in
private theorem separate (hred : ∀ y : S, y^2=0 → y=0) (x : S)
    (h : ∀ {F : Type} [Field F] [CharP F 2], ∀ φ : S →+* F, φ x=0) :
    x=0 := by
  have hx : x ∈ (⊥ : Ideal S).radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    intro I hI
    have : I.IsPrime := hI.2
    let φ := (algebraMap (S ⧸ I) (FractionRing (S ⧸ I))).comp (Ideal.Quotient.mk I)
    have : CharP (FractionRing (S ⧸ I)) 2 :=
      (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr
        (by rw [← map_natCast φ, CharP.cast_eq_zero S 2,map_zero])
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective (S ⧸ I) (FractionRing (S ⧸ I))
    rw [map_zero]
    exact h φ
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hx
  rw [Ideal.mem_bot] at hn
  clear h hx
  induction n with
  | zero => rw [pow_zero] at hn; exact (subsingleton_of_zero_eq_one hn.symm).elim _ _
  | succ n ih =>
    rcases n with _|n
    · simpa using hn
    apply ih;apply hred
    rw [← pow_mul,show (n+1)*2=n+2+n by omega,pow_add,hn,zero_mul]

set_option maxHeartbeats 3000000 in
private theorem orderSeventeen (a : F) (ha : a+1≠0) (h17 : a^17=(a+1)^17)
    (n : ℕ) (he : a^n=(a+1)^n) : 17 ∣ n := by
  have ho : orderOf (a/(a+1))=17 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_ ?_
    · rw [div_pow,h17,div_self (pow_ne_zero _ ha)]
    · intro p hp hp'
      obtain rfl := (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hp' |>.resolve_left hp.ne_one
      rw [show 17/17 = 1 by decide,pow_one, Ne, div_eq_one_iff_eq ha]
      simp
  rw [← ho,orderOf_dvd_iff_pow_eq_one,div_pow,he,div_self (pow_ne_zero _ ha)]

set_option maxHeartbeats 3000000 in
private theorem orderJ (r : F) (h : r^8+r^6+r^5+r^4+r^3+r+1=0)
    (u : ℕ) (hu : r^u=r^8) : u%85=8 := by
  have ho : orderOf r=85 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_ ?_
    · have h17 : r^17=r^2+r := by clear hu; grind
      rw [show 85=17*5 by decide,pow_mul,h17]
      clear hu
      grind
    · intro p hp hp'
      have hp'' : p ∣ 5*17 := hp'
      rcases hp.dvd_mul.mp hp'' with h'|h'
      · have he := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h' |>.resolve_left hp.ne_one
        rw [he, show 85/5=17 by decide]
        clear hu
        grind
      · have he := (Nat.dvd_prime (by decide : Nat.Prime 17)).mp h' |>.resolve_left hp.ne_one
        rw [he, show 85/17=5 by decide]
        clear hu
        grind
  have ht : IsOfFinOrder r := isOfFinOrder_iff_pow_eq_one.mpr ⟨85,by decide,by rw [← ho,pow_orderOf_eq_one]⟩
  have hv := ht.pow_inj_mod.mp hu
  rwa [ho,show 8%85=8 by decide] at hv

set_option maxHeartbeats 3000000 in
private theorem residues (π : R →+* S) (hker : ∀ x, π x = 0 → (2:R) ∣ x)
    (hcan : ∀ x : R, 8*x=0 → π x=0)
    (hred : ∀ y : S, y^2=0 → y=0) (hsurj : Function.Surjective π)
    (a : R) (ha : IsUnit a) (hb : IsUnit (a+1)) (k d : ℕ) (hk : k=2*d+3)
    (hn : π a^(k-2) = (π a+1)^(k-2))
    (he : 4*(a^k+(a+1)^k - k*(a^(k-1)+(a+1)^(k-1)) +
       6*(k.choose 2 : R)*(a^(k-2)+(a+1)^(k-2)))=0)
    (u : ℕ) (ho : Odd u) (c : R)
    (he' : a^(2*u)+(a+1)^(2*u)-1 - 2*u*(a^(2*u-1)+(a+1)^(2*u-1)-1)
      + 6*u*(2*u-1)*(a^(2*u-2)+(a+1)^(2*u-2)-1) + 8*c=0)
    (φ : S →+* F) :
    φ (π a)^2+φ (π a)+1=0 ∨
      (φ (π a)^8+φ (π a)^6+φ (π a)^5+φ (π a)^4+φ (π a)^3+φ (π a)+1=0 ∧
       k%4=1 ∧ 17 ∣ k-2 ∧ u%4=3 ∧ u%85=8) := by
  let f := φ.comp π
  have h0 : f a≠0 := (ha.map f).ne_zero
  have h1 : f a+1≠0 := by rw [← map_one f, ← map_add];exact (hb.map f).ne_zero
  have h2 : (2:F)=0 := by grind
  have h4 : (4:F)=0 := by grind
  have huo : u%4=1 ∨ u%4=3 := by obtain ⟨l,hl⟩ := ho;omega
  rcases show k%4=1 ∨ k%4=3 by omega with hk'|hk' <;> rcases huo with hu|hu
  · have hk4 : ∃ b : R, (k:R)=1+2*0+4*b := by
      refine ⟨((k/4 : ℕ) : R),?_⟩
      have h := congrArg (Nat.cast (R := R)) (show k=1+2*0+4*(k/4) by omega)
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using h
    obtain ⟨r,w,hr⟩ := oddApprox π hker hcan hsurj a ha hb k d hk 0 hk4 hn he
    obtain ⟨ht,hv⟩ := evenApprox π hker hred a ha hb u ho c he' r _ w hr
    have hu' := congrArg (Nat.cast (R := R)) (show u=1+4*(u/4) by omega)
    push_cast at hu'
    rw [hu'] at hv
    let t := r^u
    have hf : 4*(r^4*t^2+r^4*t+r^3+r^2*t+r*t^2+t^2)^2+8*(r^12+r^9+r^8*t^2+r^8*t+r^8+r^7*t^2+r^7*t+r^7+r^6*t^4+r^6*t^3+r^6*t^2+r^5*t^4+r^5*t^3+r^5*t+r^5+r^4*t+r^3*t^4+r^3*t^3+r^3*t^2+r^2*t^3+r*t^4+t^4)=0 := by
      linear_combination (norm := (clear * - r u t; grind)) hv
    obtain ⟨hf',hg'⟩ := splitApprox π hker hcan hred _ _ hf
    have Hf := congrArg φ hf'
    have Hg := congrArg φ hg'
    have Ht := congrArg φ ht
    simp only [map_pow,map_add,map_one,map_zero,map_mul] at Hf Hg Ht
    have hfr : f a=(f r)^2 := by rw [hr];simp only [map_add,map_mul,map_pow,map_ofNat,h2,h4,zero_mul,add_zero]
    have hfr0 : f r≠0 := fun h => h0 (by rw [hfr,h];simp)
    have hfr1 : f r+1≠0 := fun h => h1 (by rw [hfr];linear_combination (norm := grind) (f r+1)*h)
    have hs := filter01 (f r) (f t) u hfr0 hfr1 (map_pow f _ _).symm (by simpa only [t,RingHom.comp_apply,f,map_pow] using Ht) Hf Hg
    left;change (f a)^2+f a+1=0;rw [hfr];clear * - r f hs;grind
  · have hk4 : ∃ b : R, (k:R)=1+2*0+4*b := by
      refine ⟨((k/4 : ℕ) : R),?_⟩
      have h := congrArg (Nat.cast (R := R)) (show k=1+2*0+4*(k/4) by omega)
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using h
    obtain ⟨r,w,hr⟩ := oddApprox π hker hcan hsurj a ha hb k d hk 0 hk4 hn he
    obtain ⟨ht,hv⟩ := evenApprox π hker hred a ha hb u ho c he' r _ w hr
    have hu' := congrArg (Nat.cast (R := R)) (show u=3+4*(u/4) by omega)
    push_cast at hu'
    rw [hu'] at hv
    let t := r^u
    have hf : 4*(r^4*t^2+r^4*t+r^3+r^2*t+r*t^2+t^2)^2+8*(r^12+r^9+r^8*t^2+r^8*t+r^8+r^7*t^2+r^7*t+r^7+r^6*t^4+r^6*t^3+r^6*t^2+r^6+r^5*t^4+r^5*t^3+r^5*t+r^5+r^4*t^4+r^4*t+r^3*t^4+r^3*t^3+r^3*t^2+r^2*t^4+r^2*t^3+r*t^4)=0 := by
      linear_combination (norm := (clear * - r u t; grind)) hv
    obtain ⟨hf',hg'⟩ := splitApprox π hker hcan hred _ _ hf
    have Hf := congrArg φ hf'
    have Hg := congrArg φ hg'
    have Ht := congrArg φ ht
    simp only [map_pow,map_add,map_one,map_zero,map_mul] at Hf Hg Ht
    have hfr : f a=(f r)^2 := by rw [hr];simp only [map_add,map_mul,map_pow,map_ofNat,h2,h4,zero_mul,add_zero]
    have hfr0 : f r≠0 := fun h => h0 (by rw [hfr,h];simp)
    have hfr1 : f r+1≠0 := fun h => h1 (by rw [hfr];linear_combination (norm := grind) (f r+1)*h)
    have hs := filter03 (f r) (f t) u hfr0 hfr1 (map_pow f _ _).symm (by simpa only [t,RingHom.comp_apply,f,map_pow] using Ht) Hf Hg
    rcases hs with hs|⟨hj,hp⟩
    · left;change (f a)^2+f a+1=0;rw [hfr];clear * - r f hs;grind
    right
    have h17 : (f r)^17=(f r+1)^17 := by clear * - r f hj; grind
    have h17' : (f a)^17=(f a+1)^17 := by
      rw [hfr,show f r^2+1=(f r+1)^2 by grind,← pow_mul, ← pow_mul,Nat.mul_comm,pow_mul,pow_mul,h17]
    have hne : f a^(k-2)=(f a+1)^(k-2) := by simpa only [map_pow,map_add,map_one,RingHom.comp_apply,f] using congrArg φ hn
    refine ⟨?_,hk',orderSeventeen _ h1 h17' _ hne,hu,orderJ _ hj u ((map_pow f r u).symm.trans hp)⟩
    change (f a)^8+(f a)^6+(f a)^5+(f a)^4+(f a)^3+f a+1=0
    rw [hfr];clear * - r f hj;grind
  · have hk4 : ∃ b : R, (k:R)=1+2*1+4*b := by
      refine ⟨((k/4 : ℕ) : R),?_⟩
      have h := congrArg (Nat.cast (R := R)) (show k=1+2*1+4*(k/4) by omega)
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using h
    obtain ⟨r,w,hr⟩ := oddApprox π hker hcan hsurj a ha hb k d hk 1 hk4 hn he
    obtain ⟨ht,hv⟩ := evenApprox π hker hred a ha hb u ho c he' r _ w hr
    have hu' := congrArg (Nat.cast (R := R)) (show u=1+4*(u/4) by omega)
    push_cast at hu'
    rw [hu'] at hv
    let t := r^u
    have hf : 4*(r^4*t^2+r^4*t+r^3+r^2*t+r*t^2+t^2)^2+8*(r^12+r^9+r^8*t^2+r^8*t+r^8+r^7*t^2+r^7*t+r^7+r^6*t^4+r^6*t^3+r^6*t^2+r^6+r^5*t^4+r^5*t^3+r^5*t+r^5+r^4*t^4+r^4*t+r^4+r^3*t^4+r^3*t^3+r^3*t^2+r^2*t^4+r^2*t^3+r*t^4+t^4)=0 := by
      linear_combination (norm := (clear * - r u t; grind)) hv
    obtain ⟨hf',hg'⟩ := splitApprox π hker hcan hred _ _ hf
    have Hf := congrArg φ hf'
    have Hg := congrArg φ hg'
    have Ht := congrArg φ ht
    simp only [map_pow,map_add,map_one,map_zero,map_mul] at Hf Hg Ht
    have hfr : f a=(f r)^2 := by rw [hr];simp only [map_add,map_mul,map_pow,map_ofNat,h2,h4,zero_mul,add_zero]
    have hfr0 : f r≠0 := fun h => h0 (by rw [hfr,h];simp)
    have hfr1 : f r+1≠0 := fun h => h1 (by rw [hfr];linear_combination (norm := grind) (f r+1)*h)
    have hs := filter11 (f r) (f t) u hfr0 hfr1 (map_pow f _ _).symm (by simpa only [t,RingHom.comp_apply,f,map_pow] using Ht) Hf Hg
    left;change (f a)^2+f a+1=0;rw [hfr];clear * - r f hs;grind
  · have hk4 : ∃ b : R, (k:R)=1+2*1+4*b := by
      refine ⟨((k/4 : ℕ) : R),?_⟩
      have h := congrArg (Nat.cast (R := R)) (show k=1+2*1+4*(k/4) by omega)
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using h
    obtain ⟨r,w,hr⟩ := oddApprox π hker hcan hsurj a ha hb k d hk 1 hk4 hn he
    obtain ⟨ht,hv⟩ := evenApprox π hker hred a ha hb u ho c he' r _ w hr
    have hu' := congrArg (Nat.cast (R := R)) (show u=3+4*(u/4) by omega)
    push_cast at hu'
    rw [hu'] at hv
    let t := r^u
    have hf : 4*(r^4*t^2+r^4*t+r^3+r^2*t+r*t^2+t^2)^2+8*(r^12+r^9+r^8*t^2+r^8*t+r^8+r^7*t^2+r^7*t+r^7+r^6*t^4+r^6*t^3+r^6*t^2+r^5*t^4+r^5*t^3+r^5*t+r^5+r^4*t+r^4+r^3*t^4+r^3*t^3+r^3*t^2+r^2*t^3+r*t^4)=0 := by
      linear_combination (norm := (clear * - r u t; grind)) hv
    obtain ⟨hf',hg'⟩ := splitApprox π hker hcan hred _ _ hf
    have Hf := congrArg φ hf'
    have Hg := congrArg φ hg'
    have Ht := congrArg φ ht
    simp only [map_pow,map_add,map_one,map_zero,map_mul] at Hf Hg Ht
    have hfr : f a=(f r)^2 := by rw [hr];simp only [map_add,map_mul,map_pow,map_ofNat,h2,h4,zero_mul,add_zero]
    have hfr0 : f r≠0 := fun h => h0 (by rw [hfr,h];simp)
    have hfr1 : f r+1≠0 := fun h => h1 (by rw [hfr];linear_combination (norm := grind) (f r+1)*h)
    have hs := filter13 (f r) (f t) u hfr0 hfr1 (map_pow f _ _).symm (by simpa only [t,RingHom.comp_apply,f,map_pow] using Ht) Hf Hg
    left;change (f a)^2+f a+1=0;rw [hfr];clear * - r f hs;grind
set_option maxHeartbeats 3000000 in
private def J (x : R) := x^8+x^6+x^5+x^4+x^3+x+1
set_option maxHeartbeats 3000000 in
private def D (x : R) (n : ℕ) := x^n - n*x^(n-1) + 3*n*(n-1)*x^(n-2)
set_option maxHeartbeats 3000000 in
private def E (x : R) (n : ℕ) := D x n + D (x+1) n - D 1 n + 8*(x^(n-4)+(x+1)^(n-4)-1)
set_option maxHeartbeats 3000000 in
private theorem JNewton (f : R → R) (a : R)
    (h : (2:R) ∣ J a)
    (hp : ∀ x, ∃ v, f x = J x + 2*v)
    (ht : ∀ x v, ∃ w, f (x+2*v) = f x + 2*v*(x^4+x^2+1) + 4*v*w)
    (ht' : ∀ x v, ∃ w, f (x+4*v) = f x + 4*v*(x^4+x^2+1) + 8*v*w)
    (ht'' : ∀ x v, f (x+8*v) = f x + 8*v*(x^4+x^2+1)) :
    ∃ x z, a=x+2*z ∧ f x=0 := by
  have hh : ∀ x, (2:R) ∣ f x → ∃ k, (x^4+x)*(x^4+x^2+1) = 1 + 2*k := by
    rintro x ⟨v,hv⟩
    obtain ⟨w,hw⟩ := hp x
    unfold J at hw
    refine ⟨v-w-1,?_⟩
    linear_combination hv-hw
  obtain ⟨y,b,t,hy,hb⟩ : ∃ y b t, a=y+2*t ∧ f y=4*b := by
    obtain ⟨b,hb⟩ := h
    obtain ⟨c,hc⟩ := hp a
    have ha : f a=2*(b+c) := by rw [hc,hb];ring
    obtain ⟨k,hk⟩ := hh a ⟨_,ha⟩
    obtain ⟨w,hw⟩ := ht a (-(b+c)*(a^4+a))
    refine ⟨a+2*(-(b+c)*(a^4+a)), -(b+c)*(k+(a^4+a)*w), (b+c)*(a^4+a), ?_, ?_⟩
    · ring
    · linear_combination hw+ha-2*(b+c)*hk
  obtain ⟨u,g,s,hu,hg⟩ : ∃ u g s, y=u+4*s ∧ f u=8*g := by
    obtain ⟨l,hl⟩ := hh y ⟨2*b,by rw [hb];ring⟩
    obtain ⟨e,he⟩ := ht' y (-b*(y^4+y))
    refine ⟨y+4*(-b*(y^4+y)), -b*(l+(y^4+y)*e), b*(y^4+y), by ring, ?_⟩
    linear_combination he+hb-4*b*hl
  obtain ⟨m,hm⟩ := hh u ⟨4*g,by rw [hg];ring⟩
  refine ⟨u+8*(-g*(u^4+u)), t+2*s+4*g*(u^4+u), ?_, ?_⟩
  · rw [hy,hu];ring
  · rw [ht'',hg]
    linear_combination (norm := (clear * - u m g; grind)) -8*g*hm

set_option maxHeartbeats 3000000 in
private theorem smallTaylor (x z : R) (n : ℕ) : ∃ w,
    (x+2*z)^n=x^n+2*z*((n:R)*x^(n-1)+2*w) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w*x+z*((n:R)*x^(n-1)+2*w),?_⟩
    rw [pow_succ,pow_succ x,hw,Nat.succ_sub_one,Nat.cast_succ]
    by_cases hn : n=0
    · subst n;norm_num;ring
    have hh : x^(n-1)*x=x^n := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    linear_combination 2*z*n * hh

set_option maxHeartbeats 3000000 in
private theorem closeEven (x z : R) (n : ℕ) (hn : Even n) (hz : 4*z=0) : E (x+2*z) n=E x n := by
  have hp (y : R) : D (y+2*z) n = D y n := by
    obtain ⟨a,ha⟩ := smallTaylor y z n
    obtain ⟨b,hb⟩ := smallTaylor y z (n-1)
    obtain ⟨c,hc⟩ := smallTaylor y z (n-2)
    unfold D
    rw [ha,hb,hc]
    obtain ⟨k,hk⟩ := hn
    have hn' : (n:R) = 2*k := by rw [hk,Nat.cast_add];ring
    rw [hn']
    clear * - hz y k n a b c;grind
  unfold E
  rw [hp,add_right_comm x (2*z),hp]
  obtain ⟨a,ha⟩ := smallTaylor x z (n-4)
  obtain ⟨b,hb⟩ := smallTaylor (x+1) z (n-4)
  rw [ha,hb]
  clear * - x z n a b;grind

set_option maxHeartbeats 3000000 in
private theorem closeOdd (x z : R) (n : ℕ) (hn : Odd n)
    (hd : 2*(D (x+2*z) n + D (x+2*z+1) n)=0)
    (hx : 2*(D x n + D (x+1) n)=0)
    (hi : IsUnit ((x+2*z)^(n-1)+(x+2*z+1)^(n-1))) : 4*z=0 := by
  have hp (y : R) : ∃ w, D (y+2*z) n=D y n + 2*z*(y^(n-1)+2*w) := by
    obtain ⟨a,ha⟩ := smallTaylor y z n
    obtain ⟨b,hb⟩ := smallTaylor y z (n-1)
    obtain ⟨c,hc⟩ := smallTaylor y z (n-2)
    obtain ⟨k,hk⟩ := hn
    have hn' : (n:R) = 2*k+1 := by rw [hk];push_cast;ring
    have hn'' : ((n-1:ℕ):R)=2*k := by rw [hk,Nat.add_sub_cancel];push_cast;ring
    refine ⟨k*y^(n-1)+a-n*(k*y^(n-1-1)+b)+3*n*k*((↑(n-2:ℕ):R)*y^(n-2-1)+2*c),?_⟩
    unfold D;rw [ha,hb,hc,hn'',hn'];ring
  rw [add_right_comm x (2*z)] at hd
  obtain ⟨v,hv⟩ := hp x
  obtain ⟨w,hw⟩ := hp (x+1)
  have hh : 4*z*(x^(n-1)+(x+1)^(n-1)+2*(v+w))=0 := by
    rw [hv,hw] at hd
    linear_combination hd-hx
  obtain ⟨j,hj⟩ := smallTaylor x z (n-1)
  obtain ⟨k,hk⟩ := smallTaylor (x+1) z (n-1)
  rw [add_right_comm x (2*z),hj,hk] at hi
  have hz8 : 8*z=0 := by
    apply hi.mul_right_cancel
    rw [zero_mul]
    linear_combination (norm := (clear * - x z n v w j k; grind)) 2*hh
  apply hi.mul_right_cancel;rw [zero_mul]
  linear_combination hh+(z*((↑(n-1:ℕ):R)*x^(n-1-1)+2*j+((↑(n-1:ℕ):R)*(x+1)^(n-1-1)+2*k))-(v+w))*hz8
set_option maxHeartbeats 3000000 in
private theorem Dform (x : R) (n : ℕ) (h : n≥2) :
    D x n=x^(n-2)*(x^2-n*x+3*n*(n-1)) := by
  unfold D
  rw [mul_add,mul_sub (x^(n-2)),← pow_add, Nat.sub_add_cancel h,mul_left_comm _ (n:R),← pow_succ,
    show n-2+1=n-1 by omega];ring

set_option maxHeartbeats 3000000 in
private theorem Eform (x : R) (n : ℕ) (h : n≥4) :
    E x n=x^(n-4)*(x^4-n*x^3+3*n*(n-1)*x^2+8) +
      (x+1)^(n-4)*((x+1)^4-n*(x+1)^3+3*n*(n-1)*(x+1)^2+8) -
      (1-n+3*n*(n-1)+8) := by
  unfold E
  rw [Dform _ _ (by omega),Dform _ _ (by omega),Dform _ _ (by omega),
    show n-2=n-4+2 by omega,pow_add,pow_add,one_pow]
  ring

set_option maxHeartbeats 3000000 in
private theorem Dreduce (x : R) (k j : ℕ) (hj : j≥2) (h : k%136=j)
    (hc : x^136=(x+1)^136)
    (hd : 2*(x^(j-2)*(x^2-j*x+3*j*(j-1))+
      (x+1)^(j-2)*((x+1)^2-j*(x+1)+3*j*(j-1)))=0) :
    2*(D x k + D (x+1) k)=0 := by
  have hk : k=j+136*(k/136) := by omega
  have hk' := congrArg (Nat.cast (R := R)) hk
  push_cast at hk'
  rw [Dform _ _ (by omega),Dform _ _ (by omega),
    show k-2=j-2+136*(k/136) by omega,pow_add,pow_add,pow_mul x,pow_mul (x+1),hc,hk']
  linear_combination (norm := grind) ((x+1)^136)^(k/136)*hd

set_option maxHeartbeats 3000000 in
private theorem Ereduce (x : R) (l : ℕ) (hl : l%680=526)
    (hx : x^680=1) (hb : (x+1)^680=1) :
    E x l=x^522*(x^4-l*x^3+3*l*(l-1)*x^2+8) +
      (x+1)^522*((x+1)^4-l*(x+1)^3+3*l*(l-1)*(x+1)^2+8) -
      (1-l+3*l*(l-1)+8) := by
  rw [Eform _ _ (by omega), show l-4=522+680*(l/680) by omega,pow_add,pow_add,pow_mul x,pow_mul (x+1),hx,hb,one_pow,mul_one,mul_one]

set_option maxHeartbeats 3000000 in
private theorem sixteenRes (l : ℕ) (hl : l%680=526) : (l:R)=14 ∨ (l:R)=6 := by
  rcases show l%16=14 ∨ l%16=6 by omega with h|h
  · left
    have h' := congrArg (Nat.cast (R := R)) (show l=14+16*(l/16) by omega)
    push_cast at h'
    rw [h'];grind
  · right
    have h' := congrArg (Nat.cast (R := R)) (show l=6+16*(l/16) by omega)
    push_cast at h'
    rw [h'];grind
set_option maxHeartbeats 3000000 in
private theorem noJ53 (a : R) (k l : ℕ) (h : (2:R) ∣ J a)
    (hk : k%136=53) (hodd : Odd k) (hl : l%680=526) (hl' : Even l)
    (hi : IsUnit (a^(k-1)+(a+1)^(k-1)))
    (hd : 2*(D a k + D (a+1) k)=0) (he : E a l=0) : False := by
  obtain ⟨x,z,hx,hh⟩ : ∃ x z : R, a=x+2*z ∧ x^8+4*x^7+5*x^6+7*x^5+7*x^4+7*x^3+4*x^2+5*x+5=0 := by
    refine JNewton (fun x => x^8+4*x^7+5*x^6+7*x^5+7*x^4+7*x^3+4*x^2+5*x+5) a h ?_ ?_ ?_ ?_
    · intro x
      refine ⟨2*x^7+2*x^6+3*x^5+3*x^4+3*x^3+2*x^2+2*x+2,?_⟩
      unfold J;ring
    · intro x v
      refine ⟨2*v^2-v*x^4+2*v*x^3+2*v*x^2+v*x+2*x^6-x^5+x^4+2*x^3+2*x^2+2,?_⟩
      clear * - x v;grind
    · intro x v
      refine ⟨x^5+x^4,?_⟩
      clear * - x v;grind
    · intro x v
      clear * - x v;grind
  have x8 : (x)^8= -4*x^7-5*x^6-7*x^5-7*x^4-7*x^3-4*x^2-5*x-5 := by
    linear_combination (norm := (clear * - x; grind)) (1)*hh
  have x17 : (x)^17=2*x^6+2*x^5+4*x^4+2*x^3-x^2+3*x+2 := by
    rw [show (17:ℕ)=8*2+1 by decide,pow_add,pow_mul,x8]
    linear_combination (norm := (clear * - x; grind)) (8*x^6+x^5+2*x^4-6*x^3+7*x^2+8*x+6)*hh
  have x51 : (x)^51=3*x^6+3*x^5+x^4+x^3+6*x^2-6*x+4 := by
    rw [show (51:ℕ)=17*3+0 by decide,pow_add,pow_mul,x17]
    linear_combination (norm := (clear * - x; grind)) (8*x^10+8*x^9+4*x^6+4*x^5-4*x^3+6*x^2-2*x+4)*hh
  have x85 : (x)^85=4*x^7+6*x^6+2*x^5+2*x^4+6*x^3+8*x-7 := by
    rw [show (85:ℕ)=17*5+0 by decide,pow_add,pow_mul,x17]
    linear_combination (norm := (clear * - x; grind)) (8*x^10+8*x^9+8*x^8-6*x^6-6*x^5+6*x^4+6*x^3+7*x^2-3*x-5)*hh
  have x680 : (x)^680=1 := by
    rw [show (680:ℕ)=85*8+0 by decide,pow_add,pow_mul,x85]
    linear_combination (norm := (clear * - x; grind)) (0)*hh
  have x136 : (x)^136=8*x^7-5*x^6+7*x^5+x^4+5*x^3+8*x^2+8*x+4 := by
    rw [show (136:ℕ)=17*8+0 by decide,pow_add,pow_mul,x17]
    linear_combination (norm := (clear * - x; grind)) (x^8+4*x^7+7*x^6+x^5-4*x^4-x^3-4*x^2-4*x-4)*hh
  have x510 : (x)^510=8*x^7+4*x^6-4*x^5-4*x^4+4*x^3+4*x^2-4*x+1 := by
    rw [show (510:ℕ)=85*6+0 by decide,pow_add,pow_mul,x85]
    linear_combination (norm := (clear * - x; grind)) (-4*x^4+8*x^3+8*x^2+4*x)*hh
  have x522 : (x)^522=7*x^7-2*x^6+x^5+6*x^4-5*x^3-7*x-2 := by
    rw [show (522:ℕ)=510*1+12 by decide,pow_add,pow_mul,x510]
    linear_combination (norm := (clear * - x; grind)) (8*x^11+4*x^10+4*x^9-4*x^7+4*x^6+8*x^5+5*x^4+8*x^3+7*x^2+x-6)*hh
  have b8 : (x+1)^8=4*x^7+7*x^6+x^5-x^4+x^3+8*x^2+3*x-4 := by
    linear_combination (norm := (clear * - x; grind)) (1)*hh
  have b17 : (x+1)^17=4*x^7+2*x^6+2*x^5+6*x^3-7*x^2+7*x+2 := by
    rw [show (17:ℕ)=8*2+1 by decide,pow_add,pow_mul,b8]
    linear_combination (norm := (clear * - x; grind)) (8*x^6+x^5+3*x^4+8*x^3-7*x^2+7*x+6)*hh
  have b51 : (x+1)^51=8*x^7-3*x^6-5*x^5+3*x^4-7*x^3+6*x^2-6*x-4 := by
    rw [show (51:ℕ)=17*3+0 by decide,pow_add,pow_mul,b17]
    linear_combination (norm := (clear * - x; grind)) (8*x^10+8*x^9-4*x^6+4*x^5+6*x^2+6*x-4)*hh
  have b85 : (x+1)^85=6*x^7+8*x^6+2*x^5+8*x^4+2*x^3+6*x^2-6*x-5 := by
    rw [show (85:ℕ)=17*5+0 by decide,pow_add,pow_mul,b17]
    linear_combination (norm := (clear * - x; grind)) (8*x^10+8*x^9+8*x^8+4*x^7-6*x^6-2*x^5+6*x^4-2*x^3+x^2-3*x+1)*hh
  have b680 : (x+1)^680=1 := by
    rw [show (680:ℕ)=85*8+0 by decide,pow_add,pow_mul,b85]
    linear_combination (norm := (clear * - x; grind)) (0)*hh
  have b136 : (x+1)^136=8*x^7-5*x^6+7*x^5+x^4+5*x^3+8*x^2+8*x+4 := by
    rw [show (136:ℕ)=17*8+0 by decide,pow_add,pow_mul,b17]
    linear_combination (norm := (clear * - x; grind)) (x^8+4*x^7+7*x^6+x^5-4*x^4-x^3-4*x^2-4*x-4)*hh
  have b510 : (x+1)^510=8*x^6-4*x^5+4*x^4-4*x+5 := by
    rw [show (510:ℕ)=85*6+0 by decide,pow_add,pow_mul,b85]
    linear_combination (norm := (clear * - x; grind)) (-4*x^6-4*x^4-4*x^3+4*x^2+4*x+4)*hh
  have b522 : (x+1)^522=5*x^7-x^6-4*x^5+2*x^4+2*x^3+4*x^2+4*x-6 := by
    rw [show (522:ℕ)=510*1+12 by decide,pow_add,pow_mul,b510]
    linear_combination (norm := (clear * - x; grind)) (8*x^10-4*x^9-4*x^8+4*x^7+8*x^6-4*x^5+5*x^4+4*x^3-3*x^2+5*x-1)*hh
  have hc : x^136=(x+1)^136 := by rw [x136,b136]
  have hd' : 2*(D x k + D (x+1) k)=0 := by
    refine Dreduce x k 53 (by decide) hk hc ?_
    rw [show 53-2 = 51 by decide,x51,b51]
    push_cast
    linear_combination (norm := (clear * - x; grind)) (0)*hh
  rw [hx] at hd hi he
  have hz := closeOdd x z k hodd hd hd' hi
  rw [closeEven x z l hl' hz,Ereduce x l hl x680 b680,x522,b522] at he
  rcases sixteenRes (R:=R) l hl with hlr|hlr
  · rw [hlr] at he
    have h8 : (8:R)=0 := by
      linear_combination (norm := (clear * - x; grind)) (x^2+x)*he + (4*x^5-5*x^4+7*x+8)*hh
    exact (by change (↑(8:ℕ):R)≠0;rw [Ne,CharP.cast_eq_zero_iff R 16];decide : (8:R)≠0) h8
  · rw [hlr] at he
    have h8 : (8:R)=0 := by
      linear_combination (norm := (clear * - x; grind)) (x^6+x^5+x^4+x^3+1)*he + (4*x^9-5*x^8+4*x^7-5*x^6+7*x^5-5*x^3-x^2+x+7)*hh
    exact (by change (↑(8:ℕ):R)≠0;rw [Ne,CharP.cast_eq_zero_iff R 16];decide : (8:R)≠0) h8

set_option maxHeartbeats 3000000 in
private theorem noJ121 (a : R) (k l : ℕ) (h : (2:R) ∣ J a)
    (hk : k%136=121) (hodd : Odd k) (hl : l%680=526) (hl' : Even l)
    (hi : IsUnit (a^(k-1)+(a+1)^(k-1)))
    (hd : 2*(D a k + D (a+1) k)=0) (he : E a l=0) : False := by
  obtain ⟨x,z,hx,hh⟩ : ∃ x z : R, a=x+2*z ∧ x^8+4*x^7+5*x^6+7*x^5+3*x^4+7*x^3+5*x+1=0 := by
    refine JNewton (fun x => x^8+4*x^7+5*x^6+7*x^5+3*x^4+7*x^3+5*x+1) a h ?_ ?_ ?_ ?_
    · intro x
      refine ⟨2*x^7+2*x^6+3*x^5+x^4+3*x^3+2*x,?_⟩
      unfold J;ring
    · intro x v
      refine ⟨2*v^2-v*x^4+2*v*x^3+2*v*x^2+v*x+2*x^6-x^5+x^4+2*x^3+2*x^2+2,?_⟩
      clear * - x v;grind
    · intro x v
      refine ⟨x^5+x^4,?_⟩
      clear * - x v;grind
    · intro x v
      clear * - x v;grind
  have x8 : (x)^8= -4*x^7-5*x^6-7*x^5-3*x^4-7*x^3-5*x-1 := by
    linear_combination (norm := (clear * - x; grind)) (1)*hh
  have x17 : (x)^17=2*x^6-6*x^5-4*x^4-6*x^3+7*x^2+7*x+2 := by
    rw [show (17:ℕ)=8*2+1 by decide,pow_add,pow_mul,x8]
    linear_combination (norm := (clear * - x; grind)) (8*x^6+x^5+2*x^4+2*x^3-x^2+4*x-2)*hh
  have x119 : (x)^119=8*x^7+x^4+6*x^3+5*x^2+4*x+2 := by
    rw [show (119:ℕ)=17*7+0 by decide,pow_add,pow_mul,x17]
    linear_combination (norm := (clear * - x; grind)) (8*x^18+8*x^17+4*x^14+4*x^13+8*x^12-4*x^11-6*x^10+2*x^9+8*x^7+x^6-3*x^5+7*x^3-3*x^2+6*x-2)*hh
  have x85 : (x)^85=8*x^7-2*x^6+6*x^5+6*x^4-6*x^3+4*x^2-3 := by
    rw [show (85:ℕ)=17*5+0 by decide,pow_add,pow_mul,x17]
    linear_combination (norm := (clear * - x; grind)) (8*x^10+8*x^9+8*x^8-6*x^6+2*x^5-2*x^4+6*x^3+7*x^2+x+3)*hh
  have x680 : (x)^680=1 := by
    rw [show (680:ℕ)=85*8+0 by decide,pow_add,pow_mul,x85]
    linear_combination (norm := (clear * - x; grind)) (0)*hh
  have x136 : (x)^136=3*x^6-x^5-3*x^4-3*x^3+4*x^2+8*x-4 := by
    rw [show (136:ℕ)=17*8+0 by decide,pow_add,pow_mul,x17]
    linear_combination (norm := (clear * - x; grind)) (x^8+4*x^7+7*x^6+x^5-x^3+8*x^2+4*x+4)*hh
  have x510 : (x)^510=4*x^6+4*x^5+4*x^4-4*x^3-4*x^2-4*x-7 := by
    rw [show (510:ℕ)=85*6+0 by decide,pow_add,pow_mul,x85]
    linear_combination (norm := (clear * - x; grind)) (-4*x^4+8*x^3+8*x^2+4*x)*hh
  have x522 : (x)^522=7*x^7+2*x^6-7*x^5-6*x^4+3*x^3-4*x^2-7*x-6 := by
    rw [show (522:ℕ)=510*1+12 by decide,pow_add,pow_mul,x510]
    linear_combination (norm := (clear * - x; grind)) (4*x^10+4*x^9-4*x^7+4*x^6+8*x^5+5*x^4+7*x^2-7*x+6)*hh
  have b8 : (x+1)^8=4*x^7+7*x^6+x^5+3*x^4+x^3-4*x^2+3*x := by
    linear_combination (norm := (clear * - x; grind)) (1)*hh
  have b17 : (x+1)^17= -4*x^7+2*x^6-6*x^5-2*x^3-7*x^2+3*x+6 := by
    rw [show (17:ℕ)=8*2+1 by decide,pow_add,pow_mul,b8]
    linear_combination (norm := (clear * - x; grind)) (8*x^6+x^5+3*x^4-7*x^2-5*x-6)*hh
  have b119 : (x+1)^119= -4*x^7+4*x^6-5*x^4+4*x^3+x^2+8*x+6 := by
    rw [show (119:ℕ)=17*7+0 by decide,pow_add,pow_mul,b17]
    linear_combination (norm := (clear * - x; grind)) (8*x^18+8*x^17-4*x^14+4*x^13+8*x^12+8*x^11+2*x^10+2*x^9+8*x^8+4*x^7+3*x^6-3*x^5+x^3+x^2+6*x-6)*hh
  have b85 : (x+1)^85= -6*x^7-4*x^6+2*x^5-4*x^4+2*x^3-6*x^2-2*x-5 := by
    rw [show (85:ℕ)=17*5+0 by decide,pow_add,pow_mul,b17]
    linear_combination (norm := (clear * - x; grind)) (8*x^10+8*x^9+8*x^8-4*x^7-6*x^6-2*x^5-2*x^4+6*x^3-7*x^2-7*x+5)*hh
  have b680 : (x+1)^680=1 := by
    rw [show (680:ℕ)=85*8+0 by decide,pow_add,pow_mul,b85]
    linear_combination (norm := (clear * - x; grind)) (0)*hh
  have b136 : (x+1)^136=3*x^6-x^5-3*x^4-3*x^3+4*x^2+8*x-4 := by
    rw [show (136:ℕ)=17*8+0 by decide,pow_add,pow_mul,b17]
    linear_combination (norm := (clear * - x; grind)) (x^8+4*x^7+7*x^6+x^5-x^3+8*x^2+4*x+4)*hh
  have b510 : (x+1)^510=8*x^7-4*x^5-4*x^4+8*x^2+4*x+5 := by
    rw [show (510:ℕ)=85*6+0 by decide,pow_add,pow_mul,b85]
    linear_combination (norm := (clear * - x; grind)) (-4*x^6-4*x^4-4*x^3+4*x^2+4*x+4)*hh
  have b522 : (x+1)^522=5*x^7-5*x^6+4*x^5-6*x^4-6*x^3+4*x^2+4*x+2 := by
    rw [show (522:ℕ)=510*1+12 by decide,pow_add,pow_mul,b510]
    linear_combination (norm := (clear * - x; grind)) (8*x^11+4*x^9+4*x^8+4*x^7+8*x^6-4*x^5+5*x^4+4*x^3-3*x^2-3*x+3)*hh
  have hc : x^136=(x+1)^136 := by rw [x136,b136]
  have hd' : 2*(D x k + D (x+1) k)=0 := by
    refine Dreduce x k 121 (by decide) hk hc ?_
    rw [show 121-2 = 119 by decide,x119,b119]
    push_cast
    linear_combination (norm := (clear * - x; grind)) (8*x)*hh
  rw [hx] at hd hi he
  have hz := closeOdd x z k hodd hd hd' hi
  rw [closeEven x z l hl' hz,Ereduce x l hl x680 b680,x522,b522] at he
  rcases sixteenRes (R:=R) l hl with hlr|hlr
  · rw [hlr] at he
    have h8 : (8:R)=0 := by
      linear_combination (norm := (clear * - x; grind)) (x^6+x^5+x^4+x^3+1)*he + (4*x^9-5*x^8+4*x^7-x^6-5*x^5+4*x^4-x^3-x^2+x-5)*hh
    exact (by change (↑(8:ℕ):R)≠0;rw [Ne,CharP.cast_eq_zero_iff R 16];decide : (8:R)≠0) h8
  · rw [hlr] at he
    have h8 : (8:R)=0 := by
      linear_combination (norm := (clear * - x; grind)) (x^2+x)*he + (4*x^5-5*x^4+4*x^2-5*x+8)*hh
    exact (by change (↑(8:ℕ):R)≠0;rw [Ne,CharP.cast_eq_zero_iff R 16];decide : (8:R)≠0) h8


set_option maxHeartbeats 3000000 in
private theorem charSixteen {T : Type} [CommRing T] (h16 : (16:T)=0) (h8 : (8:T)≠0) :
    CharP T 16 := by
  have hd : ringChar T ∣ 16 := ringChar.dvd (by simpa using h16 : ((16:ℕ):T)=0)
  have hn : ¬ringChar T ∣ 8 := by
    intro h
    exact h8 (by simpa using (CharP.cast_eq_zero_iff T (ringChar T) 8).mpr h)
  have he : ringChar T=16 := by
    have hl := Nat.le_of_dvd (by decide : 0<16) hd
    interval_cases ringChar T <;> first | rfl | contradiction | norm_num at hd hn
  rw [← he];infer_instance

set_option maxHeartbeats 3000000 in
private theorem noLocal (a : R) (k l : ℕ)
    (hk : k%136=53 ∨ k%136=121) (hodd : Odd k) (hl : l%680=526)
    (hi : IsUnit (a^(k-1)+(a+1)^(k-1)))
    (hd : 2*(D a k + D (a+1) k)=0) (he : E a l=0)
    (hp : (2:R) ∣ (a^2+a+1)*(J a)) : 8*(a^2+a+1)^4=0 := by
  obtain ⟨w,hw⟩ := hp
  let I : Ideal R := Ideal.span {(J a)^4}
  let φ := Ideal.Quotient.mk I
  by_contra hbad
  have h16 : (16 : R ⧸ I)=0 := by rw [← map_ofNat φ 16,show (16:R)=0 by grind,map_zero]
  have h8 : (8 : R ⧸ I)≠0 := by
    intro h'
    rw [← map_ofNat φ 8,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at h'
    obtain ⟨y,hy⟩ := h'
    apply hbad
    rw [hy,mul_right_comm,← mul_pow,mul_comm (J a),hw]
    grind
  letI := charSixteen h16 h8
  have hJ : (2 : R ⧸ I) ∣ J (φ a) := by
    have h1 : φ (J a)=J (φ a) := by simp [J]
    rw [← h1]
    have h2 : φ (J a)^4=0 := by
      rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    let c := a^6-a^5+a^4+a^3-a^2+a
    have hu : J a=1+(a^2+a+1)*c := by unfold J c;ring
    have hv : J a*(1-J a)=2*(-w*c) := by
      linear_combination -(J a)*hu-c*hw
    refine ⟨φ (-w*c)*(1+φ (J a)+φ (J a)^2),?_⟩
    have hr := congrArg φ hv
    simp only [map_mul,map_sub,map_one,map_ofNat] at hr
    rw [map_mul φ (-w)]
    linear_combination (1+φ (J a)+φ (J a)^2)*hr+h2
  have hmi := hi.map φ
  have hmd := congrArg φ hd
  have hme := congrArg φ he
  have hp (x : R) : φ (D x k)= D (φ x) k := by simp [D,map_ofNat]
  have hq : φ (E a l)= E (φ a) l := by simp [E,D,map_ofNat]
  rw [hq,map_zero] at hme
  simp only [map_add,map_one,map_pow] at hmi
  rw [map_mul,map_ofNat,map_add,hp,hp,map_add,map_one,map_zero] at hmd
  have hl' : Even l := Nat.even_iff.mpr (by omega)
  rcases hk with hk|hk
  · exact noJ53 _ k l hJ hk hodd hl hl' hmi hmd hme
  · exact noJ121 _ k l hJ hk hodd hl hl' hmi hmd hme

set_option maxHeartbeats 3000000 in
private theorem chooseFour (n : ℕ) (hn : n%8=6) : 8*(n.choose 4 : R)=8 := by
  have h := congrArg (Nat.cast (R := R)) (Nat.descFactorial_eq_factorial_mul_choose n 4)
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,show Nat.factorial 4=24 by decide,
    Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h
  rw [show n-3=3+8*(n/8) by omega,show n-2=4+8*(n/8) by omega,
    show n-1=5+8*(n/8) by omega,show n-0=6+8*(n/8) by omega] at h
  push_cast at h
  linear_combination (norm := grind) -h

set_option maxHeartbeats 3000000 in
private theorem chooseTwo (n : ℕ) (hn : 1≤n) :
    6*(n.choose 2 : R)=3*n*(n-1) := by
  have h := congrArg (Nat.cast (R := R)) (Nat.descFactorial_eq_factorial_mul_choose n 2)
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,show Nat.factorial 2=2 by decide,
    Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.cast_sub hn, Nat.sub_zero] at h
  linear_combination -3*h
set_option maxHeartbeats 3000000 in
private theorem restrictTwo (π : R →+* S) (hker : ∀ x, π x = 0 → (2:R) ∣ x)
    (hcan : ∀ x : R, 8*x=0 → π x=0)
    (hred : ∀ y : S, y^2=0 → y=0) (hsurj : Function.Surjective π)
    (a : R) (ha : IsUnit a) (hb : IsUnit (a+1)) (k u : ℕ) (hk : 3≤k) (hodd : Odd k)
    (hn : π a^(k-2) = (π a+1)^(k-2))
    (hd : 2*(D a k + D (a+1) k)=0)
    (ho : Odd u)
    (he : D a (2*u) + D (a+1) (2*u) - D 1 (2*u) +
      8*((2*u).choose 4 : R)*(a^(2*u-4)+(a+1)^(2*u-4)-1)=0) :
    π a^2+π a+1=0 := by
  have hk' : k = 2*((k-3)/2)+3 := by obtain ⟨j,hj⟩ := hodd;omega
  have h4 : 4*(a^k+(a+1)^k - k*(a^(k-1)+(a+1)^(k-1)) +
       6*(k.choose 2 : R)*(a^(k-2)+(a+1)^(k-2)))=0 := by
    rw [chooseTwo k (by omega)]
    unfold D at hd;linear_combination 2*hd
  let c := ((2*u).choose 4 : R)*(a^(2*u-4)+(a+1)^(2*u-4)-1)
  have h6 : a^(2*u)+(a+1)^(2*u)-1 - 2*u*(a^(2*u-1)+(a+1)^(2*u-1)-1)
      + 6*u*(2*u-1)*(a^(2*u-2)+(a+1)^(2*u-2)-1) + 8*c=0 := by
    unfold D at he; simp only [Nat.cast_mul,Nat.cast_ofNat,one_pow] at he
    unfold c; linear_combination he
  have hh (F : Type) [Field F] [CharP F 2] (φ : S →+* F) :=
    residues π hker hcan hred hsurj a ha hb k _ hk' hn h4 u ho c h6 φ
  have hj : (2:R) ∣ (a^2+a+1)*J a := by
    apply hker;apply separate hred
    intro F _ _ φ
    unfold J
    simp only [map_pow,map_add,map_one,map_mul]
    rcases hh F φ with h|⟨h,_⟩
    · rw [h,zero_mul]
    · rw [h,mul_zero]
  by_cases hh' : (k%4=1 ∧ 17 ∣ k-2 ∧ u%4=3 ∧ u%85=8)
  · have hl : (2*u)%680=526 := by omega
    have he' : E a (2*u)=0 := by
      unfold E
      rwa [chooseFour (2*u) (by omega)] at he
    have hi : IsUnit (a^(k-1)+(a+1)^(k-1)) := by
      apply residueUnit π hker hsurj
      simp only [map_add,map_pow,map_one,show k-1=k-2+1 by omega,pow_succ,← hn]
      convert (ha.map π).pow (k-2) using 1
      grind
    have h8 := noLocal a k (2*u) (by omega) hodd hl hi hd he' hj
    have hz := hcan _ h8
    simp only [map_add,map_pow,map_one,show 4=2*2 by decide,pow_mul] at hz
    exact hred _ (hred _ hz)
  · apply separate hred
    intro F _ _ φ
    simp only [map_add,map_pow,map_one]
    exact (hh F φ).resolve_right fun h => hh' h.2
end
open Polynomial Finset OMA.S_mse_5049175
/- Local Bernoulli and Gauss lemmas from the parent reduction. -/
set_option maxHeartbeats 3000000 in
/-- The subring `ℤ_{(2)} ⊆ ℚ` of rationals with odd denominator. -/
private theorem localRingWitness : ∃ S : Subring ℚ, {q : ℚ | Odd q.den} = (S : Set ℚ) := by
  let S : Subring ℚ := {
    carrier := {q : ℚ | Odd q.den}
    mul_mem' {a b} ha hb := (ha.mul hb).of_dvd_nat (Rat.mul_den_dvd a b)
    one_mem' := by simp
    add_mem' {a b} ha hb := (ha.mul hb).of_dvd_nat (Rat.add_den_dvd a b)
    zero_mem' := by simp
    neg_mem' {a} ha := by simpa using ha }
  exact ⟨S, rfl⟩

set_option maxHeartbeats 3000000 in
private theorem natCast_mem_Z2 (n : ℕ) : (n : ℚ) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by simp [Subring.copy]
set_option maxHeartbeats 3000000 in
private theorem intCast_mem_Z2 (n : ℤ) : (n : ℚ) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by simp [Subring.copy]

set_option maxHeartbeats 3000000 in
private theorem div_odd_mem_Z2 {q : ℚ} (hq : q ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) {d : ℤ} (hd : Odd d.natAbs) :
    q / (d : ℚ) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  have hq_eq : q / (d : ℚ) = Rat.divInt q.num ((q.den : ℤ) * d) := by
    rw [Rat.divInt_eq_div]
    have h1 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    conv_lhs => rw [h1]
    push_cast
    rw [div_div]
  rw [hq_eq]
  have hdvd : (Rat.divInt q.num ((q.den : ℤ) * d)).den ∣ ((q.den : ℤ) * d).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Rat.den_dvd q.num ((q.den : ℤ) * d)))
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd
  exact (hq.mul hd).of_dvd_nat hdvd

set_option maxHeartbeats 3000000 in
/-- Reduction homomorphism `Z2 →+* ZMod (2^e)`. -/
private theorem residueWitness (e : ℕ) :
    ∃ r : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) →+* ZMod (2 ^ e), ∀ q : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec),
      r q = (q.1.num : ZMod (2 ^ e)) * ((q.1.den : ZMod (2 ^ e))⁻¹) := by
  let r : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) →+* ZMod (2 ^ e) := {
    toFun q := (q.1.num : ZMod (2 ^ e)) * ((q.1.den : ZMod (2 ^ e))⁻¹)
    map_one' := by simp
    map_zero' := by simp
    map_mul' a b := by
      have ha_u : (a.1.den : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _ ((Nat.coprime_two_right.mpr a.2).pow_right e)).isUnit
      have hb_u : (b.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _ ((Nat.coprime_two_right.mpr b.2).pow_right e)).isUnit
      have hab_u : ((a.1 * b.1).den : ZMod (2 ^ e)) * ((a.1 * b.1).den : ZMod (2 ^ e))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _
          ((Nat.coprime_two_right.mpr ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem a.2 b.2)).pow_right e)).isUnit
      have hEqQ : ((a.1 * b.1).num : ℚ) * (a.1.den : ℚ) * (b.1.den : ℚ) =
          (a.1.num : ℚ) * (b.1.num : ℚ) * ((a.1 * b.1).den : ℚ) := by
        have h1 : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.1.den_nz
        have h2 : (b.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.1.den_nz
        have h3 : ((a.1 * b.1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a.1 * b.1).den_nz
        have hrat : ((a.1 * b.1).num : ℚ) / ((a.1 * b.1).den : ℚ) =
            ((a.1.num : ℚ) / (a.1.den : ℚ)) * ((b.1.num : ℚ) / (b.1.den : ℚ)) := by
          rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
        field_simp [h1, h2, h3] at hrat
        linarith
      have hEqZ : (a.1 * b.1).num * (a.1.den : ℤ) * (b.1.den : ℤ) =
          a.1.num * b.1.num * ((a.1 * b.1).den : ℤ) := by exact_mod_cast hEqQ
      have hEqM : ((a.1 * b.1).num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e)) =
          (a.1.num : ZMod (2 ^ e)) * (b.1.num : ZMod (2 ^ e)) * ((a.1 * b.1).den : ZMod (2 ^ e)) := by
        have h := congrArg (Int.cast (R := ZMod (2 ^ e))) hEqZ
        simpa only [Int.cast_mul, Int.cast_natCast] using h
      calc
        ((a.1 * b.1).num : ZMod (2 ^ e)) * ((a.1 * b.1).den : ZMod (2 ^ e))⁻¹
            = (((a.1 * b.1).num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))) *
                ((a.1.den : ZMod (2 ^ e))⁻¹ * (b.1.den : ZMod (2 ^ e))⁻¹ * ((a.1 * b.1).den : ZMod (2 ^ e))⁻¹) := by
              linear_combination -((a.1 * b.1).num : ZMod (2 ^ e)) * ((a.1 * b.1).den : ZMod (2 ^ e))⁻¹ *
                ha_u - ((a.1 * b.1).num : ZMod (2 ^ e)) * ((a.1 * b.1).den : ZMod (2 ^ e))⁻¹ *
                (a.1.den : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ * hb_u
        _ = ((a.1.num : ZMod (2 ^ e)) * (b.1.num : ZMod (2 ^ e)) * ((a.1 * b.1).den : ZMod (2 ^ e))) *
                ((a.1.den : ZMod (2 ^ e))⁻¹ * (b.1.den : ZMod (2 ^ e))⁻¹ * ((a.1 * b.1).den : ZMod (2 ^ e))⁻¹) := by
              rw [hEqM]
        _ = ((a.1.num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹) *
              ((b.1.num : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))⁻¹) := by
              linear_combination (a.1.num : ZMod (2 ^ e)) * (b.1.num : ZMod (2 ^ e)) *
                (a.1.den : ZMod (2 ^ e))⁻¹ * (b.1.den : ZMod (2 ^ e))⁻¹ * hab_u
    map_add' a b := by
      have ha_u : (a.1.den : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _ ((Nat.coprime_two_right.mpr a.2).pow_right e)).isUnit
      have hb_u : (b.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _ ((Nat.coprime_two_right.mpr b.2).pow_right e)).isUnit
      have hab_u : ((a.1 + b.1).den : ZMod (2 ^ e)) * ((a.1 + b.1).den : ZMod (2 ^ e))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _
          ((Nat.coprime_two_right.mpr ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).add_mem a.2 b.2)).pow_right e)).isUnit
      have hEqQ : ((a.1 + b.1).num : ℚ) * (a.1.den : ℚ) * (b.1.den : ℚ) =
          ((a.1.num : ℚ) * (b.1.den : ℚ) + (b.1.num : ℚ) * (a.1.den : ℚ)) * ((a.1 + b.1).den : ℚ) := by
        have h1 : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.1.den_nz
        have h2 : (b.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.1.den_nz
        have h3 : ((a.1 + b.1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a.1 + b.1).den_nz
        have hrat : ((a.1 + b.1).num : ℚ) / ((a.1 + b.1).den : ℚ) =
            (a.1.num : ℚ) / (a.1.den : ℚ) + (b.1.num : ℚ) / (b.1.den : ℚ) := by
          rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
        field_simp [h1, h2, h3] at hrat
        linarith
      have hEqZ : (a.1 + b.1).num * (a.1.den : ℤ) * (b.1.den : ℤ) =
          (a.1.num * (b.1.den : ℤ) + b.1.num * (a.1.den : ℤ)) * ((a.1 + b.1).den : ℤ) := by
        exact_mod_cast hEqQ
      have hEqM : ((a.1 + b.1).num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e)) =
          ((a.1.num : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e)) +
            (b.1.num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))) * ((a.1 + b.1).den : ZMod (2 ^ e)) := by
        have h := congrArg (Int.cast (R := ZMod (2 ^ e))) hEqZ
        simpa only [Int.cast_mul, Int.cast_add, Int.cast_natCast] using h
      calc
        ((a.1 + b.1).num : ZMod (2 ^ e)) * ((a.1 + b.1).den : ZMod (2 ^ e))⁻¹
            = (((a.1 + b.1).num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))) *
                ((a.1.den : ZMod (2 ^ e))⁻¹ * (b.1.den : ZMod (2 ^ e))⁻¹ * ((a.1 + b.1).den : ZMod (2 ^ e))⁻¹) := by
              linear_combination -((a.1 + b.1).num : ZMod (2 ^ e)) * ((a.1 + b.1).den : ZMod (2 ^ e))⁻¹ *
                ha_u - ((a.1 + b.1).num : ZMod (2 ^ e)) * ((a.1 + b.1).den : ZMod (2 ^ e))⁻¹ *
                (a.1.den : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ * hb_u
        _ = (((a.1.num : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e)) +
                (b.1.num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))) * ((a.1 + b.1).den : ZMod (2 ^ e))) *
                ((a.1.den : ZMod (2 ^ e))⁻¹ * (b.1.den : ZMod (2 ^ e))⁻¹ * ((a.1 + b.1).den : ZMod (2 ^ e))⁻¹) := by
              rw [hEqM]
        _ = (a.1.num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ +
              (b.1.num : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))⁻¹ := by
              linear_combination
                (a.1.num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ *
                  ((b.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))⁻¹ * hab_u + hb_u) +
                (b.1.num : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))⁻¹ *
                  ((a.1.den : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ * hab_u + ha_u) }
  exact ⟨r, fun _ => rfl⟩

set_option maxHeartbeats 3000000 in
private theorem red_intCast (e : ℕ) (n : ℤ) :
    (fun e => (residueWitness e).choose) e ⟨(n : ℚ), intCast_mem_Z2 n⟩ = (n : ZMod (2 ^ e)) := by
  rw [(residueWitness e).choose_spec]
  simp

set_option maxHeartbeats 3000000 in
private theorem red_natCast (e : ℕ) (n : ℕ) :
    (fun e => (residueWitness e).choose) e ⟨(n : ℚ), natCast_mem_Z2 n⟩ = (n : ZMod (2 ^ e)) := by
  rw [(residueWitness e).choose_spec]
  simp

set_option maxHeartbeats 3000000 in
private theorem red_two (e : ℕ) :
    (fun e => (residueWitness e).choose) e ⟨(2 : ℚ), natCast_mem_Z2 2⟩ = (2 : ZMod (2 ^ e)) := by
  simpa only [Nat.cast_ofNat] using red_natCast e 2

set_option maxHeartbeats 3000000 in
private theorem red_castHom {e1 e2 : ℕ} (h : e1 ≤ e2) (q : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) :
    ZMod.castHom (Nat.pow_dvd_pow 2 h) (ZMod (2 ^ e1)) ((fun e => (residueWitness e).choose) e2 q) = (fun e => (residueWitness e).choose) e1 q := by
  have h1 : (q.1.den : ZMod (2 ^ e2)) * (q.1.den : ZMod (2 ^ e2))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _ ((Nat.coprime_two_right.mpr q.2).pow_right e2)).isUnit
  have h2 : (q.1.den : ZMod (2 ^ e1)) * (q.1.den : ZMod (2 ^ e1))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _ ((Nat.coprime_two_right.mpr q.2).pow_right e1)).isUnit
  let φ := ZMod.castHom (Nat.pow_dvd_pow 2 h) (ZMod (2 ^ e1))
  have hφ1 : (q.1.den : ZMod (2 ^ e1)) * φ ((q.1.den : ZMod (2 ^ e2))⁻¹) = 1 := by
    have h1' := congrArg φ h1
    rw [map_mul, map_natCast, map_one] at h1'
    exact h1'
  have hinv : φ ((q.1.den : ZMod (2 ^ e2))⁻¹) = (q.1.den : ZMod (2 ^ e1))⁻¹ := by
    linear_combination (q.1.den : ZMod (2 ^ e1))⁻¹ * hφ1 - φ ((q.1.den : ZMod (2 ^ e2))⁻¹) * h2
  rw [(residueWitness e2).choose_spec, (residueWitness e1).choose_spec]
  change φ ((q.1.num : ZMod (2 ^ e2)) * (q.1.den : ZMod (2 ^ e2))⁻¹) =
    (q.1.num : ZMod (2 ^ e1)) * (q.1.den : ZMod (2 ^ e1))⁻¹
  rw [map_mul, map_intCast, hinv]

set_option maxHeartbeats 3000000 in
/-- Step 1: Bernoulli duplication formula over `ℚ[X]`, proved purely algebraically. -/
private theorem bernoulli_duplication_comp (n : ℕ) :
    (2 : ℚ) ^ n • ((Polynomial.bernoulli n).comp ((1 / 2 : ℚ) • X) +
      (Polynomial.bernoulli n).comp ((1 / 2 : ℚ) • (X + 1))) =
    (2 : ℚ) • Polynomial.bernoulli n := by
  have hderiv_zero : ∀ p : ℚ[X], Polynomial.derivative p = 0 → p = C (p.eval 0) := by
    intro p hp
    have hdeg : p.natDegree = 0 := by
      by_contra hne
      have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero hne
      have h1 := Polynomial.coeff_derivative p (p.natDegree - 1)
      rw [hp, coeff_zero, Nat.sub_add_cancel hpos] at h1
      have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0; rw [h0] at hne; simp at hne)
      have hcast : ((p.natDegree - 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      exact hlc ((mul_eq_zero.mp h1.symm).resolve_right hcast)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    simp
  have hderiv_const : ∀ (p : ℚ[X]) (c : ℚ), Polynomial.derivative p = C c →
      p.eval 1 - p.eval 0 = c := by
    intro p c hp
    have h0 : Polynomial.derivative (p - C c * X) = 0 := by
      rw [derivative_sub, hp, derivative_C_mul_X, sub_self]
    have hconst := hderiv_zero (p - C c * X) h0
    have he1 := congrArg (Polynomial.eval 1) hconst
    simp only [eval_sub, eval_mul, eval_C, eval_X, mul_one, mul_zero, sub_zero] at he1
    linarith
  let g (k : ℕ) : ℚ[X] :=
    (2 : ℚ) ^ k • ((Polynomial.bernoulli k).comp ((1 / 2 : ℚ) • X) +
      (Polynomial.bernoulli k).comp ((1 / 2 : ℚ) • (X + 1))) -
    (2 : ℚ) • Polynomial.bernoulli k
  have hg_deriv : ∀ k : ℕ, Polynomial.derivative (g (k + 1)) = ((k + 1 : ℚ)) • g k := by
    intro k
    dsimp [g]
    rw [derivative_sub, derivative_smul, derivative_smul, derivative_add,
      derivative_comp, derivative_comp, derivative_bernoulli_add_one]
    have hd1 : Polynomial.derivative ((1 / 2 : ℚ) • (X : ℚ[X])) = C (1 / 2 : ℚ) := by
      simp [smul_eq_C_mul]
    have hd2 : Polynomial.derivative ((1 / 2 : ℚ) • ((X : ℚ[X]) + 1)) = C (1 / 2 : ℚ) := by
      simp [smul_eq_C_mul]
    rw [hd1, hd2]
    have hmulC : ∀ q : ℚ[X], (((k : ℚ[X]) + 1) * Polynomial.bernoulli k).comp q =
        C ((k : ℚ) + 1) * (Polynomial.bernoulli k).comp q := by
      intro q
      rw [mul_comp, add_comp, natCast_comp, one_comp, map_add, map_natCast, map_one]
    rw [hmulC, hmulC, pow_succ]
    simp only [smul_eq_C_mul, map_mul, map_pow, map_add, map_one, map_ofNat]
    have hhalf : C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
      rw [show (2 : ℚ[X]) = C 2 from rfl, ← map_mul]; norm_num
    have hCk : C (k : ℚ) = (k : ℚ[X]) := by simp
    rw [hCk]
    linear_combination ((k : ℚ[X]) + 1) * (2 : ℚ[X]) ^ k *
      ((Polynomial.bernoulli k).comp (C (1 / 2) * X) +
        (Polynomial.bernoulli k).comp (C (1 / 2) * (X + 1))) * hhalf
  have hg_zero : ∀ k : ℕ, g k = 0 := by
    intro k
    induction k with
    | zero =>
      dsimp [g]
      simp [Polynomial.bernoulli_zero, smul_eq_C_mul]
      rw [show C (2 : ℚ) = (2 : ℚ[X]) from rfl]
      ring
    | succ k ih =>
      have hdz : Polynomial.derivative (g (k + 1)) = 0 := by
        rw [hg_deriv, ih, smul_zero]
      have hconst := hderiv_zero (g (k + 1)) hdz
      set c : ℚ := (g (k + 1)).eval 0
      have hd2 : Polynomial.derivative (g (k + 2)) = C (((k + 2 : ℚ)) * c) := by
        rw [hg_deriv (k + 1), hconst, smul_eq_C_mul, ← map_mul]
        congr 1; push_cast; ring
      have heval_diff := hderiv_const (g (k + 2)) (((k + 2 : ℚ)) * c) hd2
      have hdirect : (g (k + 2)).eval 1 - (g (k + 2)).eval 0 = 0 := by
        dsimp [g]
        simp only [eval_sub, eval_smul, eval_add, eval_comp, eval_X, eval_one,
          smul_eq_mul, mul_one, mul_zero, zero_add]
        have h1 : (1 / 2 : ℚ) * (1 + 1) = 1 := by norm_num
        rw [h1, bernoulli_eval_one, bernoulli_eval_zero,
          bernoulli_eq_bernoulli'_of_ne_one (by omega : k + 2 ≠ 1)]
        ring
      have hkc : ((k + 2 : ℚ)) * c = 0 := by linarith
      have hk0 : (k + 2 : ℚ) ≠ 0 := by positivity
      have hc0 : c = 0 := (mul_eq_zero.mp hkc).resolve_left hk0
      rw [hconst, hc0, map_zero]
  exact sub_eq_zero.mp (hg_zero n)

set_option maxHeartbeats 3000000 in
/-- Expanded duplication sum formula:
`2 • B_n(X) = ∑ j ∈ range (n + 1), (2^j * B_j * C(n, j)) • (X^(n-j) + (X+1)^(n-j))`. -/
private theorem bernoulli_duplication_sum (n : ℕ) :
    (2 : ℚ) • Polynomial.bernoulli n =
    ∑ j ∈ range (n + 1), ((2 : ℚ) ^ j * _root_.bernoulli j * (n.choose j : ℚ)) •
      (X ^ (n - j) + (X + 1) ^ (n - j)) := by
  rw [← bernoulli_duplication_comp n]
  have hexp : ∀ q : ℚ[X], (2 : ℚ) ^ n • (Polynomial.bernoulli n).comp ((1 / 2 : ℚ) • q) =
      ∑ j ∈ range (n + 1), ((2 : ℚ) ^ j * _root_.bernoulli j * (n.choose j : ℚ)) • q ^ (n - j) := by
    intro q
    rw [Polynomial.bernoulli, Polynomial.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpow : (2 : ℚ) ^ n * ((1 / 2 : ℚ) ^ (n - j)) = (2 : ℚ) ^ j := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity)]
      rw [← pow_add, Nat.add_sub_cancel' hjn]
    rw [monomial_comp, _root_.smul_pow, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
    calc
      C ((2 : ℚ) ^ n) * (C (_root_.bernoulli j * (n.choose j : ℚ)) * (C ((1 / 2 : ℚ) ^ (n - j)) * q ^ (n - j)))
          = C ((2 : ℚ) ^ n * (1 / 2 : ℚ) ^ (n - j) * (_root_.bernoulli j * (n.choose j : ℚ))) * q ^ (n - j) := by
            simp only [map_mul]; ring
      _ = C ((2 : ℚ) ^ j * _root_.bernoulli j * (n.choose j : ℚ)) * q ^ (n - j) := by
            rw [hpow]; congr 1; ring
  rw [smul_add, hexp X, hexp (X + 1), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_add]

set_option maxHeartbeats 3000000 in
/-- Step 2: `2 * B_n ∈ Z2` for every `n : ℕ`. -/
private theorem two_mul_bernoulli_mem_Z2 (n : ℕ) : (2 : ℚ) * _root_.bernoulli n ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · norm_num [Subring.copy]
    · have hdup := congrArg (Polynomial.eval 0) (bernoulli_duplication_sum (n + 1))
      simp only [eval_smul, bernoulli_eval_zero, smul_eq_mul, eval_finsetSum, eval_add,
        eval_pow, eval_X, eval_one, zero_add, one_pow] at hdup
      rw [Finset.sum_range_succ] at hdup
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one] at hdup
      have hlin : ((1 - (2 : ℤ) ^ (n + 1) : ℤ) : ℚ) * ((2 : ℚ) * _root_.bernoulli (n + 1)) =
          ∑ j ∈ range (n + 1), (2 : ℚ) ^ j * _root_.bernoulli j * ((n + 1).choose j : ℚ) *
            ((0 : ℚ) ^ (n + 1 - j) + 1) := by
        push_cast
        linarith
      have hsum_mem : (∑ j ∈ range (n + 1), (2 : ℚ) ^ j * _root_.bernoulli j *
          ((n + 1).choose j : ℚ) * ((0 : ℚ) ^ (n + 1 - j) + 1)) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
        refine (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).sum_mem fun j hj => ?_
        have hlt : j < n + 1 := mem_range.mp hj
        rcases j with _ | j
        · simp only [pow_zero, _root_.bernoulli_zero, one_mul, Nat.choose_zero_right, Nat.cast_one,
            Nat.sub_zero, zero_pow (Nat.succ_ne_zero n), zero_add]
          exact (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).one_mem
        · have heq : (2 : ℚ) ^ (j + 1) * _root_.bernoulli (j + 1) * ((n + 1).choose (j + 1) : ℚ) *
              ((0 : ℚ) ^ (n + 1 - (j + 1)) + 1) =
              ((2 : ℚ) ^ j) * ((2 : ℚ) * _root_.bernoulli (j + 1)) *
              (((n + 1).choose (j + 1) : ℚ) * ((0 : ℚ) ^ (n - j) + 1)) := by
            rw [pow_succ]; simp only [Nat.succ_sub_succ_eq_sub]; ring
          rw [heq]
          refine (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) j) (ih (j + 1) hlt)) ?_
          refine (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem (natCast_mem_Z2 _) ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).add_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).zero_mem _) (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).one_mem)
      have h2ge : 2 ≤ 2 ^ (n + 1) := by
        calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hodd : Odd (1 - (2 : ℤ) ^ (n + 1)).natAbs := by
        have hna : (1 - (2 : ℤ) ^ (n + 1)).natAbs = 2 ^ (n + 1) - 1 := by
          have hgeZ : (2 : ℤ) ≤ (2 : ℤ) ^ (n + 1) := by exact_mod_cast h2ge
          have h1 : ((1 - (2 : ℤ) ^ (n + 1)).natAbs : ℤ) = (2 : ℤ) ^ (n + 1) - 1 := by
            rw [Int.natCast_natAbs, abs_of_nonpos (by omega)]; ring
          have h2 : (((2 ^ (n + 1) - 1 : ℕ) : ℤ)) = (2 : ℤ) ^ (n + 1) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          exact_mod_cast h1.trans h2.symm
        rw [hna]
        refine ⟨2 ^ n - 1, ?_⟩
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
        omega
      have hdiv := div_odd_mem_Z2 hsum_mem hodd
      have hne : ((1 - (2 : ℤ) ^ (n + 1) : ℤ) : ℚ) ≠ 0 := by
        intro h; have h1 : (1 - (2 : ℤ) ^ (n + 1)) = 0 := by exact_mod_cast h
        rw [h1] at hodd; simp at hodd
      have heq2 : (2 : ℚ) * _root_.bernoulli (n + 1) =
          (∑ j ∈ range (n + 1), (2 : ℚ) ^ j * _root_.bernoulli j * ((n + 1).choose j : ℚ) *
            ((0 : ℚ) ^ (n + 1 - j) + 1)) / ((1 - (2 : ℤ) ^ (n + 1) : ℤ) : ℚ) := by
        rw [eq_div_iff hne, mul_comm]; exact hlin
      rwa [heq2]

set_option maxHeartbeats 3000000 in
/-- Binomial precision identity (#1030689): in `ℤ[T]`,
`(1 + 2*T)^(2^e) ≡ 1 + 2^(e+1)*(T + T^2) (mod 2^(e+2))` for `e ≥ 1`. -/
private theorem one_add_two_X_pow_two_pow (e : ℕ) (he : 1 ≤ e) :
    ∃ Q : ℤ[X], (1 + 2 * X : ℤ[X]) ^ (2 ^ e) =
      1 + C ((2 : ℤ) ^ (e + 1)) * (X + X ^ 2) + C ((2 : ℤ) ^ (e + 2)) * Q := by
  induction e, he using Nat.le_induction with
  | base =>
    refine ⟨0, ?_⟩
    simp only [pow_one, mul_zero, add_zero]
    rw [show C ((2 : ℤ) ^ (1 + 1)) = (4 : ℤ[X]) from by norm_num]
    ring
  | succ k hk ih =>
    obtain ⟨Q, hQ⟩ := ih
    rw [pow_succ, pow_mul, hQ]
    let A : ℤ[X] := X + X ^ 2
    have h2 : ((1 : ℤ[X]) + C ((2 : ℤ) ^ (k + 1)) * A + C ((2 : ℤ) ^ (k + 2)) * Q) ^ 2 =
        1 + C ((2 : ℤ) ^ (k + 2)) * A +
          C ((2 : ℤ) ^ (k + 3)) * (Q + C ((2 : ℤ) ^ (k - 1)) * A ^ 2 +
            C ((2 : ℤ) ^ (k + 1)) * (A * Q) + C ((2 : ℤ) ^ (k + 1)) * Q ^ 2) := by
      have hpow1 : (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ (k + 3) * (2 : ℤ) ^ (k - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hpow2 : 2 * (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ (k + 2) := by rw [pow_succ]; ring
      have hpow3 : 2 * (2 : ℤ) ^ (k + 2) = (2 : ℤ) ^ (k + 3) := by rw [pow_succ]; ring
      have hpow4 : 2 * (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k + 2) =
          (2 : ℤ) ^ (k + 3) * (2 : ℤ) ^ (k + 1) := by
        rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
      have hpow5 : (2 : ℤ) ^ (k + 2) * (2 : ℤ) ^ (k + 2) =
          (2 : ℤ) ^ (k + 3) * (2 : ℤ) ^ (k + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hC1 : C ((2 : ℤ) ^ (k + 1)) * C ((2 : ℤ) ^ (k + 1)) =
          C ((2 : ℤ) ^ (k + 3)) * C ((2 : ℤ) ^ (k - 1)) := by rw [← map_mul, ← map_mul, hpow1]
      have hC2 : (2 : ℤ[X]) * C ((2 : ℤ) ^ (k + 1)) = C ((2 : ℤ) ^ (k + 2)) := by
        rw [show (2 : ℤ[X]) = C 2 from rfl, ← map_mul, hpow2]
      have hC3 : (2 : ℤ[X]) * C ((2 : ℤ) ^ (k + 2)) = C ((2 : ℤ) ^ (k + 3)) := by
        rw [show (2 : ℤ[X]) = C 2 from rfl, ← map_mul, hpow3]
      have hC4 : (2 : ℤ[X]) * C ((2 : ℤ) ^ (k + 1)) * C ((2 : ℤ) ^ (k + 2)) =
          C ((2 : ℤ) ^ (k + 3)) * C ((2 : ℤ) ^ (k + 1)) := by
        rw [show (2 : ℤ[X]) = C 2 from rfl, ← map_mul, ← map_mul, ← map_mul, hpow4]
      have hC5 : C ((2 : ℤ) ^ (k + 2)) * C ((2 : ℤ) ^ (k + 2)) =
          C ((2 : ℤ) ^ (k + 3)) * C ((2 : ℤ) ^ (k + 1)) := by rw [← map_mul, ← map_mul, hpow5]
      linear_combination A * hC2 + Q * hC3 + A ^ 2 * hC1 + (A * Q) * hC4 + Q ^ 2 * hC5
    exact ⟨_, h2⟩

set_option maxHeartbeats 3000000 in
private theorem one_add_two_X_pow_mul {s : ℕ} (hs : 1 ≤ s) (u : ℕ) :
    ∃ R : ℤ[X], (1 + 2 * X : ℤ[X]) ^ (2 ^ s * u) =
      1 + C ((2 : ℤ) ^ (s + 1) * (u : ℤ)) * (X + X ^ 2) + C ((2 : ℤ) ^ (s + 2)) * R := by
  obtain ⟨Q, hQ⟩ := one_add_two_X_pow_two_pow s hs
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ m ihm =>
    obtain ⟨R, hR⟩ := ihm
    rw [Nat.mul_succ, pow_add, hR, hQ]
    let A : ℤ[X] := X + X ^ 2
    have h1 : (2 : ℤ) ^ (s + 1) * (m : ℤ) * (2 : ℤ) ^ (s + 1) =
        (2 : ℤ) ^ (s + 2) * ((2 : ℤ) ^ s * (m : ℤ)) := by
      have : (2 : ℤ) ^ (s + 1) * (2 : ℤ) ^ (s + 1) = (2 : ℤ) ^ (s + 2) * (2 : ℤ) ^ s := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      linear_combination (m : ℤ) * this
    have hC1 : C ((2 : ℤ) ^ (s + 1) * (m : ℤ)) * C ((2 : ℤ) ^ (s + 1)) =
        C ((2 : ℤ) ^ (s + 2)) * C ((2 : ℤ) ^ s * (m : ℤ)) := by
      rw [← map_mul, ← map_mul, h1]
    have hC2 : C ((2 : ℤ) ^ (s + 1) * ((m + 1 : ℕ) : ℤ)) =
        C ((2 : ℤ) ^ (s + 1) * (m : ℤ)) + C ((2 : ℤ) ^ (s + 1)) := by
      rw [← map_add, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    refine ⟨R + Q + C ((2 : ℤ) ^ s * (m : ℤ)) * A ^ 2 +
      C ((2 : ℤ) ^ (s + 1) * (m : ℤ)) * (A * Q) +
      C ((2 : ℤ) ^ (s + 1)) * (R * A) + C ((2 : ℤ) ^ (s + 2)) * (R * Q), ?_⟩
    linear_combination A ^ 2 * hC1 - A * hC2

set_option maxHeartbeats 3000000 in
private theorem one_add_two_X_pow_mod2 (k : ℕ) :
    ∃ S : ℤ[X], (1 + 2 * X : ℤ[X]) ^ k = 1 + C 2 * S := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ r ihr =>
    obtain ⟨S, hS⟩ := ihr
    refine ⟨S + X + C 2 * (S * X), ?_⟩
    rw [pow_succ, hS, show C (2 : ℤ) = (2 : ℤ[X]) from rfl]
    ring

set_option maxHeartbeats 3000000 in
private theorem two_pow_dvd_choose_diff {k l s u j : ℕ} (hs : 1 ≤ s) (hl : l = k + 2 ^ s * u)
    (hj : 3 ≤ j) :
    ((2 : ℤ) ^ (s + 2)) ∣ ((2 : ℤ) ^ j * ((l.choose j : ℤ) - (k.choose j : ℤ))) := by
  obtain ⟨R, hR⟩ := one_add_two_X_pow_mul hs u
  obtain ⟨S, hS⟩ := one_add_two_X_pow_mod2 k
  have hdiff : (1 + 2 * X : ℤ[X]) ^ l - (1 + 2 * X : ℤ[X]) ^ k =
      C ((2 : ℤ) ^ (s + 1) * (u : ℤ)) * (X + X ^ 2) +
        C ((2 : ℤ) ^ (s + 2)) * ((1 + 2 * X) ^ k * R + C (u : ℤ) * S * (X + X ^ 2)) := by
    rw [hl, pow_add, hR]
    have hmul : (1 + 2 * X : ℤ[X]) ^ k * C ((2 : ℤ) ^ (s + 1) * (u : ℤ)) =
        C ((2 : ℤ) ^ (s + 1) * (u : ℤ)) + C ((2 : ℤ) ^ (s + 2)) * (C (u : ℤ) * S) := by
      rw [hS]
      have h2p : C 2 * C ((2 : ℤ) ^ (s + 1) * (u : ℤ)) = C ((2 : ℤ) ^ (s + 2)) * C (u : ℤ) := by
        rw [← map_mul, ← map_mul]; congr 1; rw [pow_succ]; ring
      linear_combination S * h2p
    linear_combination (X + X ^ 2) * hmul
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff j) hdiff
  have hbin : ∀ m : ℕ, ((1 + 2 * X : ℤ[X]) ^ m).coeff j = (2 : ℤ) ^ j * (m.choose j : ℤ) := by
    intro m
    rw [add_comm, add_pow, finsetSum_coeff]
    have hterm : ∀ b ∈ range (m + 1),
        ((2 * X : ℤ[X]) ^ b * 1 ^ (m - b) * (m.choose b : ℤ[X])).coeff j =
        if b = j then (2 : ℤ) ^ b * (m.choose b : ℤ) else 0 := by
      intro b _
      rw [one_pow, mul_one, mul_pow, show (2 : ℤ[X]) = C 2 from rfl, ← C_pow,
        show (m.choose b : ℤ[X]) = C (m.choose b : ℤ) from by simp,
        mul_right_comm, ← map_mul, C_mul_X_pow_eq_monomial, coeff_monomial]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hjm
    · rfl
    · have hjgt : m < j := by rw [mem_range] at hjm; omega
      rw [Nat.choose_eq_zero_of_lt hjgt, Nat.cast_zero, mul_zero]
  rw [coeff_sub, hbin l, hbin k, coeff_add, coeff_C_mul, coeff_C_mul] at hcoeff
  have hA0 : ((X + X ^ 2 : ℤ[X])).coeff j = 0 := by
    rw [coeff_add, coeff_X, coeff_X_pow]
    split_ifs <;> omega
  rw [hA0, mul_zero, zero_add] at hcoeff
  have hsub : (2 : ℤ) ^ j * (l.choose j : ℤ) - (2 : ℤ) ^ j * (k.choose j : ℤ) =
      (2 : ℤ) ^ j * ((l.choose j : ℤ) - (k.choose j : ℤ)) := by ring
  rw [← hsub, hcoeff]
  exact dvd_mul_right _ _

-- =============================================================================
-- Part 2: Polynomials over Z2, Gauss lemma at 2, squarefreeness, and main proofs
-- =============================================================================

set_option maxHeartbeats 3000000 in
private theorem two_eq_zero_zmod2 : (2 : ZMod 2) = 0 := rfl

set_option maxHeartbeats 3000000 in
private theorem two_eq_zero_poly_zmod2 : (2 : (ZMod 2)[X]) = 0 := by
  rw [show (2 : (ZMod 2)[X]) = C 2 from rfl, two_eq_zero_zmod2, map_zero]

set_option maxHeartbeats 3000000 in
private theorem two_pow_eq_zero_zmod (e : ℕ) : (2 : ZMod (2 ^ e)) ^ e = 0 := by
  have h : ((2 ^ e : ℕ) : ZMod (2 ^ e)) = 0 := ZMod.natCast_self (2 ^ e)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

set_option maxHeartbeats 3000000 in
/-- Lift a polynomial `p : ℚ[X]` with all coefficients in `Z2` to `Z2[X]`. -/
private theorem liftWitness (p : ℚ[X]) (hp : ∀ i, p.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) :
    ∃ g : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X], g = ∑ i ∈ p.support, Polynomial.monomial i ⟨p.coeff i, hp i⟩ :=
  ⟨_, rfl⟩

set_option maxHeartbeats 3000000 in
private theorem coeff_liftZ2 (p : ℚ[X]) (hp : ∀ i, p.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) (i : ℕ) :
    (((fun p h => (liftWitness p h).choose) p hp).coeff i : ℚ) = p.coeff i := by
  dsimp only
  rw [(liftWitness p hp).choose_spec]
  rw [finsetSum_coeff]
  have : ∀ j ∈ p.support, (Polynomial.monomial j (⟨p.coeff j, hp j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec))).coeff i =
      if j = i then ⟨p.coeff j, hp j⟩ else 0 := fun j _ => coeff_monomial
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · simp only [Subring.coe_zero]
    exact (Polynomial.notMem_support_iff.mp hi).symm

set_option maxHeartbeats 3000000 in
private theorem map_subtype_liftZ2 (p : ℚ[X]) (hp : ∀ i, p.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) :
    ((fun p h => (liftWitness p h).choose) p hp).map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype = p := by
  ext i
  rw [coeff_map]
  exact coeff_liftZ2 p hp i

set_option maxHeartbeats 3000000 in
private theorem liftZ2_monic {p : ℚ[X]} (hp : ∀ i, p.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) (hm : p.Monic) :
    ((fun p h => (liftWitness p h).choose) p hp).Monic ∧ ((fun p h => (liftWitness p h).choose) p hp).natDegree = p.natDegree := by
  have hinj : Function.Injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype := Subtype.val_injective
  have hdeg : ((fun p h => (liftWitness p h).choose) p hp).natDegree = p.natDegree := by
    have h1 := natDegree_map_eq_of_injective hinj ((fun p h => (liftWitness p h).choose) p hp)
    rw [map_subtype_liftZ2 p hp] at h1
    exact h1.symm
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
  apply Subtype.ext
  simpa only [Subring.coe_one] using (coeff_liftZ2 p hp p.natDegree).trans hm.leadingCoeff

set_option maxHeartbeats 3000000 in
/-- Factor out the largest power of `2` from a nonzero `ℤ[X]` polynomial. -/
private theorem int_poly_extract_two (p : ℤ[X]) (hp : p ≠ 0) :
    ∃ (a : ℕ) (p0 : ℤ[X]), p = C ((2 : ℤ) ^ a) * p0 ∧
      p0.map (Int.castRingHom (ZMod 2)) ≠ 0 := by
  -- Induct on the 2-adic valuation of the first nonzero coefficient, bounded by p.coeff p.natDegree
  have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  -- Strong induction on (p.coeff p.natDegree).natAbs
  suffices ∀ (N : ℕ) (q : ℤ[X]), q ≠ 0 → (q.coeff q.natDegree).natAbs ≤ N →
      ∃ (a : ℕ) (q0 : ℤ[X]), q = C ((2 : ℤ) ^ a) * q0 ∧
        q0.map (Int.castRingHom (ZMod 2)) ≠ 0 by
    exact this _ p hp le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro q hq hN
    by_cases hmod : q.map (Int.castRingHom (ZMod 2)) ≠ 0
    · exact ⟨0, q, by simp, hmod⟩
    · push Not at hmod
      have hdvd2 : ∀ i, (2 : ℤ) ∣ q.coeff i := by
        intro i
        have h := congrArg (fun f => f.coeff i) hmod
        rw [coeff_map, coeff_zero] at h
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (q.coeff i) 2).mp h
      let q' : ℤ[X] := ∑ i ∈ q.support, Polynomial.monomial i (q.coeff i / 2)
      have hq_eq : q = C (2 : ℤ) * q' := by
        ext i
        rw [coeff_C_mul]
        dsimp [q']
        rw [finsetSum_coeff]
        have : ∀ j ∈ q.support, (Polynomial.monomial j (q.coeff j / 2)).coeff i =
            if j = i then q.coeff j / 2 else 0 := fun j _ => coeff_monomial
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        split_ifs with hi
        · exact (Int.mul_ediv_cancel' (hdvd2 i)).symm
        · rw [mul_zero]; exact Polynomial.notMem_support_iff.mp hi
      have hq'0 : q' ≠ 0 := by intro h0; rw [h0, mul_zero] at hq_eq; exact hq hq_eq
      have hdeg' : q'.natDegree = q.natDegree := by
        rw [hq_eq, natDegree_C_mul (by decide : (2 : ℤ) ≠ 0)]
      have hlc_eq : q.coeff q.natDegree = 2 * q'.coeff q'.natDegree := by
        have := congrArg (fun f => f.coeff q.natDegree) hq_eq
        simpa [hdeg', coeff_C_mul] using this
      have hlc_pos : 0 < (q.coeff q.natDegree).natAbs :=
        Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)
      have hlt : (q'.coeff q'.natDegree).natAbs < N := by
        have hna : (q.coeff q.natDegree).natAbs = 2 * (q'.coeff q'.natDegree).natAbs := by
          rw [hlc_eq, Int.natAbs_mul]; rfl
        omega
      obtain ⟨a, q0, hq0, hnz⟩ := ih (q'.coeff q'.natDegree).natAbs hlt q' hq'0 le_rfl
      refine ⟨a + 1, q0, ?_, hnz⟩
      rw [hq_eq, hq0, ← mul_assoc, ← map_mul, pow_succ']

set_option maxHeartbeats 3000000 in
/-- Clear all denominators of `p : ℚ[X]` by an explicit positive integer `d > 0`. -/
private theorem clear_rat_denoms (p : ℚ[X]) :
    ∃ (d : ℕ) (pz : ℤ[X]), 0 < d ∧
      pz.map (Int.castRingHom ℚ) = (d : ℚ) • p ∧
      (∀ i, p.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) → Odd d → Odd d) ∧
      ((∀ i, p.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) → Odd d) := by
  let d : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hd_dvd : ∀ i ∈ p.support, (p.coeff i).den ∣ d := fun i hi =>
    Finset.dvd_prod_of_mem (fun j => (p.coeff j).den) hi
  let pz : ℤ[X] := ∑ i ∈ p.support, Polynomial.monomial i ((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ))
  refine ⟨d, pz, hd_pos, ?_, fun _ _ h => h, fun hz => ?_⟩
  · ext i
    rw [coeff_map, coeff_smul, smul_eq_mul]
    have hpz_i : pz.coeff i = if i ∈ p.support then (p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ) else 0 := by
      rw [show pz = ∑ j ∈ p.support, Polynomial.monomial j ((p.coeff j).num * ((d / (p.coeff j).den : ℕ) : ℤ)) from rfl]
      rw [finsetSum_coeff]
      have : ∀ j ∈ p.support, (Polynomial.monomial j ((p.coeff j).num * ((d / (p.coeff j).den : ℕ) : ℤ))).coeff i =
          if j = i then (p.coeff j).num * ((d / (p.coeff j).den : ℕ) : ℤ) else 0 := fun j _ => coeff_monomial
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    rw [hpz_i]
    split_ifs with hi
    · simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
      have hdiv : ((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hd_dvd i hi)
      have hden0 : ((p.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff i).den_nz
      have hrat : p.coeff i = ((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ) := (Rat.num_div_den _).symm
      conv_rhs => rw [hrat]
      field_simp [hden0]
      linear_combination ((p.coeff i).num : ℚ) * hdiv
    · simp only [Int.coe_castRingHom, Int.cast_zero]
      rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
  · -- Product of odd numbers is odd
    have hprod : ∀ s : Finset ℕ, (∀ i ∈ s, Odd (p.coeff i).den) → Odd (∏ i ∈ s, (p.coeff i).den) := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert x s hx ih =>
        intro hs
        rw [Finset.prod_insert hx]
        exact (hs x (Finset.mem_insert_self x s)).mul
          (ih fun y hy => hs y (Finset.mem_insert_of_mem hy))
    exact hprod p.support (fun i _ => hz i)

set_option maxHeartbeats 3000000 in
/-- Write any positive natural `d` as `2^e * u` with `Odd u`. -/
private theorem nat_split_two (d : ℕ) (hd : 0 < d) :
    ∃ e u : ℕ, d = 2 ^ e * u ∧ Odd u := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h2 : Even d
    · obtain ⟨k, hk⟩ := h2
      have hk_pos : 0 < k := by omega
      have hk_lt : k < d := by omega
      obtain ⟨e, u, heu, hu⟩ := ih k hk_lt hk_pos
      exact ⟨e + 1, u, by rw [pow_succ', mul_assoc]; omega, hu⟩
    · exact ⟨0, d, by simp, Nat.not_even_iff_odd.mp h2⟩

set_option maxHeartbeats 3000000 in
/-- Gauss's lemma at `2` (generalized for primitive 2-integral divisor):
if `A * B = P` in `ℚ[X]`, `P` is `2`-integral (`∀ i, P.coeff i ∈ Z2`),
`A` lifts to `AZ : ℤ[X]` with `AZ.map (ZMod 2) ≠ 0` (`A = (1 / uA) • AZ` with `Odd uA`),
and `B` is MONIC, then `B` is `2`-integral! -/
private theorem monic_factor_mem_Z2_of_prim_left {A B P : ℚ[X]}
    (hAB : A * B = P) (hP : ∀ i, P.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) (hB_monic : B.Monic)
    {AZ : ℤ[X]} {uA : ℕ} (_huA : Odd uA) (hA_eq : AZ.map (Int.castRingHom ℚ) = (uA : ℚ) • A)
    (hAZ_mod2 : AZ.map (Int.castRingHom (ZMod 2)) ≠ 0) :
    ∀ i, B.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  obtain ⟨dP, PZ, _, hPZ, _, hP_odd⟩ := clear_rat_denoms P
  have hdP_odd : Odd dP := hP_odd hP
  obtain ⟨dB, BZ, hdB_pos, hBZ, _, _⟩ := clear_rat_denoms B
  have hBZ_ne : BZ ≠ 0 := by
    intro h0
    have h1 := hBZ
    rw [h0, Polynomial.map_zero] at h1
    have hB0 : B = 0 := (smul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hdB_pos.ne')
    exact hB_monic.ne_zero hB0
  obtain ⟨eB, uB, hdB_eq, huB_odd⟩ := nat_split_two dB hdB_pos
  obtain ⟨aB, B0, hBZ_eq, hB0_mod2⟩ := int_poly_extract_two BZ hBZ_ne
  -- Since B is monic, BZ.coeff B.natDegree = dB, so 2^aB ∣ dB -> aB ≤ eB
  have haB_le : aB ≤ eB := by
    have hlc_Q : (BZ.coeff B.natDegree : ℚ) = (dB : ℚ) := by
      have h := congrArg (fun f => f.coeff B.natDegree) hBZ
      rw [coeff_map, coeff_smul, smul_eq_mul, ← Polynomial.leadingCoeff, hB_monic.leadingCoeff, mul_one] at h
      simpa using h
    have hlc_Z : BZ.coeff B.natDegree = (dB : ℤ) := by exact_mod_cast hlc_Q
    have hdvd : (2 : ℤ) ^ aB ∣ (dB : ℤ) := by
      rw [← hlc_Z, hBZ_eq, coeff_C_mul]
      exact dvd_mul_right _ _
    have hdvdN : 2 ^ aB ∣ dB := by exact_mod_cast hdvd
    rw [hdB_eq] at hdvdN
    have hcop : Nat.Coprime (2 ^ aB) uB := (Nat.coprime_two_left.mpr huB_odd).pow_left aB
    have hpow : 2 ^ aB ∣ 2 ^ eB := hcop.dvd_of_dvd_mul_right hdvdN
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hpow
  -- Polynomial identity in ℤ[X]: C dP * AZ * BZ = C (uA * dB) * PZ
  have hEqQ : (C (dP : ℤ) * AZ * BZ).map (Int.castRingHom ℚ) =
      (C ((uA * dB : ℕ) : ℤ) * PZ).map (Int.castRingHom ℚ) := by
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, hA_eq, hBZ, hPZ]
    rw [← hAB]
    simp only [smul_eq_C_mul, Nat.cast_mul, map_mul]
    ring
  have hEqZ : C (dP : ℤ) * AZ * BZ = C ((uA * dB : ℕ) : ℤ) * PZ :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hEqQ
  -- If aB < eB, divide by 2^aB and reduce mod 2 -> contradiction!
  have haB_eq : aB = eB := by
    by_contra hne
    have hlt : aB < eB := lt_of_le_of_ne haB_le hne
    have hsplit : (uA * dB : ℤ) = (2 : ℤ) ^ aB * ((2 : ℤ) ^ (eB - aB) * (uA * uB : ℤ)) := by
      have : (dB : ℤ) = (2 : ℤ) ^ aB * ((2 : ℤ) ^ (eB - aB) * (uB : ℤ)) := by
        have h1 : (dB : ℤ) = (2 : ℤ) ^ eB * (uB : ℤ) := by exact_mod_cast hdB_eq
        rw [h1, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
      linear_combination (uA : ℤ) * this
    rw [hBZ_eq, Nat.cast_mul, hsplit] at hEqZ
    have hcancel : C (dP : ℤ) * AZ * B0 =
        C ((2 : ℤ) ^ (eB - aB) * (uA * uB : ℤ)) * PZ := by
      apply mul_left_cancel₀ (show C ((2 : ℤ) ^ aB) ≠ 0 by simp)
      have h1 : C ((2 : ℤ) ^ aB) * (C (dP : ℤ) * AZ * B0) = C (dP : ℤ) * AZ * (C ((2 : ℤ) ^ aB) * B0) := by
        ring
      have h2 : C ((2 : ℤ) ^ aB) * (C ((2 : ℤ) ^ (eB - aB) * (uA * uB : ℤ)) * PZ) =
          C ((2 : ℤ) ^ aB * ((2 : ℤ) ^ (eB - aB) * (uA * uB : ℤ))) * PZ := by
        rw [← mul_assoc, ← map_mul]
      rw [h1, h2]
      exact hEqZ
    have hmod2 := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) hcancel
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat] at hmod2
    have h2zero : ((2 : ZMod 2) ^ (eB - aB)) = 0 := by rw [two_eq_zero_zmod2, zero_pow (by omega)]
    rw [h2zero, zero_mul, map_zero, zero_mul] at hmod2
    have hdP_nz : (C (dP : ZMod 2) : (ZMod 2)[X]) ≠ 0 := by
      intro h0
      have hc : (dP : ZMod 2) = 0 := by simpa using congrArg (fun f => f.coeff 0) h0
      have hdvd2 : 2 ∣ dP := (ZMod.natCast_eq_zero_iff dP 2).mp hc
      obtain ⟨m, hm⟩ := hdP_odd
      omega
    have hprod_nz : C (dP : ZMod 2) * AZ.map (Int.castRingHom (ZMod 2)) *
        B0.map (Int.castRingHom (ZMod 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hdP_nz hAZ_mod2) hB0_mod2
    exact hprod_nz (by simpa using hmod2)
  -- Now aB = eB, so B.coeff i = B0.coeff i / uB ∈ Z2!
  intro i
  have hci : (dB : ℚ) * B.coeff i = ((2 : ℤ) ^ aB : ℚ) * (B0.coeff i : ℚ) := by
    have h := congrArg (fun f => f.coeff i) hBZ
    rw [coeff_map, coeff_smul, smul_eq_mul, hBZ_eq, coeff_C_mul, Int.coe_castRingHom] at h
    push_cast at h
    exact h.symm
  have hdB_cast : (dB : ℚ) = ((2 : ℤ) ^ aB : ℚ) * (uB : ℚ) := by
    rw [haB_eq]; exact_mod_cast hdB_eq
  rw [hdB_cast] at hci
  have h2ne : ((2 : ℤ) ^ aB : ℚ) ≠ 0 := by positivity
  have huB_ne : (uB : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at huB_odd)
  have hBi : B.coeff i = (B0.coeff i : ℚ) / ((uB : ℤ) : ℚ) := by
    have hmul : (uB : ℚ) * B.coeff i = (B0.coeff i : ℚ) :=
      mul_left_cancel₀ h2ne (by linear_combination hci)
    rw [eq_div_iff (by exact_mod_cast huB_ne), mul_comm]
    exact_mod_cast hmul
  rw [hBi]
  exact div_odd_mem_Z2 (intCast_mem_Z2 _) (by simpa using huB_odd)

set_option maxHeartbeats 3000000 in
/-- Specialized Gauss lemma at `2`: if `H` is monic and `H ∣ P` where `P` is MONIC and `2`-integral,
then `H` is `2`-integral! -/
private theorem monic_dvd_monic_Z2 {H P : ℚ[X]} (hH : H.Monic) (hP : P.Monic)
    (hPZ : ∀ i, P.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) (hdvd : H ∣ P) : ∀ i, H.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_monic : Q.Monic := by
    have hlc : H.leadingCoeff * Q.leadingCoeff = P.leadingCoeff := by
      rw [← leadingCoeff_mul, ← hQ]
    rw [hH.leadingCoeff, hP.leadingCoeff, one_mul] at hlc
    exact hlc
  obtain ⟨dH, HZ, hdH_pos, hHZ, _, _⟩ := clear_rat_denoms H
  obtain ⟨dQ, QZ, hdQ_pos, hQZ, _, _⟩ := clear_rat_denoms Q
  obtain ⟨dP, PZ, _, hPZ_eq, _, hP_odd⟩ := clear_rat_denoms P
  have hdP_odd : Odd dP := hP_odd hPZ
  have hHZ_ne : HZ ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hHZ
    exact hH.ne_zero ((smul_eq_zero.mp hHZ.symm).resolve_left (Nat.cast_ne_zero.mpr hdH_pos.ne'))
  have hQZ_ne : QZ ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hQZ
    exact hQ_monic.ne_zero ((smul_eq_zero.mp hQZ.symm).resolve_left (Nat.cast_ne_zero.mpr hdQ_pos.ne'))
  obtain ⟨eH, uH, hdH_eq, huH_odd⟩ := nat_split_two dH hdH_pos
  obtain ⟨eQ, uQ, hdQ_eq, huQ_odd⟩ := nat_split_two dQ hdQ_pos
  obtain ⟨aH, H0, hHZ_eq, hH0_mod2⟩ := int_poly_extract_two HZ hHZ_ne
  obtain ⟨aQ, Q0, hQZ_eq, hQ0_mod2⟩ := int_poly_extract_two QZ hQZ_ne
  have haH_le : aH ≤ eH := by
    have hlc_Q : (HZ.coeff H.natDegree : ℚ) = (dH : ℚ) := by
      have h := congrArg (fun f => f.coeff H.natDegree) hHZ
      rw [coeff_map, coeff_smul, smul_eq_mul, ← Polynomial.leadingCoeff, hH.leadingCoeff, mul_one] at h
      simpa using h
    have hlc_Z : HZ.coeff H.natDegree = (dH : ℤ) := by exact_mod_cast hlc_Q
    have hdvd : (2 : ℤ) ^ aH ∣ (dH : ℤ) := by rw [← hlc_Z, hHZ_eq, coeff_C_mul]; exact dvd_mul_right _ _
    have hdvdN : 2 ^ aH ∣ dH := by exact_mod_cast hdvd
    rw [hdH_eq] at hdvdN
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((Nat.coprime_two_left.mpr huH_odd).pow_left aH).dvd_of_dvd_mul_right hdvdN)
  have haQ_le : aQ ≤ eQ := by
    have hlc_Q : (QZ.coeff Q.natDegree : ℚ) = (dQ : ℚ) := by
      have h := congrArg (fun f => f.coeff Q.natDegree) hQZ
      rw [coeff_map, coeff_smul, smul_eq_mul, ← Polynomial.leadingCoeff, hQ_monic.leadingCoeff, mul_one] at h
      simpa using h
    have hlc_Z : QZ.coeff Q.natDegree = (dQ : ℤ) := by exact_mod_cast hlc_Q
    have hdvd : (2 : ℤ) ^ aQ ∣ (dQ : ℤ) := by rw [← hlc_Z, hQZ_eq, coeff_C_mul]; exact dvd_mul_right _ _
    have hdvdN : 2 ^ aQ ∣ dQ := by exact_mod_cast hdvd
    rw [hdQ_eq] at hdvdN
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((Nat.coprime_two_left.mpr huQ_odd).pow_left aQ).dvd_of_dvd_mul_right hdvdN)
  have hEqQ : (C (dP : ℤ) * HZ * QZ).map (Int.castRingHom ℚ) =
      (C ((dH * dQ : ℕ) : ℤ) * PZ).map (Int.castRingHom ℚ) := by
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, hHZ, hQZ, hPZ_eq]
    rw [hQ]; simp only [smul_eq_C_mul, Nat.cast_mul, map_mul]; ring
  have hEqZ : C (dP : ℤ) * HZ * QZ = C ((dH * dQ : ℕ) : ℤ) * PZ :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hEqQ
  have haH_eq : aH = eH := by
    by_contra hne
    have hlt : aH + aQ < eH + eQ := by omega
    have hsplit : ((dH * dQ : ℕ) : ℤ) =
        (2 : ℤ) ^ (aH + aQ) * ((2 : ℤ) ^ (eH + eQ - (aH + aQ)) * (uH * uQ : ℤ)) := by
      have h1 : ((dH * dQ : ℕ) : ℤ) = (2 : ℤ) ^ (eH + eQ) * (uH * uQ : ℤ) := by
        rw [hdH_eq, hdQ_eq]; push_cast; rw [pow_add]; ring
      rw [h1, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]; ring
    rw [hHZ_eq, hQZ_eq, hsplit] at hEqZ
    have hcancel : C (dP : ℤ) * H0 * Q0 =
        C ((2 : ℤ) ^ (eH + eQ - (aH + aQ)) * (uH * uQ : ℤ)) * PZ := by
      apply mul_left_cancel₀ (show C ((2 : ℤ) ^ (aH + aQ)) ≠ 0 by simp)
      have h1 : C ((2 : ℤ) ^ (aH + aQ)) * (C (dP : ℤ) * H0 * Q0) =
          C (dP : ℤ) * (C ((2 : ℤ) ^ aH) * H0) * (C ((2 : ℤ) ^ aQ) * Q0) := by
        rw [pow_add, map_mul]; ring
      have h2 : C ((2 : ℤ) ^ (aH + aQ)) * (C ((2 : ℤ) ^ (eH + eQ - (aH + aQ)) * (uH * uQ : ℤ)) * PZ) =
          C ((2 : ℤ) ^ (aH + aQ) * ((2 : ℤ) ^ (eH + eQ - (aH + aQ)) * (uH * uQ : ℤ))) * PZ := by
        rw [← mul_assoc, ← map_mul]
      rw [h1, h2]; exact hEqZ
    have hmod2 := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) hcancel
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat] at hmod2
    have h2zero : ((2 : ZMod 2) ^ (eH + eQ - (aH + aQ))) = 0 := by rw [two_eq_zero_zmod2, zero_pow (by omega)]
    rw [h2zero, zero_mul, map_zero, zero_mul] at hmod2
    have hdP_nz : (C (dP : ZMod 2) : (ZMod 2)[X]) ≠ 0 := by
      intro h0
      have hc : (dP : ZMod 2) = 0 := by simpa using congrArg (fun f => f.coeff 0) h0
      have hdvd2 : 2 ∣ dP := (ZMod.natCast_eq_zero_iff dP 2).mp hc
      obtain ⟨m, hm⟩ := hdP_odd; omega
    exact mul_ne_zero (mul_ne_zero hdP_nz hH0_mod2) hQ0_mod2 (by simpa using hmod2)
  intro i
  have hci : (dH : ℚ) * H.coeff i = ((2 : ℤ) ^ aH : ℚ) * (H0.coeff i : ℚ) := by
    have h := congrArg (fun f => f.coeff i) hHZ
    rw [coeff_map, coeff_smul, smul_eq_mul, hHZ_eq, coeff_C_mul, Int.coe_castRingHom] at h
    push_cast at h; exact h.symm
  have hdH_cast : (dH : ℚ) = ((2 : ℤ) ^ aH : ℚ) * (uH : ℚ) := by
    rw [haH_eq]; exact_mod_cast hdH_eq
  rw [hdH_cast] at hci
  have h2ne : ((2 : ℤ) ^ aH : ℚ) ≠ 0 := by positivity
  have huH_ne : (uH : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at huH_odd)
  have hHi : H.coeff i = (H0.coeff i : ℚ) / ((uH : ℤ) : ℚ) := by
    have hmul : (uH : ℚ) * H.coeff i = (H0.coeff i : ℚ) :=
      mul_left_cancel₀ h2ne (by linear_combination hci)
    rw [eq_div_iff (by exact_mod_cast huH_ne), mul_comm]; exact_mod_cast hmul
  rw [hHi]
  exact div_odd_mem_Z2 (intCast_mem_Z2 _) (by simpa using huH_odd)

set_option maxHeartbeats 3000000 in
/-- For every `n : ℕ`, `2 • Polynomial.bernoulli n` has all coefficients in `Z2`. -/
private theorem two_smul_bernoulli_mem_Z2 (n : ℕ) (i : ℕ) :
    ((2 : ℚ) • Polynomial.bernoulli n).coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  rw [bernoulli_duplication_sum n, finsetSum_coeff]
  refine (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).sum_mem fun j hj => ?_
  rw [coeff_smul, smul_eq_mul]
  have hcoef : (2 : ℚ) ^ j * _root_.bernoulli j * (n.choose j : ℚ) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
    rcases j with _ | j
    · simp [Subring.copy]
    · have : (2 : ℚ) ^ (j + 1) * _root_.bernoulli (j + 1) * (n.choose (j + 1) : ℚ) =
          (2 : ℚ) ^ j * ((2 : ℚ) * _root_.bernoulli (j + 1)) * (n.choose (j + 1) : ℚ) := by
        rw [pow_succ]; ring
      rw [this]
      exact (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) j) (two_mul_bernoulli_mem_Z2 (j + 1)))
        (natCast_mem_Z2 _)
  have hpoly : ((X ^ (n - j) + (X + 1) ^ (n - j) : ℚ[X]).coeff i) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
    have hlift : ((X ^ (n - j) + (X + 1) ^ (n - j) : ℤ[X]).map (Int.castRingHom ℚ)) =
        (X ^ (n - j) + (X + 1) ^ (n - j) : ℚ[X]) := by simp
    rw [← hlift, coeff_map]
    exact intCast_mem_Z2 _
  exact (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem hcoef hpoly

set_option maxHeartbeats 3000000 in
private theorem dup_coeff_mem_Z2 (m j : ℕ) :
    (2 : ℚ) ^ j * _root_.bernoulli j * (m.choose j : ℚ) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  rcases j with _ | j
  · simp [Subring.copy]
  · have : (2 : ℚ) ^ (j + 1) * _root_.bernoulli (j + 1) * (m.choose (j + 1) : ℚ) =
        (2 : ℚ) ^ j * ((2 : ℚ) * _root_.bernoulli (j + 1)) * (m.choose (j + 1) : ℚ) := by
      rw [pow_succ]; ring
    rw [this]
    exact (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) j)
      (two_mul_bernoulli_mem_Z2 (j + 1))) (natCast_mem_Z2 _)

set_option maxHeartbeats 3000000 in
private theorem dup_coeff_diff_mem_Z2 (k l j : ℕ) :
    (2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  have : (2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)) =
      (2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ) -
      (2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ) := by ring
  rw [this]
  exact (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).sub_mem (dup_coeff_mem_Z2 l j) (dup_coeff_mem_Z2 k j)

set_option maxHeartbeats 3000000 in
/-- For odd `k ≥ 3`, `X * (X - 1) * (X - C (1/2))` divides `Polynomial.bernoulli k` in `ℚ[X]`,
and the quotient `R_odd k` is monic and `2`-integral with `R_odd k mod 2 = X^(k-2) + (X+1)^(k-2)`. -/
private theorem bernoulli_odd_factor_Z2 (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    ∃ (R : ℚ[X]),
      Polynomial.bernoulli k = X * (X - 1) * (X - C (1 / 2 : ℚ)) * R ∧
      R.Monic ∧
      (∀ i, R.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) := by
  have hk_ne1 : k ≠ 1 := by omega
  have hBk0 : _root_.bernoulli k = 0 := bernoulli_eq_zero_of_odd hodd (by omega)
  have hroot0 : (Polynomial.bernoulli k).eval 0 = 0 := by rw [bernoulli_eval_zero, hBk0]
  have hroot1 : (Polynomial.bernoulli k).eval 1 = 0 := by
    rw [bernoulli_eval_one, ← bernoulli_eq_bernoulli'_of_ne_one hk_ne1, hBk0]
  have hroothalf : (Polynomial.bernoulli k).eval (1 / 2 : ℚ) = 0 := by
    have hsym := bernoulli_eval_one_sub k (1 / 2 : ℚ)
    have h12 : (1 : ℚ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, hodd.neg_one_pow] at hsym
    linarith
  have hdvd0 : (X : ℚ[X]) ∣ Polynomial.bernoulli k := by
    simpa [sub_zero] using Polynomial.dvd_iff_isRoot.mpr hroot0
  have hdvd1 : (X - 1 : ℚ[X]) ∣ Polynomial.bernoulli k := by
    simpa [map_one] using Polynomial.dvd_iff_isRoot.mpr hroot1
  have hdvdh : (X - C (1 / 2 : ℚ) : ℚ[X]) ∣ Polynomial.bernoulli k :=
    Polynomial.dvd_iff_isRoot.mpr hroothalf
  have hC2half : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
  have hC2 : C (2 : ℚ) = (2 : ℚ[X]) := map_ofNat C 2
  have hcop01 : IsCoprime (X : ℚ[X]) (X - 1) := ⟨1, -1, by ring⟩
  have hcop0h : IsCoprime (X : ℚ[X]) (X - C (1 / 2 : ℚ)) := ⟨C 2, -C 2, by
    calc C (2 : ℚ) * X + (-C (2 : ℚ)) * (X - C (1 / 2 : ℚ))
        = C (2 : ℚ) * C (1 / 2 : ℚ) := by ring
      _ = 1 := hC2half⟩
  have hcop1h : IsCoprime (X - 1 : ℚ[X]) (X - C (1 / 2 : ℚ)) := ⟨-C 2, C 2, by
    calc (-C (2 : ℚ)) * (X - 1) + C (2 : ℚ) * (X - C (1 / 2 : ℚ))
        = C (2 : ℚ) - C (2 : ℚ) * C (1 / 2 : ℚ) := by ring
      _ = (2 : ℚ[X]) - 1 := by rw [hC2half, hC2]
      _ = 1 := by ring⟩
  have hdvd_all : (X * (X - 1) * (X - C (1 / 2 : ℚ))) ∣ Polynomial.bernoulli k :=
    (IsCoprime.mul_left hcop0h hcop1h).mul_dvd (hcop01.mul_dvd hdvd0 hdvd1) hdvdh
  obtain ⟨R, hR⟩ := hdvd_all
  have hBk_monic : (Polynomial.bernoulli k).Monic := by
    have hdeg : (Polynomial.bernoulli k).natDegree = k := by
      apply le_antisymm
      · rw [Polynomial.bernoulli]
        exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le k j)
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [coeff_bernoulli, if_pos le_rfl, Nat.sub_self, _root_.bernoulli_zero, Nat.choose_self]
        norm_num
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, coeff_bernoulli, if_pos le_rfl,
      Nat.sub_self, _root_.bernoulli_zero, Nat.choose_self]
    norm_num
  have hfac_monic : (X * (X - 1) * (X - C (1 / 2 : ℚ)) : ℚ[X]).Monic := by
    have h1 : (X - 1 : ℚ[X]).Monic := by simpa only [map_one] using monic_X_sub_C (1 : ℚ)
    exact (monic_X.mul h1).mul (monic_X_sub_C (1 / 2 : ℚ))
  have hR_monic : R.Monic := by
    have hlc : (X * (X - 1) * (X - C (1 / 2 : ℚ)) : ℚ[X]).leadingCoeff * R.leadingCoeff =
        (Polynomial.bernoulli k).leadingCoeff := by
      rw [← leadingCoeff_mul, ← hR]
    rw [hfac_monic.leadingCoeff, hBk_monic.leadingCoeff, one_mul] at hlc
    exact hlc
  have h2R : (X * (X - 1) * (2 * X - 1) : ℚ[X]) * R = (2 : ℚ) • Polynomial.bernoulli k := by
    rw [hR, smul_eq_C_mul]
    have : C (2 : ℚ) * (X * (X - 1) * (X - C (1 / 2 : ℚ))) = X * (X - 1) * (2 * X - 1) := by
      calc C (2 : ℚ) * (X * (X - 1) * (X - C (1 / 2 : ℚ)))
          = X * (X - 1) * (C (2 : ℚ) * X - C (2 : ℚ) * C (1 / 2 : ℚ)) := by ring
        _ = X * (X - 1) * (2 * X - 1) := by rw [hC2half, hC2]
    rw [← mul_assoc, this]
  have hRZ : ∀ i, R.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
    have hAZ_mod2 : ((X * (X - 1) * (2 * X - 1) : ℤ[X]).map (Int.castRingHom (ZMod 2))) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun f => f.coeff 2) h0
      have h2m : ((2 : ℤ[X]).map (Int.castRingHom (ZMod 2))) = 0 := by
        rw [← map_ofNat C 2, Polynomial.map_C]; simp [two_eq_zero_zmod2]
      simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_one, h2m,
        zero_mul, zero_sub, coeff_zero] at h1
      have h2 : ((X * (X - 1) * (-1) : (ZMod 2)[X])) = X ^ 2 + X := by
        have h2z : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly_zmod2
        have hneg : ∀ p : (ZMod 2)[X], -p = p := fun p => by
          rw [neg_eq_iff_add_eq_zero, ← two_mul, h2z, zero_mul]
        rw [hneg, mul_one, sub_eq_add_neg, hneg]
        ring
      rw [h2] at h1
      have hcoef2 : ((X ^ 2 + X : (ZMod 2)[X])).coeff 2 = 1 := by
        simp [coeff_X_pow, coeff_X]
      rw [hcoef2] at h1
      exact one_ne_zero h1
    have hAZ_Q : ((X * (X - 1) * (2 * X - 1) : ℤ[X]).map (Int.castRingHom ℚ)) =
        ((1 : ℕ) : ℚ) • (X * (X - 1) * (2 * X - 1)) := by
      have h2Q : ((2 : ℤ[X]).map (Int.castRingHom ℚ)) = (2 : ℚ[X]) := by
        rw [← map_ofNat C 2, Polynomial.map_C, map_ofNat]
        exact map_ofNat C 2
      rw [Nat.cast_one, one_smul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
        Polynomial.map_sub, Polynomial.map_mul, map_X, Polynomial.map_one, h2Q]
    exact monic_factor_mem_Z2_of_prim_left h2R (two_smul_bernoulli_mem_Z2 k) hR_monic
      (uA := 1) odd_one hAZ_Q hAZ_mod2
  exact ⟨R, hR, hR_monic, hRZ⟩

set_option maxHeartbeats 3000000 in
/-- For odd `k ≥ 3`, `X * (X - 1) * (X - C (1/2))` divides `Polynomial.bernoulli k` in `ℚ[X]`,
and the quotient `R_odd k` is monic and `2`-integral with `R_odd k mod 2 = X^(k-2) + (X+1)^(k-2)`. -/
private theorem bernoulli_odd_factor (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    ∃ (R : ℚ[X]) (hRZ : ∀ i, R.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)),
      Polynomial.bernoulli k = X * (X - 1) * (X - C (1 / 2 : ℚ)) * R ∧
      R.Monic ∧
      ((fun p h => (liftWitness p h).choose) R hRZ).map ((fun e => (residueWitness e).choose) 1) = (X ^ (k - 2) + (X + 1) ^ (k - 2) : (ZMod 2)[X]) := by
  obtain ⟨R, hR, hR_monic, hRZ⟩ := bernoulli_odd_factor_Z2 k hk hodd
  have h2R : (X * (X - 1) * (2 * X - 1) : ℚ[X]) * R = (2 : ℚ) • Polynomial.bernoulli k := by
    rw [hR, smul_eq_C_mul]
    have hC2half : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
    have hC2 : C (2 : ℚ) = (2 : ℚ[X]) := map_ofNat C 2
    have : C (2 : ℚ) * (X * (X - 1) * (X - C (1 / 2 : ℚ))) = X * (X - 1) * (2 * X - 1) := by
      calc C (2 : ℚ) * (X * (X - 1) * (X - C (1 / 2 : ℚ)))
          = X * (X - 1) * (C (2 : ℚ) * X - C (2 : ℚ) * C (1 / 2 : ℚ)) := by ring
        _ = X * (X - 1) * (2 * X - 1) := by rw [hC2half, hC2]
    rw [← mul_assoc, this]
  -- Compute R mod 2 = X^(k-2) + (X+1)^(k-2)
  have hR_mod2 : ((fun p h => (liftWitness p h).choose) R hRZ).map ((fun e => (residueWitness e).choose) 1) = (X ^ (k - 2) + (X + 1) ^ (k - 2) : (ZMod 2)[X]) := by
    have hmul_Z2 : (X * (X - 1) * (2 * X - 1) : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X]) * (fun p h => (liftWitness p h).choose) R hRZ =
        (fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli k) (two_smul_bernoulli_mem_Z2 k) := by
      apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
      have h2Q : ((2 : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X]).map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype) = (2 : ℚ[X]) := by
        rw [← map_ofNat C 2, Polynomial.map_C, map_ofNat, map_ofNat]
      rw [Polynomial.map_mul, map_subtype_liftZ2, map_subtype_liftZ2, ← h2R,
        Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub,
        Polynomial.map_mul, map_X, Polynomial.map_one, h2Q]
    have hmap := congrArg (Polynomial.map ((fun e => (residueWitness e).choose) 1)) hmul_Z2
    have hlhs : ((X * (X - 1) * (2 * X - 1) : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X]).map ((fun e => (residueWitness e).choose) 1)) = (X * (X + 1) : (ZMod 2)[X]) := by
      have h2m : ((2 : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X]).map ((fun e => (residueWitness e).choose) 1)) = 0 := by
        rw [← map_ofNat C 2, Polynomial.map_C,
          show (2 : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = ⟨(2 : ℚ), natCast_mem_Z2 2⟩ from Subtype.ext rfl, red_two 1]
        have : (2 : ZMod (2 ^ 1)) = 0 := by simpa using two_pow_eq_zero_zmod 1
        rw [this, map_zero]
      simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_one, h2m,
        zero_mul, zero_sub]
      have h2z : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly_zmod2
      have hneg : ∀ p : (ZMod 2)[X], -p = p := fun p => by
        rw [neg_eq_iff_add_eq_zero, ← two_mul, h2z, zero_mul]
      change (X * (X - 1) * (-1) : (ZMod 2)[X]) = X * (X + 1)
      rw [hneg, mul_one, sub_eq_add_neg, hneg]
    have hrhs : ((fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli k) (two_smul_bernoulli_mem_Z2 k)).map ((fun e => (residueWitness e).choose) 1) =
        (X * (X + 1) * (X ^ (k - 2) + (X + 1) ^ (k - 2)) : (ZMod 2)[X]) := by
      have hsum_Z2 : (fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli k) (two_smul_bernoulli_mem_Z2 k) =
          ∑ j ∈ range (k + 1),
            C (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) *
            (X ^ (k - j) + (X + 1) ^ (k - j)) := by
        apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
        rw [map_subtype_liftZ2, bernoulli_duplication_sum k, Polynomial.map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [smul_eq_C_mul]; ring
      rw [hsum_Z2, Polynomial.map_sum]
      have hge2 : ∀ j ∈ range (k + 1), 2 ≤ j →
          (C (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) *
            (X ^ (k - j) + (X + 1) ^ (k - j))).map ((fun e => (residueWitness e).choose) 1) = 0 := by
        intro j _ hj2
        rw [Polynomial.map_mul, Polynomial.map_C]
        have hzero : (fun e => (residueWitness e).choose) 1 ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ = 0 := by
          have hfact : (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
              ⟨(2 : ℚ), natCast_mem_Z2 2⟩ *
              ⟨(2 : ℚ) ^ (j - 2) * ((2 : ℚ) * _root_.bernoulli j) * (k.choose j : ℚ),
                (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) _) (two_mul_bernoulli_mem_Z2 j))
                  (natCast_mem_Z2 _)⟩ := by
            apply Subtype.ext
            simp only [Subring.coe_mul]
            have hpow : (2 : ℚ) ^ j = 2 * ((2 : ℚ) ^ (j - 2) * 2) := by
              have hje : j = (j - 2) + 2 := by omega
              conv_lhs => rw [hje]
              rw [pow_add]; ring
            rw [hpow]; ring
          rw [hfact, map_mul, red_two 1]
          have : (2 : ZMod (2 ^ 1)) = 0 := by simpa using two_pow_eq_zero_zmod 1
          rw [this, zero_mul]
        rw [hzero, map_zero, zero_mul]
      rw [← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : 0 < k + 1))]
      have h1mem : 1 ∈ (range (k + 1)).erase 0 := by simp; omega
      rw [← Finset.add_sum_erase _ _ h1mem]
      have hrest : ∑ j ∈ ((range (k + 1)).erase 0).erase 1,
          (C (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) *
            (X ^ (k - j) + (X + 1) ^ (k - j))).map ((fun e => (residueWitness e).choose) 1) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [mem_erase, mem_range] at hj
        exact hge2 j (mem_range.mpr hj.2.2) (by omega)
      rw [hrest, add_zero]
      have hj0 : (fun e => (residueWitness e).choose) 1 ⟨(2 : ℚ) ^ 0 * _root_.bernoulli 0 * (k.choose 0 : ℚ), dup_coeff_mem_Z2 k 0⟩ = 1 := by
        have : (⟨(2 : ℚ) ^ 0 * _root_.bernoulli 0 * (k.choose 0 : ℚ), dup_coeff_mem_Z2 k 0⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = 1 := by
          apply Subtype.ext; simp
        rw [this, map_one]
      have hj1 : (fun e => (residueWitness e).choose) 1 ⟨(2 : ℚ) ^ 1 * _root_.bernoulli 1 * (k.choose 1 : ℚ), dup_coeff_mem_Z2 k 1⟩ = 1 := by
        have hval : (⟨(2 : ℚ) ^ 1 * _root_.bernoulli 1 * (k.choose 1 : ℚ), dup_coeff_mem_Z2 k 1⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
            -⟨(k : ℚ), natCast_mem_Z2 k⟩ := by
          apply Subtype.ext; simp [_root_.bernoulli_one]; ring
        rw [hval, map_neg, red_natCast 1 k]
        obtain ⟨m, hm⟩ := hodd
        rw [hm]; push_cast
        have h2 : (2 : ZMod (2 ^ 1)) = 0 := by simpa using two_pow_eq_zero_zmod 1
        have hm1 : (-1 : ZMod (2 ^ 1)) = 1 := by
          rw [neg_eq_iff_add_eq_zero]; simpa [one_add_one_eq_two] using h2
        rw [h2, zero_mul, zero_add, hm1]
      have hX1 : ((X + 1 : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X]).map ((fun e => (residueWitness e).choose) 1)) = X + 1 := by simp
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_pow, map_X, hX1, hj0, map_one, one_mul,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_pow, map_X, hX1, hj1, map_one, one_mul, Nat.sub_zero]
      have hk2 : k - 1 = (k - 2) + 1 := by omega
      have hk1 : k = (k - 2) + 2 := by omega
      rw [hk2]
      conv_lhs => arg 1; rw [hk1]
      have h2z : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly_zmod2
      change (X ^ (k - 2 + 2) + (X + 1) ^ (k - 2 + 2) + (X ^ (k - 2 + 1) + (X + 1) ^ (k - 2 + 1)) : (ZMod 2)[X]) =
        X * (X + 1) * (X ^ (k - 2) + (X + 1) ^ (k - 2))
      calc
        X ^ (k - 2 + 2) + (X + 1) ^ (k - 2 + 2) + (X ^ (k - 2 + 1) + (X + 1) ^ (k - 2 + 1))
            = X ^ (k - 2) * (X ^ 2 + X) + (X + 1) ^ (k - 2) * ((X + 1) ^ 2 + (X + 1)) := by
              rw [pow_add, pow_add, pow_add, pow_add]; ring
        _ = X ^ (k - 2) * (X * (X + 1)) + (X + 1) ^ (k - 2) * (X * (X + 1)) := by
              have h1 : (X + 1 : (ZMod 2)[X]) ^ 2 + (X + 1) = X * (X + 1) := by
                have : (X + 1 : (ZMod 2)[X]) ^ 2 + (X + 1) - X * (X + 1) = 2 * (X + 1) := by ring
                rw [h2z, zero_mul] at this
                exact sub_eq_zero.mp this
              rw [h1]; ring
        _ = X * (X + 1) * (X ^ (k - 2) + (X + 1) ^ (k - 2)) := by ring
    rw [Polynomial.map_mul, hlhs, hrhs] at hmap
    have hXne : (X * (X + 1) : (ZMod 2)[X]) ≠ 0 :=
      mul_ne_zero X_ne_zero (by
        intro h0
        have h1 := congrArg (fun f => f.coeff 1) h0
        simp [coeff_one] at h1)
    have hmap2 : (X * (X + 1) : (ZMod 2)[X]) * (((fun p h => (liftWitness p h).choose) R hRZ).map ((fun e => (residueWitness e).choose) 1) : (ZMod 2)[X]) =
        (X * (X + 1) : (ZMod 2)[X]) * (X ^ (k - 2) + (X + 1) ^ (k - 2)) := hmap
    exact mul_left_cancel₀ (M₀ := (ZMod 2)[X]) hXne hmap2
  exact ⟨R, hRZ, hR, hR_monic, hR_mod2⟩

set_option maxHeartbeats 3000000 in
/-- `X^(k-2) + (X+1)^(k-2)` is squarefree in `(ZMod 2)[X]` for odd `k ≥ 3`. -/
private theorem odd_sum_pow_squarefree {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    Squarefree (X ^ (k - 2) + (X + 1) ^ (k - 2) : (ZMod 2)[X]) := by
  let P : (ZMod 2)[X] := X ^ (k - 2) + (X + 1) ^ (k - 2)
  have h2z : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly_zmod2
  have hk2_odd : Odd (k - 2) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m - 1, by omega⟩
  have hderiv : Polynomial.derivative P = X ^ (k - 3) + (X + 1) ^ (k - 3) := by
    dsimp [P]
    rw [derivative_add, derivative_X_pow, derivative_pow, derivative_add, derivative_X, derivative_one,
      add_zero, mul_one]
    have hcast : ((k - 2 : ℕ) : ZMod 2) = 1 := by
      obtain ⟨m, hm⟩ := hk2_odd
      rw [hm]; push_cast; rw [two_eq_zero_zmod2, zero_mul, zero_add]
    rw [hcast, map_one, one_mul, one_mul]
    have : k - 2 - 1 = k - 3 := by omega
    rw [this]
  have hid1 : X * Polynomial.derivative P + P = (X + 1) ^ (k - 3) := by
    rw [hderiv]; dsimp [P]
    have hsub : k - 2 = (k - 3) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    have : (X : (ZMod 2)[X]) * (X ^ (k - 3) + (X + 1) ^ (k - 3)) + (X ^ (k - 3) * X + (X + 1) ^ (k - 3) * (X + 1)) -
        (X + 1) ^ (k - 3) = 2 * (X ^ (k - 3) * X + (X + 1) ^ (k - 3) * X) := by ring
    rw [h2z, zero_mul] at this
    exact sub_eq_zero.mp this
  have hid2 : (X + 1) * Polynomial.derivative P + P = X ^ (k - 3) := by
    rw [hderiv]; dsimp [P]
    have hsub : k - 2 = (k - 3) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    have : ((X : (ZMod 2)[X]) + 1) * (X ^ (k - 3) + (X + 1) ^ (k - 3)) + (X ^ (k - 3) * X + (X + 1) ^ (k - 3) * (X + 1)) -
        X ^ (k - 3) = 2 * (X ^ (k - 3) * X + (X + 1) ^ (k - 3) * (X + 1)) := by ring
    rw [h2z, zero_mul] at this
    exact sub_eq_zero.mp this
  intro d hd
  have hdP : d ∣ P := dvd_trans (dvd_mul_left d d) hd
  have hdP' : d ∣ Polynomial.derivative P := by
    obtain ⟨q, hq⟩ := hd
    have hder := congrArg Polynomial.derivative hq
    rw [derivative_mul, derivative_mul] at hder
    refine ⟨d * Polynomial.derivative q + (Polynomial.derivative d * q + Polynomial.derivative d * q), ?_⟩
    rw [hder]; ring
  have hd1 : d ∣ (X + 1) ^ (k - 3) := by rw [← hid1]; exact dvd_add (dvd_mul_of_dvd_right hdP' X) hdP
  have hd2 : d ∣ X ^ (k - 3) := by rw [← hid2]; exact dvd_add (dvd_mul_of_dvd_right hdP' (X + 1)) hdP
  have hcop0 : IsCoprime (X : (ZMod 2)[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hcop : IsCoprime (X ^ (k - 3) : (ZMod 2)[X]) ((X + 1) ^ (k - 3)) := hcop0.pow
  obtain ⟨u, v, huv⟩ := hcop
  have hd1' : d ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hd2 u) (dvd_mul_of_dvd_right hd1 v)
  exact isUnit_of_dvd_one hd1'

set_option maxHeartbeats 3000000 in
/-- Helper: in `Q = (ZMod (2^e))[X] / (H_e)` with `H_e` monic of degree `≥ 1`, the scalar map
`ZMod (2^e) →+* Q` is injective. -/
private theorem zmod_inj_quotient {e : ℕ} {He : (ZMod (2 ^ e))[X]} (hM : He.Monic)
    (hdeg : 1 ≤ He.natDegree) (c : ZMod (2 ^ e))
    (hc : Ideal.Quotient.mk (Ideal.span {He}) (C c) = 0) : c = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hc
  obtain ⟨q, hq⟩ := hc
  by_contra hne
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq
    exact hne (by simpa using congrArg (fun f => f.coeff 0) hq)
  have hdegC : (C c).natDegree = 0 := natDegree_C c
  have hdegM : (He * q).natDegree = He.natDegree + q.natDegree :=
    hM.natDegree_mul' hq0
  rw [hq, hdegM] at hdegC
  omega

set_option maxHeartbeats 3000000 in
/-- Helper: lifting a unit from `Q_1` (`mod 2`) to `Q_e` (`mod 2^e`). -/
private theorem isUnit_of_mul_eq_one_add_two {R : Type*} [CommRing R] {e : ℕ}
    (hchar : (2 : R) ^ e = 0) {x y r : R} (hxy : x * y = 1 + 2 * r) : IsUnit x := by
  have hnil : (-(2 * r)) ^ e = 0 := by
    rw [neg_pow, mul_pow, hchar, zero_mul, mul_zero]
  have hinv : (1 + 2 * r) * (∑ i ∈ range e, (-(2 * r)) ^ i) = 1 := by
    have hgeom := geom_sum_mul (-(2 * r)) e
    have h1 : -(2 * r) - 1 = -(1 + 2 * r) := by ring
    rw [hnil, zero_sub, h1] at hgeom
    linear_combination -hgeom
  refine ⟨⟨x, y * ∑ i ∈ range e, (-(2 * r)) ^ i, ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, hxy, hinv]
  · rw [mul_comm, ← mul_assoc, hxy, hinv]

set_option maxHeartbeats 3000000 in
/-- Helper: `2^r ∣ x - y` lifts by squaring to `2^(r+1) ∣ x^2 - y^2` in any commutative ring. -/
private theorem pow_two_dvd_sub_pow_two_pow {R : Type*} [CommRing R] {x y : R}
    (h0 : (2 : R) ∣ x - y) (r : ℕ) : (2 : R) ^ (r + 1) ∣ x ^ (2 ^ r) - y ^ (2 ^ r) := by
  induction r with
  | zero => simpa using h0
  | succ m ihm =>
    obtain ⟨t, ht⟩ := ihm
    have h2 : (2 : R) ∣ x ^ (2 ^ m) + y ^ (2 ^ m) := by
      have : x ^ (2 ^ m) + y ^ (2 ^ m) = 2 * y ^ (2 ^ m) + (x ^ (2 ^ m) - y ^ (2 ^ m)) := by ring
      rw [this, ht]
      exact dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) t)
    obtain ⟨u, hu⟩ := h2
    refine ⟨t * u, ?_⟩
    rw [pow_succ, pow_mul, pow_mul]
    have hsq : (x ^ (2 ^ m)) ^ 2 - (y ^ (2 ^ m)) ^ 2 =
        (x ^ (2 ^ m) - y ^ (2 ^ m)) * (x ^ (2 ^ m) + y ^ (2 ^ m)) := by ring
    rw [hsq, ht, hu, pow_succ]
    ring

set_option maxHeartbeats 3000000 in
/-- Common setup for `#737475` and `#743105`: given a monic nonconstant factor `H` of `R_odd k`
(`k ≥ 3` odd), construct `Q_e = (ZMod (2^e))[X] / (H_e)` with canonical projection to `Q_1`,
showing `Q_1` is reduced and `a = mk X`, `b = mk (X+1)` are units in `Q_e`. -/
private theorem odd_factor_quotient_setup {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    {R H : ℚ[X]} (hR_monic : R.Monic) (hRZ : ∀ i, R.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec))
    (hR_mod2 : ((fun p h => (liftWitness p h).choose) R hRZ).map ((fun e => (residueWitness e).choose) 1) = (X ^ (k - 2) + (X + 1) ^ (k - 2) : (ZMod 2)[X]))
    (hH_monic : H.Monic) (_hH_deg : 1 ≤ H.natDegree) (hH_dvd : H ∣ R)
    (hHZ : ∀ i, H.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) (e : ℕ) (he : 1 ≤ e) :
    let He : (ZMod (2 ^ e))[X] := ((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) e)
    let H1 : (ZMod 2)[X] := ((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) 1)
    let Qe := (ZMod (2 ^ e))[X] ⧸ Ideal.span {He}
    let Q1 := (ZMod 2)[X] ⧸ Ideal.span {H1}
    let a : Qe := Ideal.Quotient.mk _ X
    let b : Qe := Ideal.Quotient.mk _ (X + 1)
    let a1 : Q1 := Ideal.Quotient.mk _ X
    let b1 : Q1 := Ideal.Quotient.mk _ (X + 1)
    He.Monic ∧ He.natDegree = H.natDegree ∧
    (∀ y : Q1, y ^ 2 = 0 → y = 0) ∧
    a1 ^ (k - 2) = b1 ^ (k - 2) ∧
    IsUnit a ∧ IsUnit b ∧
    ∃ π : Qe →+* Q1,
      (∀ p : (ZMod (2 ^ e))[X],
        π (Ideal.Quotient.mk _ p) =
          Ideal.Quotient.mk _ (p.map (ZMod.castHom (Nat.pow_dvd_pow 2 he) (ZMod 2)))) ∧
      (∀ x : Qe, π x = 0 → (2 : Qe) ∣ x) := by
  intro He H1 Qe Q1 a b a1 b1
  have hHL := liftZ2_monic hHZ hH_monic
  have hHe_monic : He.Monic := hHL.1.map ((fun e => (residueWitness e).choose) e)
  have hHe_deg : He.natDegree = H.natDegree := by
    have h2e_gt1 : 1 < 2 ^ e := by
      calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
    have : Nontrivial (ZMod (2 ^ e)) := ZMod.nontrivial_iff.mpr (by omega)
    have h1 : He.natDegree = ((fun p h => (liftWitness p h).choose) H hHZ).natDegree := by
      apply le_antisymm Polynomial.natDegree_map_le
      apply Polynomial.le_natDegree_of_ne_zero
      rw [coeff_map, ← Polynomial.leadingCoeff, hHL.1.leadingCoeff, map_one]
      exact one_ne_zero
    rw [h1, hHL.2]
  have hH1_monic : H1.Monic := hHL.1.map ((fun e => (residueWitness e).choose) 1)
  -- H1 divides X^(k-2) + (X+1)^(k-2) in (ZMod 2)[X], hence H1 is squarefree
  have hH1_dvd : H1 ∣ (X ^ (k - 2) + (X + 1) ^ (k - 2) : (ZMod 2)[X]) := by
    obtain ⟨Q, hQ⟩ := hH_dvd
    have hQ_monic : Q.Monic := by
      have hlc : H.leadingCoeff * Q.leadingCoeff = R.leadingCoeff := by
        rw [← leadingCoeff_mul, ← hQ]
      rw [hH_monic.leadingCoeff, hR_monic.leadingCoeff, one_mul] at hlc; exact hlc
    have hQZ : ∀ i, Q.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := monic_dvd_monic_Z2 hQ_monic hR_monic hRZ ⟨H, by rw [mul_comm, hQ]⟩
    have hmul : (fun p h => (liftWitness p h).choose) H hHZ * (fun p h => (liftWitness p h).choose) Q hQZ = (fun p h => (liftWitness p h).choose) R hRZ := by
      apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
      rw [Polynomial.map_mul, map_subtype_liftZ2, map_subtype_liftZ2, map_subtype_liftZ2, ← hQ]
    refine ⟨((fun p h => (liftWitness p h).choose) Q hQZ).map ((fun e => (residueWitness e).choose) 1), ?_⟩
    rw [← hR_mod2, ← hmul, Polynomial.map_mul]
  have hH1_sf : Squarefree H1 :=
    (odd_sum_pow_squarefree hk hodd).squarefree_of_dvd hH1_dvd
  -- Q1 is reduced (elementary EuclideanDomain argument from Squarefree H1)
  have hQ1_red : ∀ y : Q1, y ^ 2 = 0 → y = 0 := by
    intro y hy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    let g := EuclideanDomain.gcd H1 p
    have hgH : g ∣ H1 := EuclideanDomain.gcd_dvd_left H1 p
    have hgp : g ∣ p := EuclideanDomain.gcd_dvd_right H1 p
    obtain ⟨q, hq⟩ := hgH
    obtain ⟨r, hr⟩ := hgp
    have hg0 : g ≠ 0 := by intro h0; rw [h0, zero_mul] at hq; exact hH1_monic.ne_zero hq
    have hbez := EuclideanDomain.gcd_eq_gcd_ab H1 p
    have hcop_qr : IsCoprime q r := by
      refine ⟨EuclideanDomain.gcdA H1 p, EuclideanDomain.gcdB H1 p, ?_⟩
      apply mul_left_cancel₀ hg0
      calc
        g * (EuclideanDomain.gcdA H1 p * q + EuclideanDomain.gcdB H1 p * r)
            = (g * q) * EuclideanDomain.gcdA H1 p + (g * r) * EuclideanDomain.gcdB H1 p := by ring
        _ = H1 * EuclideanDomain.gcdA H1 p + p * EuclideanDomain.gcdB H1 p := by rw [← hq, ← hr]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    obtain ⟨t, ht⟩ := hy
    have hq_dvd_gr2 : q ∣ g * r ^ 2 := by
      refine ⟨t, ?_⟩
      apply mul_left_cancel₀ hg0
      calc
        g * (g * r ^ 2) = (g * r) ^ 2 := by ring
        _ = p ^ 2 := by rw [← hr]
        _ = H1 * t := ht
        _ = g * (q * t) := by rw [hq, mul_assoc]
    have hq_dvd_g : q ∣ g := (hcop_qr.pow_right (n := 2)).dvd_of_dvd_mul_right hq_dvd_gr2
    have hq2_dvd : q * q ∣ H1 := by
      rw [hq]; exact mul_dvd_mul_right hq_dvd_g q
    have hq_u : IsUnit q := hH1_sf q hq2_dvd
    obtain ⟨uq, huq⟩ := hq_u
    exact ⟨(uq⁻¹ : (ZMod 2)[X]ˣ) * r, by rw [hq, hr, ← huq]; calc
      g * r = g * (↑uq * ↑uq⁻¹ * r) := by rw [Units.mul_inv, one_mul]
      _ = g * ↑uq * (↑uq⁻¹ * r) := by ring⟩
  -- a1^(k-2) = b1^(k-2) in Q1
  have hab1 : a1 ^ (k - 2) = b1 ^ (k - 2) := by
    have h0 : Ideal.Quotient.mk (Ideal.span {H1}) (X ^ (k - 2) + (X + 1) ^ (k - 2)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hH1_dvd
    have h1 : a1 ^ (k - 2) + b1 ^ (k - 2) = 0 := by
      rw [map_add, map_pow, map_pow] at h0; exact h0
    have h2z : (2 : Q1) = 0 := by
      change Ideal.Quotient.mk _ (2 : (ZMod 2)[X]) = 0
      rw [two_eq_zero_poly_zmod2, map_zero]
    have : a1 ^ (k - 2) - b1 ^ (k - 2) = a1 ^ (k - 2) + b1 ^ (k - 2) - 2 * b1 ^ (k - 2) := by ring
    rw [h1, h2z, zero_mul, sub_zero] at this
    exact sub_eq_zero.mp this
  -- Build projection π : Qe →+* Q1
  let castM : ZMod (2 ^ e) →+* ZMod 2 := ZMod.castHom (Nat.pow_dvd_pow 2 he) (ZMod 2)
  have hHe_map : He.map castM = H1 := by
    dsimp [He, H1]
    rw [Polynomial.map_map]
    congr 1
    ext q
    exact red_castHom he q
  let π : Qe →+* Q1 := Ideal.Quotient.lift (Ideal.span {He})
    ((Ideal.Quotient.mk (Ideal.span {H1})).comp (Polynomial.mapRingHom castM)) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_mul, hHe_map]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right H1 _)
  have hπ_mk : ∀ p : (ZMod (2 ^ e))[X],
      π (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (p.map castM) := fun _ => rfl
  have hπ_ker : ∀ x : Qe, π x = 0 → (2 : Qe) ∣ x := by
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hπ_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    obtain ⟨q1, hq1⟩ := hx
    -- Lift q1 from (ZMod 2)[X] to (ZMod (2^e))[X] via ZMod.val
    let q : (ZMod (2 ^ e))[X] := ∑ i ∈ q1.support, Polynomial.monomial i ((q1.coeff i).val : ZMod (2 ^ e))
    have hq_map : q.map castM = q1 := by
      ext i
      rw [coeff_map]
      dsimp [q]
      rw [finsetSum_coeff]
      have : ∀ j ∈ q1.support, (Polynomial.monomial j ((q1.coeff j).val : ZMod (2 ^ e))).coeff i =
          if j = i then ((q1.coeff j).val : ZMod (2 ^ e)) else 0 := fun j _ => coeff_monomial
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      split_ifs with hi
      · rw [map_natCast, ZMod.natCast_zmod_val]
      · rw [map_zero]; exact (Polynomial.notMem_support_iff.mp hi).symm
    have hdiff_map : (p - He * q).map castM = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, hHe_map, hq_map, hq1, sub_self]
    -- Every coefficient of r = p - He * q maps to 0 in ZMod 2, hence is divisible by 2 in ZMod (2^e)
    let r := p - He * q
    let half_r : (ZMod (2 ^ e))[X] := ∑ i ∈ r.support, Polynomial.monomial i (((r.coeff i).val / 2 : ℕ) : ZMod (2 ^ e))
    have hr_eq : r = 2 * half_r := by
      ext i
      have hci : castM (r.coeff i) = 0 := by
        have h := congrArg (fun f => f.coeff i) hdiff_map
        rw [coeff_map, coeff_zero] at h
        exact h
      have hev : 2 ∣ (r.coeff i).val := by
        have h1 : ((r.coeff i).val : ZMod 2) = 0 := by
          simpa [castM] using hci
        exact (ZMod.natCast_eq_zero_iff _ 2).mp h1
      dsimp [half_r]
      rw [show (2 : (ZMod (2 ^ e))[X]) = C 2 from rfl, coeff_C_mul, finsetSum_coeff]
      have : ∀ j ∈ r.support, (Polynomial.monomial j (((r.coeff j).val / 2 : ℕ) : ZMod (2 ^ e))).coeff i =
          if j = i then (((r.coeff j).val / 2 : ℕ) : ZMod (2 ^ e)) else 0 := fun j _ => coeff_monomial
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      split_ifs with hi
      · change r.coeff i = ((2 : ℕ) : ZMod (2 ^ e)) * (((r.coeff i).val / 2 : ℕ) : ZMod (2 ^ e))
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hev, ZMod.natCast_zmod_val]
      · rw [mul_zero]; exact Polynomial.notMem_support_iff.mp hi
    refine ⟨Ideal.Quotient.mk _ half_r, ?_⟩
    have hmk : Ideal.Quotient.mk (Ideal.span {He}) p = Ideal.Quotient.mk (Ideal.span {He}) r := by
      dsimp [r]
      rw [map_sub, map_mul]
      have hHe0 : Ideal.Quotient.mk (Ideal.span {He}) He = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton He))
      rw [hHe0, zero_mul, sub_zero]
    rw [hmk, hr_eq, map_mul, map_ofNat]
  -- Units a, b in Qe: first show a1, b1 are units in Q1, then lift via isUnit_of_mul_eq_one_add_two
  have hchar_Qe : (2 : Qe) ^ e = 0 := by
    change (Ideal.Quotient.mk (Ideal.span {He}) (2 : (ZMod (2 ^ e))[X])) ^ e = 0
    rw [← map_pow, show (2 : (ZMod (2 ^ e))[X]) = C 2 from rfl, ← C_pow,
      two_pow_eq_zero_zmod e, map_zero, map_zero]
  -- In Q1, a1^(k-2) = (a1 + 1)^(k-2) = 1 + a1 * s, so a1 * (a1^(k-3) - s) = 1!
  have ha_unit : IsUnit a := by
    have h1 : ∃ s : Q1, b1 ^ (k - 2) = 1 + a1 * s := by
      have hb1 : b1 = 1 + a1 := by
        dsimp [a1, b1]; rw [map_add, map_one, add_comm]
      rw [hb1]
      clear hb1
      induction (k - 2) with
      | zero => exact ⟨0, by simp⟩
      | succ m ihm =>
        obtain ⟨s, hs⟩ := ihm
        exact ⟨s + 1 + a1 * s, by rw [pow_succ, hs]; ring⟩
    obtain ⟨s, hs⟩ := h1
    have hk3 : k - 2 = (k - 3) + 1 := by omega
    have hinv1 : a1 * (a1 ^ (k - 3) - s) = 1 := by
      have : a1 ^ (k - 2) = a1 * a1 ^ (k - 3) := by rw [hk3, pow_succ']
      linear_combination this.symm + hab1 + hs
    -- Lift (a1^(k-3) - s) to Qe via surjectivity of π
    have hπ_surj : Function.Surjective π := by
      intro y
      obtain ⟨p1, rfl⟩ := Ideal.Quotient.mk_surjective y
      let p : (ZMod (2 ^ e))[X] := ∑ i ∈ p1.support, Polynomial.monomial i ((p1.coeff i).val : ZMod (2 ^ e))
      refine ⟨Ideal.Quotient.mk _ p, ?_⟩
      rw [hπ_mk]
      congr 1
      ext i
      rw [coeff_map]
      dsimp [p]
      rw [finsetSum_coeff]
      have : ∀ j ∈ p1.support, (Polynomial.monomial j ((p1.coeff j).val : ZMod (2 ^ e))).coeff i =
          if j = i then ((p1.coeff j).val : ZMod (2 ^ e)) else 0 := fun j _ => coeff_monomial
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      split_ifs with hi
      · rw [map_natCast, ZMod.natCast_zmod_val]
      · rw [map_zero]; exact (Polynomial.notMem_support_iff.mp hi).symm
    obtain ⟨y, hy⟩ := hπ_surj (a1 ^ (k - 3) - s)
    have hπa : π a = a1 := by dsimp [a, a1]; rw [hπ_mk, map_X]
    have hker : π (a * y - 1) = 0 := by rw [map_sub, map_mul, map_one, hπa, hy, hinv1, sub_self]
    obtain ⟨r, hr⟩ := hπ_ker (a * y - 1) hker
    exact isUnit_of_mul_eq_one_add_two hchar_Qe (by rw [add_comm]; exact eq_add_of_sub_eq hr)
  have hb_unit : IsUnit b := by
    have h1 : ∃ s : Q1, a1 ^ (k - 2) = 1 + b1 * s := by
      have ha1 : a1 = 1 + b1 := by
        dsimp [a1, b1]
        have h2z : (2 : Q1) = 0 := by
          change Ideal.Quotient.mk _ (2 : (ZMod 2)[X]) = 0
          rw [two_eq_zero_poly_zmod2, map_zero]
        have hb1 : Ideal.Quotient.mk (Ideal.span {H1}) (X + 1) =
            Ideal.Quotient.mk (Ideal.span {H1}) X + 1 := by rw [map_add, map_one]
        rw [hb1]
        linear_combination -h2z
      rw [ha1]
      clear ha1
      induction (k - 2) with
      | zero => exact ⟨0, by simp⟩
      | succ m ihm =>
        obtain ⟨s, hs⟩ := ihm
        exact ⟨s + 1 + b1 * s, by rw [pow_succ, hs]; ring⟩
    obtain ⟨s, hs⟩ := h1
    have hk3 : k - 2 = (k - 3) + 1 := by omega
    have hinv1 : b1 * (b1 ^ (k - 3) - s) = 1 := by
      have : b1 ^ (k - 2) = b1 * b1 ^ (k - 3) := by rw [hk3, pow_succ']
      linear_combination this.symm - hab1 + hs
    have hπ_surj : Function.Surjective π := by
      intro y
      obtain ⟨p1, rfl⟩ := Ideal.Quotient.mk_surjective y
      let p : (ZMod (2 ^ e))[X] := ∑ i ∈ p1.support, Polynomial.monomial i ((p1.coeff i).val : ZMod (2 ^ e))
      refine ⟨Ideal.Quotient.mk _ p, ?_⟩
      rw [hπ_mk]; congr 1; ext i; rw [coeff_map]; dsimp [p]; rw [finsetSum_coeff]
      have : ∀ j ∈ p1.support, (Polynomial.monomial j ((p1.coeff j).val : ZMod (2 ^ e))).coeff i =
          if j = i then ((p1.coeff j).val : ZMod (2 ^ e)) else 0 := fun j _ => coeff_monomial
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      split_ifs with hi
      · rw [map_natCast, ZMod.natCast_zmod_val]
      · rw [map_zero]; exact (Polynomial.notMem_support_iff.mp hi).symm
    obtain ⟨y, hy⟩ := hπ_surj (b1 ^ (k - 3) - s)
    have hπb : π b = b1 := by dsimp [b, b1]; rw [hπ_mk, Polynomial.map_add, map_X, Polynomial.map_one]
    have hker : π (b * y - 1) = 0 := by rw [map_sub, map_mul, map_one, hπb, hy, hinv1, sub_self]
    obtain ⟨r, hr⟩ := hπ_ker (b * y - 1) hker
    exact isUnit_of_mul_eq_one_add_two hchar_Qe (by rw [add_comm]; exact eq_add_of_sub_eq hr)
  exact ⟨hHe_monic, hHe_deg, hQ1_red, hab1, ha_unit, hb_unit, π, hπ_mk, hπ_ker⟩

set_option maxHeartbeats 3000000 in
/-- Helper for `#737475`: if `H` is monic `2`-integral and `H ∣ Rm` where
`B_m = X*(X-1)*(X-1/2)*Rm`, then the duplication sum for `2 • B_m` vanishes in `Q_e`. -/
private theorem odd_bernoulli_eval_zero_Qe {H : ℚ[X]} (hH_monic : H.Monic)
    (hHZ : ∀ i, H.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) (e : ℕ) (m : ℕ) (Rm : ℚ[X])
    (hRm_eq : Polynomial.bernoulli m = X * (X - 1) * (X - C (1 / 2 : ℚ)) * Rm)
    (hHRm : H ∣ Rm) :
    let He : (ZMod (2 ^ e))[X] := ((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) e)
    let a : (ZMod (2 ^ e))[X] ⧸ Ideal.span {He} := Ideal.Quotient.mk _ X
    let b : (ZMod (2 ^ e))[X] ⧸ Ideal.span {He} := Ideal.Quotient.mk _ (X + 1)
    ∑ j ∈ range (m + 1),
      (Ideal.Quotient.mk (Ideal.span {He})
        (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (m.choose j : ℚ), dup_coeff_mem_Z2 m j⟩))) *
      (a ^ (m - j) + b ^ (m - j)) = 0 := by
  intro He a b
  obtain ⟨Qm, hQm⟩ := hHRm
  have h2Bm : H * ((X * (X - 1) * (2 * X - 1)) * Qm) = (2 : ℚ) • Polynomial.bernoulli m := by
    rw [hRm_eq, hQm, smul_eq_C_mul]
    have h1 : C (2 : ℚ) * (X * (X - 1) * (X - C (1 / 2 : ℚ))) = X * (X - 1) * (2 * X - 1) := by
      have h12 : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
      have h2c : C (2 : ℚ) = (2 : ℚ[X]) := map_ofNat C 2
      calc C (2 : ℚ) * (X * (X - 1) * (X - C (1 / 2 : ℚ)))
          = X * (X - 1) * (C (2 : ℚ) * X - C (2 : ℚ) * C (1 / 2 : ℚ)) := by ring
        _ = X * (X - 1) * (2 * X - 1) := by rw [h12, h2c]
    calc
      H * (X * (X - 1) * (2 * X - 1) * Qm)
          = X * (X - 1) * (2 * X - 1) * (H * Qm) := by ring
      _ = C 2 * (X * (X - 1) * (X - C (1 / 2 : ℚ))) * (H * Qm) := by rw [h1]
      _ = C 2 * (X * (X - 1) * (X - C (1 / 2 : ℚ)) * (H * Qm)) := by ring
  have hquotZ : ∀ i, ((X * (X - 1) * (2 * X - 1)) * Qm).coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
    let HZ2 := (fun p h => (liftWitness p h).choose) H hHZ
    let PZ2 := (fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli m) (two_smul_bernoulli_mem_Z2 m)
    have hHL := liftZ2_monic hHZ hH_monic
    let QZ2 := PZ2 /ₘ HZ2
    let RZ2 := PZ2 %ₘ HZ2
    have hdiv := Polynomial.modByMonic_add_div PZ2 HZ2
    have hmap_div := congrArg (Polynomial.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype) hdiv
    rw [Polynomial.map_add, Polynomial.map_mul, map_subtype_liftZ2, map_subtype_liftZ2, ← h2Bm] at hmap_div
    have hR0 : RZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype = 0 := by
      by_contra hne
      have h0 : RZ2 ≠ 0 := by intro hz; rw [hz, Polynomial.map_zero] at hne; exact hne rfl
      have hlt : (RZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype).natDegree < H.natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective, ← hHL.2]
        have hlt_deg : (RZ2.natDegree : WithBot ℕ) < (HZ2.natDegree : WithBot ℕ) := by
          rw [← Polynomial.degree_eq_natDegree h0, ← Polynomial.degree_eq_natDegree hHL.1.ne_zero]
          exact Polynomial.degree_modByMonic_lt PZ2 hHL.1
        exact WithBot.coe_lt_coe.mp hlt_deg
      obtain ⟨T, hT⟩ : H ∣ RZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype :=
        ⟨(X * (X - 1) * (2 * X - 1)) * Qm - QZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype, by
          dsimp [RZ2, QZ2]; linear_combination hmap_div⟩
      have hT0 : T ≠ 0 := by intro hz; rw [hz, mul_zero] at hT; exact hne hT
      rw [hT, hH_monic.natDegree_mul' hT0] at hlt; omega
    have hQeq : (X * (X - 1) * (2 * X - 1)) * Qm = QZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype := by
      apply mul_left_cancel₀ hH_monic.ne_zero
      rw [hR0, zero_add] at hmap_div; exact hmap_div.symm
    intro i; rw [hQeq, coeff_map]; exact (QZ2.coeff i).2
  have hmul_Z2 : (fun p h => (liftWitness p h).choose) H hHZ * (fun p h => (liftWitness p h).choose) ((X * (X - 1) * (2 * X - 1)) * Qm) hquotZ =
      (fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli m) (two_smul_bernoulli_mem_Z2 m) := by
    apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
    rw [Polynomial.map_mul, map_subtype_liftZ2, map_subtype_liftZ2, map_subtype_liftZ2, h2Bm]
  have hsum_Z2 : (fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli m) (two_smul_bernoulli_mem_Z2 m) =
      ∑ j ∈ range (m + 1),
        C (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (m.choose j : ℚ), dup_coeff_mem_Z2 m j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) *
        (X ^ (m - j) + (X + 1) ^ (m - j)) := by
    apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
    rw [map_subtype_liftZ2, bernoulli_duplication_sum m, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [smul_eq_C_mul]
    ring
  have hdvd_e : He ∣ ((fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli m) (two_smul_bernoulli_mem_Z2 m)).map ((fun e => (residueWitness e).choose) e) := by
    refine ⟨((fun p h => (liftWitness p h).choose) ((X * (X - 1) * (2 * X - 1)) * Qm) hquotZ).map ((fun e => (residueWitness e).choose) e), ?_⟩
    rw [← hmul_Z2, Polynomial.map_mul]
  have h0 : Ideal.Quotient.mk (Ideal.span {He})
      (((fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli m) (two_smul_bernoulli_mem_Z2 m)).map ((fun e => (residueWitness e).choose) e)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hdvd_e
  rw [hsum_Z2, Polynomial.map_sum, map_sum] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hX1 : ((X + 1 : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X]).map ((fun e => (residueWitness e).choose) e)) = X + 1 := by simp
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_pow, map_X, hX1, map_mul, map_add, map_pow, map_pow]

set_option maxHeartbeats 3000000 in
/-- Formalization of `#737475`: for odd `3 ≤ k < l`,
`R_odd k` and `R_odd l` have no common monic nonconstant factor in `ℚ[X]`. -/
private theorem even_even_no_common_factor {k l : ℕ} (hk : 3 ≤ k) (hodd_k : Odd k)
    (hodd_l : Odd l) (hkl : k < l)
    {Rk Rl H : ℚ[X]}
    (hRk_eq : Polynomial.bernoulli k = X * (X - 1) * (X - C (1 / 2 : ℚ)) * Rk)
    (hRl_eq : Polynomial.bernoulli l = X * (X - 1) * (X - C (1 / 2 : ℚ)) * Rl)
    (hRk_monic : Rk.Monic) (hRkZ : ∀ i, Rk.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec))
    (hRk_mod2 : ((fun p h => (liftWitness p h).choose) Rk hRkZ).map ((fun e => (residueWitness e).choose) 1) = (X ^ (k - 2) + (X + 1) ^ (k - 2) : (ZMod 2)[X]))
    (hRl_monic : Rl.Monic) (hRlZ : ∀ i, Rl.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec))
    (hRl_mod2 : ((fun p h => (liftWitness p h).choose) Rl hRlZ).map ((fun e => (residueWitness e).choose) 1) = (X ^ (l - 2) + (X + 1) ^ (l - 2) : (ZMod 2)[X]))
    (hH_monic : H.Monic) (hH_deg : 1 ≤ H.natDegree)
    (hHRk : H ∣ Rk) (hHRl : H ∣ Rl) : False := by
  -- Write l - k = 2^s * u with s ≥ 1 and Odd u
  obtain ⟨s, u, hd_eq, hu_odd⟩ := nat_split_two (l - k) (by omega)
  have hs : 1 ≤ s := by
    by_contra! hs0
    have hs_eq : s = 0 := by omega
    rw [hs_eq, pow_zero, one_mul] at hd_eq
    have hev : Even (l - k) := by
      obtain ⟨ak, hak⟩ := hodd_k; obtain ⟨al, hal⟩ := hodd_l; exact ⟨al - ak, by omega⟩
    rw [hd_eq] at hev
    exact (Nat.not_even_iff_odd.mpr hu_odd) hev
  have hl_eq : l = k + 2 ^ s * u := by omega
  let e := s + 1
  have hHZ : ∀ i, H.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := monic_dvd_monic_Z2 hH_monic hRk_monic hRkZ hHRk
  obtain ⟨hHe_monic, hHe_deg, hQ1_red, habk1, ha_u, hb_u, π, hπ_mk, hπ_ker⟩ :=
    odd_factor_quotient_setup hk hodd_k hRk_monic hRkZ hRk_mod2 hH_monic hH_deg hHRk hHZ e (by omega)
  let He : (ZMod (2 ^ e))[X] := ((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) e)
  let H1 : (ZMod 2)[X] := ((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) 1)
  let Qe := (ZMod (2 ^ e))[X] ⧸ Ideal.span {He}
  let Q1 := (ZMod 2)[X] ⧸ Ideal.span {H1}
  let a : Qe := Ideal.Quotient.mk _ X
  let b : Qe := Ideal.Quotient.mk _ (X + 1)
  let a1 : Q1 := Ideal.Quotient.mk _ X
  let b1 : Q1 := Ideal.Quotient.mk _ (X + 1)
  have h2z_Q1 : (2 : Q1) = 0 := by
    change Ideal.Quotient.mk _ (2 : (ZMod 2)[X]) = 0
    rw [two_eq_zero_poly_zmod2, map_zero]
  have hneg_Q1 : ∀ x : Q1, -x = x := fun x => by
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h2z_Q1, zero_mul]
  have hsq_Q1 : ∀ x y : Q1, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    have : (x + y) ^ 2 - (x ^ 2 + y ^ 2) = 2 * (x * y) := by ring
    rw [h2z_Q1, zero_mul] at this; exact sub_eq_zero.mp this
  -- Also a1^(l-2) = b1^(l-2) in Q1
  have habl1 : a1 ^ (l - 2) = b1 ^ (l - 2) := by
    obtain ⟨Ql, hQl⟩ := hHRl
    have hQl_monic : Ql.Monic := by
      have hlc : H.leadingCoeff * Ql.leadingCoeff = Rl.leadingCoeff := by
        rw [← leadingCoeff_mul, ← hQl]
      rw [hH_monic.leadingCoeff, hRl_monic.leadingCoeff, one_mul] at hlc; exact hlc
    have hQlZ : ∀ i, Ql.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) :=
      monic_dvd_monic_Z2 hQl_monic hRl_monic hRlZ ⟨H, by rw [mul_comm, hQl]⟩
    have hmul : (fun p h => (liftWitness p h).choose) H hHZ * (fun p h => (liftWitness p h).choose) Ql hQlZ = (fun p h => (liftWitness p h).choose) Rl hRlZ := by
      apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
      rw [Polynomial.map_mul, map_subtype_liftZ2, map_subtype_liftZ2, map_subtype_liftZ2, ← hQl]
    have hH1_dvd_l : H1 ∣ (X ^ (l - 2) + (X + 1) ^ (l - 2) : (ZMod 2)[X]) := by
      refine ⟨((fun p h => (liftWitness p h).choose) Ql hQlZ).map ((fun e => (residueWitness e).choose) 1), ?_⟩
      rw [← hRl_mod2, ← hmul, Polynomial.map_mul]
    have h0 : Ideal.Quotient.mk (Ideal.span {H1}) (X ^ (l - 2) + (X + 1) ^ (l - 2)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hH1_dvd_l
    have h1 : a1 ^ (l - 2) + b1 ^ (l - 2) = 0 := by rw [map_add, map_pow, map_pow] at h0; exact h0
    have : a1 ^ (l - 2) - b1 ^ (l - 2) = a1 ^ (l - 2) + b1 ^ (l - 2) - 2 * b1 ^ (l - 2) := by ring
    rw [h1, h2z_Q1, zero_mul, sub_zero] at this
    exact sub_eq_zero.mp this
  -- Deduce a1^u = b1^u in Q1 (hence 2 ∣ a^u - b^u in Qe)
  have habu1 : a1 ^ u = b1 ^ u := by
    have hπa : π a = a1 := by dsimp [a, a1]; rw [hπ_mk, map_X]
    have hπb : π b = b1 := by dsimp [b, b1]; rw [hπ_mk, Polynomial.map_add, map_X, Polynomial.map_one]
    have hb1_u : IsUnit b1 := hπb ▸ hb_u.map π
    have hdiff_pow : (a1 ^ u + b1 ^ u) ^ (2 ^ s) = 0 := by
      have hpow2 : ∀ r : ℕ, (a1 ^ u + b1 ^ u) ^ (2 ^ r) = a1 ^ (2 ^ r * u) + b1 ^ (2 ^ r * u) := by
        intro r
        induction r with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, pow_mul, ihm, hsq_Q1, ← pow_mul, ← pow_mul]
          have hexp : 2 ^ m * u * 2 = 2 ^ m * 2 * u := by ring
          rw [hexp]
      rw [hpow2 s]
      have hlk2 : l - 2 = (k - 2) + 2 ^ s * u := by omega
      have hmul : b1 ^ (k - 2) * (a1 ^ (2 ^ s * u) + b1 ^ (2 ^ s * u)) = 0 := by
        have h1 : b1 ^ (k - 2) * a1 ^ (2 ^ s * u) = a1 ^ (l - 2) := by
          rw [← habk1, ← pow_add, hlk2]
        have h2 : b1 ^ (k - 2) * b1 ^ (2 ^ s * u) = b1 ^ (l - 2) := by
          rw [← pow_add, hlk2]
        rw [mul_add, h1, h2, habl1, ← two_mul, h2z_Q1, zero_mul]
      obtain ⟨ub, hub⟩ := hb1_u.pow (k - 2)
      have := congrArg (fun x : Q1 => (ub⁻¹ : Q1ˣ) * x) hmul
      rw [← mul_assoc, ← hub, Units.inv_mul, one_mul, mul_zero] at this
      exact this
    -- Reduce (a1^u + b1^u)^(2^s) = 0 down to a1^u + b1^u = 0 via hQ1_red!
    have hzero : ∀ r : ℕ, ∀ y : Q1, y ^ (2 ^ r) = 0 → y = 0 := by
      intro r
      induction r with
      | zero => intro y hy; simpa using hy
      | succ m ihm =>
        intro y hy
        rw [pow_succ', pow_mul] at hy
        exact hQ1_red y (ihm (y ^ 2) hy)
    have hsum0 := hzero s (a1 ^ u + b1 ^ u) hdiff_pow
    have : a1 ^ u - b1 ^ u = a1 ^ u + b1 ^ u - 2 * b1 ^ u := by ring
    rw [hsum0, h2z_Q1, zero_mul, sub_zero] at this
    exact sub_eq_zero.mp this
  -- Lift to a^(l-k) = b^(l-k) in Qe!
  have hab_diff : a ^ (2 ^ s * u) = b ^ (2 ^ s * u) := by
    have hπa : π a = a1 := by dsimp [a, a1]; rw [hπ_mk, map_X]
    have hπb : π b = b1 := by dsimp [b, b1]; rw [hπ_mk, Polynomial.map_add, map_X, Polynomial.map_one]
    have hker : π (a ^ u - b ^ u) = 0 := by
      rw [map_sub, map_pow, map_pow, hπa, hπb, habu1, sub_self]
    have h2dvd := hπ_ker (a ^ u - b ^ u) hker
    have hdvd_e := pow_two_dvd_sub_pow_two_pow h2dvd s
    rw [← pow_mul, ← pow_mul, mul_comm u (2 ^ s)] at hdvd_e
    have h2e0 : (2 : Qe) ^ (s + 1) = 0 := by
      change (Ideal.Quotient.mk (Ideal.span {He}) (2 : (ZMod (2 ^ e))[X])) ^ e = 0
      rw [← map_pow, show (2 : (ZMod (2 ^ e))[X]) = C 2 from rfl, ← C_pow,
        two_pow_eq_zero_zmod e, map_zero, map_zero]
    obtain ⟨t, ht⟩ := hdvd_e
    rw [h2e0, zero_mul] at ht
    exact sub_eq_zero.mp ht
  -- Show (2 • B_k)(a) = 0 and (2 • B_l)(a) = 0 in Qe!
  have hPk0 := odd_bernoulli_eval_zero_Qe hH_monic hHZ e k Rk hRk_eq hHRk
  have hPl0 := odd_bernoulli_eval_zero_Qe hH_monic hHZ e l Rl hRl_eq hHRl
  have hPk0_ext : ∑ j ∈ range (l + 1),
      (Ideal.Quotient.mk (Ideal.span {He})
        (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩))) *
      (a ^ k * (a ^ (l - j) + b ^ (l - j))) = 0 := by
    have hsub : range (k + 1) ⊆ range (l + 1) := Finset.range_mono (by omega)
    have hlk : a ^ l = a ^ k * a ^ (2 ^ s * u) := by rw [hl_eq, pow_add]
    have heq_sum : ∑ j ∈ range (l + 1),
        (Ideal.Quotient.mk (Ideal.span {He})
          (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩))) *
        (a ^ k * (a ^ (l - j) + b ^ (l - j))) =
        a ^ l * ∑ j ∈ range (k + 1),
          (Ideal.Quotient.mk (Ideal.span {He})
            (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩))) *
          (a ^ (k - j) + b ^ (k - j)) := by
      rw [Finset.mul_sum, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hpow_eq : a ^ k * (a ^ (l - j) + b ^ (l - j)) = a ^ l * (a ^ (k - j) + b ^ (k - j)) := by
          have h1 : k + (l - j) = l + (k - j) := by omega
          have h2 : l - j = (k - j) + 2 ^ s * u := by omega
          rw [mul_add, mul_add]
          have ha_part : a ^ k * a ^ (l - j) = a ^ l * a ^ (k - j) := by
            rw [← pow_add, ← pow_add, h1]
          have hb_part : a ^ k * b ^ (l - j) = a ^ l * b ^ (k - j) := by
            calc a ^ k * b ^ (l - j)
                = a ^ k * b ^ ((k - j) + 2 ^ s * u) := by rw [h2]
              _ = a ^ k * (b ^ (k - j) * b ^ (2 ^ s * u)) := by congr 1; exact pow_add b (k - j) (2 ^ s * u)
              _ = a ^ k * (b ^ (k - j) * a ^ (2 ^ s * u)) := by rw [← hab_diff]
              _ = (a ^ k * a ^ (2 ^ s * u)) * b ^ (k - j) := by ring
              _ = a ^ l * b ^ (k - j) := by rw [← hlk]
          rw [ha_part, hb_part]
        rw [hpow_eq]; ring
      · intro j _ hjk
        have hgt : k < j := by rw [mem_range] at hjk; omega
        have hch0 : k.choose j = 0 := Nat.choose_eq_zero_of_lt hgt
        have hval0 : (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = 0 := by
          apply Subtype.ext; simp [hch0]
        rw [hval0, map_zero, map_zero, map_zero, zero_mul]
    rw [heq_sum, hPk0, mul_zero]
  have hcomb : ∑ j ∈ range (l + 1),
      (Ideal.Quotient.mk (Ideal.span {He})
        (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)), dup_coeff_diff_mem_Z2 k l j⟩))) *
      (a ^ k * (a ^ (l - j) + b ^ (l - j))) = 0 := by
    have hdiff : a ^ k * (∑ j ∈ range (l + 1),
        (Ideal.Quotient.mk (Ideal.span {He})
          (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ), dup_coeff_mem_Z2 l j⟩))) *
        (a ^ (l - j) + b ^ (l - j))) -
      (∑ j ∈ range (l + 1),
        (Ideal.Quotient.mk (Ideal.span {He})
          (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩))) *
        (a ^ k * (a ^ (l - j) + b ^ (l - j)))) = 0 := by
      rw [hPl0, mul_zero, hPk0_ext, sub_self]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at hdiff
    rw [← hdiff]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub_Z2 : (⟨(2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)), dup_coeff_diff_mem_Z2 k l j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
        ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ), dup_coeff_mem_Z2 l j⟩ -
        ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ := by
      apply Subtype.ext
      change (2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)) =
        (2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ) - (2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ)
      ring
    rw [hsub_Z2, map_sub, map_sub, map_sub]
    ring
  have hj0 : (Ideal.Quotient.mk (Ideal.span {He})
      (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ 0 * _root_.bernoulli 0 * ((l.choose 0 : ℚ) - (k.choose 0 : ℚ)), dup_coeff_diff_mem_Z2 k l 0⟩))) *
      (a ^ k * (a ^ (l - 0) + b ^ (l - 0))) = 0 := by
    have h0 : (⟨(2 : ℚ) ^ 0 * _root_.bernoulli 0 * ((l.choose 0 : ℚ) - (k.choose 0 : ℚ)), dup_coeff_diff_mem_Z2 k l 0⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = 0 := by
      apply Subtype.ext; simp
    rw [h0, map_zero, map_zero, map_zero, zero_mul]
  have hj2 : (Ideal.Quotient.mk (Ideal.span {He})
      (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ 2 * _root_.bernoulli 2 * ((l.choose 2 : ℚ) - (k.choose 2 : ℚ)), dup_coeff_diff_mem_Z2 k l 2⟩))) *
      (a ^ k * (a ^ (l - 2) + b ^ (l - 2))) = 0 := by
    have hπa : π a = a1 := by dsimp [a, a1]; rw [hπ_mk, map_X]
    have hπb : π b = b1 := by dsimp [b, b1]; rw [hπ_mk, Polynomial.map_add, map_X, Polynomial.map_one]
    have hker2 : π (a ^ (l - 2) + b ^ (l - 2)) = 0 := by
      rw [map_add, map_pow, map_pow, hπa, hπb, habl1, ← two_mul, h2z_Q1, zero_mul]
    obtain ⟨w2, hw2⟩ := hπ_ker (a ^ (l - 2) + b ^ (l - 2)) hker2
    have hc2_eq : (⟨(2 : ℚ) ^ 2 * _root_.bernoulli 2 * ((l.choose 2 : ℚ) - (k.choose 2 : ℚ)), dup_coeff_diff_mem_Z2 k l 2⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
        ⟨(2 : ℚ) ^ s, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) s⟩ *
        ⟨((u * (l + k - 1) : ℕ) : ℚ) / (3 : ℤ), div_odd_mem_Z2 (natCast_mem_Z2 _) (by decide)⟩ := by
      apply Subtype.ext
      simp only [Subring.coe_mul]
      have hB2 : _root_.bernoulli 2 = 1 / 6 := by
        rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
      have hcl : (l.choose 2 : ℚ) = (l : ℚ) * ((l - 1 : ℕ) : ℚ) / 2 := by
        rw [Nat.choose_two_right, Nat.cast_div_charZero (Nat.even_mul_pred_self l).two_dvd]; push_cast; rfl
      have hck : (k.choose 2 : ℚ) = (k : ℚ) * ((k - 1 : ℕ) : ℚ) / 2 := by
        rw [Nat.choose_two_right, Nat.cast_div_charZero (Nat.even_mul_pred_self k).two_dvd]; push_cast; rfl
      rw [hB2, hcl, hck]
      have hl1 : ((l - 1 : ℕ) : ℚ) = (l : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hlk1 : ((l + k - 1 : ℕ) : ℚ) = (l : ℚ) + (k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hl_cast : (l : ℚ) = (k : ℚ) + (2 : ℚ) ^ s * (u : ℚ) := by exact_mod_cast hl_eq
      rw [hl1, hk1, Nat.cast_mul, hlk1, hl_cast]; push_cast; ring
    rw [hc2_eq, map_mul, map_mul, map_mul, hw2]
    have h2e0 : Ideal.Quotient.mk (Ideal.span {He})
        (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ s, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) s⟩)) * (2 : Qe) = 0 := by
      have hpow : (fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ s, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) s⟩ = (2 : ZMod (2 ^ e)) ^ s := by
        have : (⟨(2 : ℚ) ^ s, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) s⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = ⟨(2 : ℚ), natCast_mem_Z2 2⟩ ^ s := by
          apply Subtype.ext; simp
        rw [this, map_pow, red_two e]
      have h2Q : (2 : Qe) = Ideal.Quotient.mk (Ideal.span {He}) (C (2 : ZMod (2 ^ e))) := by
        rw [map_ofNat C 2]; rfl
      rw [hpow, h2Q, ← map_mul, ← map_mul, ← pow_succ, two_pow_eq_zero_zmod e, map_zero, map_zero]
    linear_combination (Ideal.Quotient.mk (Ideal.span {He})
      (C ((fun e => (residueWitness e).choose) e ⟨((u * (l + k - 1) : ℕ) : ℚ) / (3 : ℤ), div_odd_mem_Z2 (natCast_mem_Z2 _) (by decide)⟩)) *
      a ^ k * w2) * h2e0
  have hge3 : ∀ j ∈ range (l + 1), 3 ≤ j →
      (Ideal.Quotient.mk (Ideal.span {He})
        (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)), dup_coeff_diff_mem_Z2 k l j⟩))) *
      (a ^ k * (a ^ (l - j) + b ^ (l - j))) = 0 := by
    intro j _ hj3
    obtain ⟨t, ht⟩ := two_pow_dvd_choose_diff hs hl_eq hj3
    have hval : (⟨(2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)), dup_coeff_diff_mem_Z2 k l j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
        ⟨(2 : ℚ) ^ e, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) e⟩ *
        ⟨((2 : ℚ) * _root_.bernoulli j) * (t : ℚ),
          (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem (two_mul_bernoulli_mem_Z2 j) (intCast_mem_Z2 t)⟩ := by
      apply Subtype.ext
      simp only [Subring.coe_mul]
      have htQ : (2 : ℚ) ^ j * ((l.choose j : ℚ) - (k.choose j : ℚ)) = (2 : ℚ) ^ (s + 2) * (t : ℚ) := by
        exact_mod_cast ht
      have hpow : (2 : ℚ) ^ (s + 2) = (2 : ℚ) ^ e * 2 := by dsimp [e]; rw [pow_succ]
      calc
        (2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ))
            = _root_.bernoulli j * ((2 : ℚ) ^ j * ((l.choose j : ℚ) - (k.choose j : ℚ))) := by ring
        _ = _root_.bernoulli j * ((2 : ℚ) ^ (s + 2) * (t : ℚ)) := by rw [htQ]
        _ = (2 : ℚ) ^ e * ((2 : ℚ) * _root_.bernoulli j * (t : ℚ)) := by rw [hpow]; ring
    have hred0 : (fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ e, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) e⟩ = 0 := by
      have : (⟨(2 : ℚ) ^ e, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) e⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = ⟨(2 : ℚ), natCast_mem_Z2 2⟩ ^ e := by
        apply Subtype.ext; simp
      rw [this, map_pow, red_two e, two_pow_eq_zero_zmod e]
    rw [hval, map_mul, hred0, zero_mul, map_zero, map_zero, zero_mul]
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : 0 < l + 1)), hj0, zero_add] at hcomb
  have h1m : 1 ∈ (range (l + 1)).erase 0 := by simp; omega
  rw [← Finset.add_sum_erase _ _ h1m] at hcomb
  have h2m : 2 ∈ ((range (l + 1)).erase 0).erase 1 := by simp; omega
  rw [← Finset.add_sum_erase _ _ h2m, hj2, zero_add] at hcomb
  have hrest0 : ∑ j ∈ (((range (l + 1)).erase 0).erase 1).erase 2,
      (Ideal.Quotient.mk (Ideal.span {He})
        (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)), dup_coeff_diff_mem_Z2 k l j⟩))) *
      (a ^ k * (a ^ (l - j) + b ^ (l - j))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [mem_erase, mem_range] at hj
    exact hge3 j (mem_range.mpr hj.2.2.2) (by omega)
  rw [hrest0, add_zero] at hcomb
  have hj1_val : (fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ 1 * _root_.bernoulli 1 * ((l.choose 1 : ℚ) - (k.choose 1 : ℚ)), dup_coeff_diff_mem_Z2 k l 1⟩ =
      -((2 : ZMod (2 ^ e)) ^ s * (u : ZMod (2 ^ e))) := by
    have hval : (⟨(2 : ℚ) ^ 1 * _root_.bernoulli 1 * ((l.choose 1 : ℚ) - (k.choose 1 : ℚ)), dup_coeff_diff_mem_Z2 k l 1⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
        -(⟨(2 : ℚ), natCast_mem_Z2 2⟩ ^ s * ⟨(u : ℚ), natCast_mem_Z2 u⟩) := by
      apply Subtype.ext
      have hl_cast : (l : ℚ) = (k : ℚ) + (2 : ℚ) ^ s * (u : ℚ) := by exact_mod_cast hl_eq
      simp [_root_.bernoulli_one, hl_cast]; ring
    rw [hval, map_neg, map_mul, map_pow, red_two e, red_natCast e u]
  rw [hj1_val] at hcomb
  -- Show a^(l-1) + b^(l-1) is a unit in Qe (in Q1 it equals a1^(l-2) * (a1 + b1) = a1^(l-2), a unit!)
  have hal1_u : IsUnit (a ^ (l - 1) + b ^ (l - 1)) := by
    have hπa : π a = a1 := by dsimp [a, a1]; rw [hπ_mk, map_X]
    have hπb : π b = b1 := by dsimp [b, b1]; rw [hπ_mk, Polynomial.map_add, map_X, Polynomial.map_one]
    have hchar_Qe : (2 : Qe) ^ e = 0 := by
      change (Ideal.Quotient.mk (Ideal.span {He}) (2 : (ZMod (2 ^ e))[X])) ^ e = 0
      rw [← map_pow, ← map_ofNat C 2, ← C_pow,
        two_pow_eq_zero_zmod e, map_zero, map_zero]
    have hval1 : π (a ^ (l - 1) + b ^ (l - 1)) = a1 ^ (l - 2) := by
      rw [map_add, map_pow, map_pow, hπa, hπb]
      have hl1 : l - 1 = (l - 2) + 1 := by omega
      rw [hl1, pow_succ, pow_succ, ← habl1, ← mul_add]
      have hab_one : a1 + b1 = 1 := by
        dsimp [a1, b1]
        rw [show Ideal.Quotient.mk (Ideal.span {H1}) (X + 1) =
            Ideal.Quotient.mk (Ideal.span {H1}) X + 1 by rw [map_add, map_one]]
        have : Ideal.Quotient.mk (Ideal.span {H1}) X + (Ideal.Quotient.mk (Ideal.span {H1}) X + 1) =
            2 * Ideal.Quotient.mk (Ideal.span {H1}) X + 1 := by ring
        rw [this, h2z_Q1, zero_mul, zero_add]
      rw [hab_one, mul_one]
    obtain ⟨ua, hua⟩ := ha_u.pow (l - 2)
    have hker : π ((a ^ (l - 1) + b ^ (l - 1)) * (ua⁻¹ : Qeˣ) - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hval1]
      have h1 : a1 ^ (l - 2) = π (ua : Qe) := by rw [hua, map_pow, hπa]
      rw [h1, ← map_mul, Units.mul_inv, map_one, sub_self]
    obtain ⟨r, hr⟩ := hπ_ker _ hker
    exact isUnit_of_mul_eq_one_add_two hchar_Qe (by rw [add_comm (1 : Qe) (2 * r)]; exact eq_add_of_sub_eq hr)
  -- Cancel all units (-1, u, a^k, a^(l-1)+b^(l-1)) from hcomb to get (2^s : Qe) = 0!
  have hu_u : IsUnit (Ideal.Quotient.mk (Ideal.span {He}) (C (u : ZMod (2 ^ e)))) := by
    have hcop : Nat.Coprime u (2 ^ e) := (Nat.coprime_two_right.mpr hu_odd).pow_right e
    exact ((ZMod.unitOfCoprime u hcop).isUnit.map C).map (Ideal.Quotient.mk (Ideal.span {He}))
  have hprod_u : IsUnit (Ideal.Quotient.mk (Ideal.span {He}) (C (u : ZMod (2 ^ e))) *
      (a ^ k * (a ^ (l - 1) + b ^ (l - 1)))) :=
    hu_u.mul ((ha_u.pow k).mul hal1_u)
  have h2s_eq0 : Ideal.Quotient.mk (Ideal.span {He}) (C ((2 : ZMod (2 ^ e)) ^ s)) = 0 := by
    have hcomb' : Ideal.Quotient.mk (Ideal.span {He}) (C ((2 : ZMod (2 ^ e)) ^ s)) *
        (Ideal.Quotient.mk (Ideal.span {He}) (C (u : ZMod (2 ^ e))) *
          (a ^ k * (a ^ (l - 1) + b ^ (l - 1)))) = 0 := by
      rw [map_neg, map_mul, map_neg, map_mul] at hcomb
      linear_combination -hcomb
    obtain ⟨U, hU⟩ := hprod_u
    have := congrArg (fun x : Qe => x * (U⁻¹ : Qeˣ)) hcomb'
    rw [mul_assoc, ← hU, Units.mul_inv, mul_one, zero_mul] at this
    exact this
  have h2s_zmod : (2 : ZMod (2 ^ e)) ^ s = 0 := zmod_inj_quotient hHe_monic (by omega) _ h2s_eq0
  have h2s_ne : (2 : ZMod (2 ^ e)) ^ s ≠ 0 := by
    have hcast : ((2 ^ s : ℕ) : ZMod (2 ^ e)) = (2 : ZMod (2 ^ e)) ^ s := by push_cast; rfl
    rw [← hcast, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    omega
  exact h2s_ne h2s_zmod

set_option maxHeartbeats 3000000 in
/-- For every even `l ≥ 2`, `_root_.bernoulli l ≠ 0` (pure `ZMod 2` proof via duplication). -/
private theorem even_bernoulli_ne_zero {l : ℕ} (hl : 2 ≤ l) (heven : Even l) :
    _root_.bernoulli l ≠ 0 := by
  intro hBl0
  have hdup := congrArg (Polynomial.eval 0) (bernoulli_duplication_sum l)
  simp only [eval_smul, bernoulli_eval_zero, smul_eq_mul, eval_finsetSum, eval_add,
    eval_pow, eval_X, eval_one, zero_add, one_pow] at hdup
  rw [Finset.sum_range_succ] at hdup
  simp only [hBl0, mul_zero, zero_mul, add_zero] at hdup
  have hterm_mem : ∀ j : ℕ,
      (2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ) * ((0 : ℚ) ^ (l - j) + 1) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
    intro j
    refine (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ?_ ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).add_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).zero_mem _) (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).one_mem)
    rcases j with _ | j
    · simp [_root_.bernoulli_zero]
    · have : (2 : ℚ) ^ (j + 1) * _root_.bernoulli (j + 1) * (l.choose (j + 1) : ℚ) =
          (2 : ℚ) ^ j * ((2 : ℚ) * _root_.bernoulli (j + 1)) * (l.choose (j + 1) : ℚ) := by
        rw [pow_succ]; ring
      rw [this]
      exact (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) j)
        (two_mul_bernoulli_mem_Z2 (j + 1))) (natCast_mem_Z2 _)
  have hsum_Z2 : (∑ j ∈ range l,
      (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ) * ((0 : ℚ) ^ (l - j) + 1),
        hterm_mem j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec))) = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simpa only [Subring.coe_zero] using hdup.symm
  have hred0 := congrArg ((fun e => (residueWitness e).choose) 1) hsum_Z2
  rw [map_sum, map_zero] at hred0
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : 0 < l))] at hred0
  have h1m : 1 ∈ (range l).erase 0 := by simp; omega
  rw [← Finset.add_sum_erase _ _ h1m] at hred0
  have h2_1 : (2 : ZMod (2 ^ 1)) = 0 := rfl
  have hj0 : (fun e => (residueWitness e).choose) 1 ⟨(2 : ℚ) ^ 0 * _root_.bernoulli 0 * (l.choose 0 : ℚ) * ((0 : ℚ) ^ (l - 0) + 1),
      hterm_mem 0⟩ = 1 := by
    have : (⟨(2 : ℚ) ^ 0 * _root_.bernoulli 0 * (l.choose 0 : ℚ) * ((0 : ℚ) ^ (l - 0) + 1),
        hterm_mem 0⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = 1 := by
      apply Subtype.ext
      simp [_root_.bernoulli_zero, zero_pow (by omega : l ≠ 0)]
    rw [this, map_one]
  have hj1 : (fun e => (residueWitness e).choose) 1 ⟨(2 : ℚ) ^ 1 * _root_.bernoulli 1 * (l.choose 1 : ℚ) * ((0 : ℚ) ^ (l - 1) + 1),
      hterm_mem 1⟩ = 0 := by
    obtain ⟨m, hm⟩ := heven
    have : (⟨(2 : ℚ) ^ 1 * _root_.bernoulli 1 * (l.choose 1 : ℚ) * ((0 : ℚ) ^ (l - 1) + 1),
        hterm_mem 1⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = -(⟨(2 : ℚ), natCast_mem_Z2 2⟩ * ⟨(m : ℚ), natCast_mem_Z2 m⟩) := by
      apply Subtype.ext
      have hlm : (l : ℚ) = 2 * (m : ℚ) := by exact_mod_cast (show l = 2 * m by omega)
      simp [_root_.bernoulli_one, zero_pow (by omega : l - 1 ≠ 0), hlm]; ring
    rw [this, map_neg, map_mul, red_two 1, h2_1, zero_mul, neg_zero]
  have hrest : ∑ j ∈ ((range l).erase 0).erase 1,
      (fun e => (residueWitness e).choose) 1 ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ) * ((0 : ℚ) ^ (l - j) + 1),
        hterm_mem j⟩ = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [mem_erase, mem_range] at hj
    have hval : (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ) * ((0 : ℚ) ^ (l - j) + 1),
        hterm_mem j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
        ⟨(2 : ℚ), natCast_mem_Z2 2⟩ *
        ⟨(2 : ℚ) ^ (j - 2) * ((2 : ℚ) * _root_.bernoulli j) * (l.choose j : ℚ) * ((0 : ℚ) ^ (l - j) + 1),
          (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) (j - 2))
            (two_mul_bernoulli_mem_Z2 j)) (natCast_mem_Z2 _))
            ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).add_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).zero_mem _) (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).one_mem)⟩ := by
      apply Subtype.ext
      have hpow : (2 : ℚ) ^ j = 2 * (2 : ℚ) ^ (j - 2) * 2 := by
        have : j = (j - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      simp only [Subring.coe_mul]
      rw [hpow]; ring
    rw [hval, map_mul, red_two 1, h2_1, zero_mul]
  rw [hj0, hj1, hrest, add_zero, add_zero] at hred0
  exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) hred0

set_option maxHeartbeats 3000000 in
/-- For every even `l ≥ 2`, `(Polynomial.bernoulli l - C (_root_.bernoulli l)).eval (1/2) ≠ 0`. -/
private theorem even_bernoulli_eval_half_sub_ne_zero {l : ℕ} (hl : 2 ≤ l) (heven : Even l) :
    (Polynomial.bernoulli l - C (_root_.bernoulli l)).eval (1 / 2 : ℚ) ≠ 0 := by
  have hBl := even_bernoulli_ne_zero hl heven
  have hdup := congrArg (Polynomial.eval 0) (bernoulli_duplication_comp l)
  simp only [eval_smul, eval_add, eval_comp, eval_X, eval_one, smul_eq_mul,
    mul_zero, zero_add, mul_one, bernoulli_eval_zero] at hdup
  intro hev
  rw [eval_sub, eval_C, sub_eq_zero] at hev
  rw [hev] at hdup
  have hfac : ((2 : ℚ) ^ l - 1) * _root_.bernoulli l = 0 := by linarith
  have h2ne : (2 : ℚ) ^ l - 1 ≠ 0 := by
    have : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ l := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hl
    linarith
  exact (mul_ne_zero h2ne hBl) hfac

set_option maxHeartbeats 3000000 in
private theorem theory_coprime {R S : ℚ[X]}
    (hno : ∀ H : ℚ[X], H.Monic → 1 ≤ H.natDegree → H ∣ R → H ∣ S → False) :
    IsCoprime R S := by
  apply isCoprime_of_dvd
  · rintro ⟨rfl,rfl⟩
    exact hno X monic_X (by simp) (dvd_zero _) (dvd_zero _)
  intro z hz hne hr hs
  have hm := Polynomial.monic_normalize hne
  apply hno _ hm _ (normalize_dvd_iff.mpr hr) (normalize_dvd_iff.mpr hs)
  by_contra! h
  have he : normalize z = 1 := by
    have hc := eq_C_of_natDegree_eq_zero (by omega : (normalize z).natDegree = 0)
    have hl := hm.leadingCoeff
    rw [leadingCoeff, show (normalize z).natDegree = 0 by omega] at hl
    simpa [hl] using hc
  have hdiv : z ∣ normalize z := dvd_normalize_iff.mpr (dvd_refl _)
  rw [he] at hdiv
  exact hz (isUnit_of_dvd_one hdiv)

set_option maxHeartbeats 3000000 in
private theorem theory_shift_dvd (n : ℕ) :
    f n ∣ (Polynomial.bernoulli (n+1) - C (_root_.bernoulli (n+1))).comp (X+1) := by
  rw [f, Polynomial.bernoulli_eval_zero, sub_comp, C_comp, smul_eq_C_mul]
  refine ⟨C ((n : ℚ)+1), ?_⟩
  rw [mul_right_comm, ← map_mul, one_div, inv_mul_cancel₀ (by positivity), map_one, one_mul]

set_option maxHeartbeats 3000000 in
private theorem theory_base_one :
    f 1 = C (1/2 : ℚ) * (X * (X-1) : ℚ[X]).comp (X+1) := by
  have hb : Polynomial.bernoulli 2 - C (_root_.bernoulli 2) = X * (X-1) := by
    norm_num [Polynomial.bernoulli, Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial,
      _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two, Nat.choose]
    have h2 : (2 : ℚ[X]) * C (1/2 : ℚ) = 1 := by
      change C (2 : ℚ) * _ = _
      rw [← map_mul]; norm_num
    linear_combination -X*h2
  rw [f, Polynomial.bernoulli_eval_zero, ← C_comp (p := X+1), ← sub_comp,
    smul_eq_C_mul, hb]
  norm_num


set_option maxHeartbeats 3000000 in
private theorem theory_transfer {R S T D : ℚ[X]} (hc : IsCoprime R S)
    (hR : D ∣ (T*R).comp (X+1)) (hS : D ∣ (T*S).comp (X+1)) :
    D ∣ T.comp (X+1) := by
  obtain ⟨a,b,h⟩ := hc.map (compRingHom (X+1))
  change a * R.comp (X+1) + b * S.comp (X+1) = 1 at h
  rw [mul_comp] at hR hS
  have hd := dvd_add (dvd_mul_of_dvd_right hR a) (dvd_mul_of_dvd_right hS b)
  convert hd using 1
  linear_combination -(T.comp (X+1))*h

set_option maxHeartbeats 3000000 in
private theorem theory_odd_shift {n : ℕ} (hn : 1 < n) (hEven_n : Even n) :
    f n ∣ (Polynomial.bernoulli (n+1)).comp (X+1) := by
  simpa only [bernoulli_eq_zero_of_odd hEven_n.add_one (by omega), map_zero, sub_zero]
    using theory_shift_dvd n

set_option maxHeartbeats 3000000 in
private theorem mixed_gcd_dvd_f1 {n m : ℕ} (hn : 1 < n) (_hm : 1 < m)
    (hEven_n : Even n) (_hOdd_m : Odd m) {Rn : ℚ[X]}
    (hRn : Polynomial.bernoulli (n + 1) = X * (X - 1) * (X - C (1 / 2 : ℚ)) * Rn)
    (hBm_ne : (Polynomial.bernoulli (m + 1) - C (_root_.bernoulli (m + 1))).eval (1 / 2 : ℚ) ≠ 0)
    (hno : ∀ H : ℚ[X], H.Monic → 1 ≤ H.natDegree → H ∣ Rn →
      H ∣ (Polynomial.bernoulli (m + 1) - C (_root_.bernoulli (m + 1))) → False) :
    gcd (f n) (f m) ∣ f 1 := by
  let P := Polynomial.bernoulli (m+1) - C (_root_.bernoulli (m+1))
  have hc : IsCoprime (X - C (1/2 : ℚ)) P :=
    (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (fun h => hBm_ne (dvd_iff_isRoot.mp h))
  have h1 := (gcd_dvd_left (f n) (f m)).trans (theory_odd_shift hn hEven_n)
  have h2 := (gcd_dvd_right (f n) (f m)).trans (theory_shift_dvd m)
  rw [hRn, mul_assoc (X * (X-1))] at h1
  have h3 : gcd (f n) (f m) ∣ ((X * (X-1)) * P).comp (X+1) := by
    rw [mul_comp]
    exact dvd_mul_of_dvd_right h2 _
  rw [theory_base_one]
  exact dvd_mul_of_dvd_right (theory_transfer (hc.mul_left (theory_coprime hno)) h1 h3) _
set_option maxHeartbeats 3000000 in
private noncomputable abbrev O₂ := localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec
set_option maxHeartbeats 3000000 in
private noncomputable abbrev ρ (e : ℕ) := (residueWitness e).choose
set_option maxHeartbeats 3000000 in
private noncomputable abbrev lift₂ (p : ℚ[X]) (hp : ∀ i, p.coeff i ∈ O₂) := (liftWitness p hp).choose
set_option maxHeartbeats 3000000 in
private noncomputable def dcoef (n j : ℕ) : O₂ := ⟨(2:ℚ)^j*_root_.bernoulli j*(n.choose j:ℚ),dup_coeff_mem_Z2 n j⟩
set_option maxHeartbeats 3000000 in
private noncomputable def dpoly (n : ℕ) : O₂[X] :=
    ∑ j ∈ range (n+1), C (dcoef n j)*(X^(n-j)+(X+1)^(n-j))

set_option maxHeartbeats 3000000 in
private theorem dpoly_eq (n : ℕ) : (dpoly n).map O₂.subtype=(2:ℚ) • Polynomial.bernoulli n := by
  rw [bernoulli_duplication_sum,dpoly,Polynomial.map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [dcoef,smul_eq_C_mul]
  <;> ring

set_option maxHeartbeats 3000000 in
private theorem dcoef0 (n : ℕ) : dcoef n 0=1 := by
  apply Subtype.ext;simp [dcoef]
set_option maxHeartbeats 3000000 in
private theorem dcoef1 (n : ℕ) : dcoef n 1= -(n:O₂) := by
  apply Subtype.ext;simp [dcoef,_root_.bernoulli_one];ring
set_option maxHeartbeats 3000000 in
private theorem dcoef2 (n : ℕ) : 3 * dcoef n 2=2*(n.choose 2 : O₂) := by
  have hb : _root_.bernoulli 2 = 1/6 := by rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1),bernoulli'_two]
  apply Subtype.ext;simp [dcoef,hb, show ((2:O₂):ℚ)=2 by rfl, show ((3:O₂):ℚ)=3 by rfl, show ((8:O₂):ℚ)=8 by rfl, show ((15:O₂):ℚ)=15 by rfl];ring
set_option maxHeartbeats 3000000 in
private theorem dcoef3 (n : ℕ) : dcoef n 3=0 := by
  apply Subtype.ext;simp [dcoef,bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide)]
set_option maxHeartbeats 3000000 in
private theorem dcoef4 (n : ℕ) : 15 * dcoef n 4= -8*(n.choose 4 : O₂) := by
  have hb : _root_.bernoulli 4 = -1/30 := by rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1),bernoulli'_four]
  apply Subtype.ext;simp [dcoef,hb, show ((2:O₂):ℚ)=2 by rfl, show ((3:O₂):ℚ)=3 by rfl, show ((8:O₂):ℚ)=8 by rfl, show ((15:O₂):ℚ)=15 by rfl];ring
set_option maxHeartbeats 3000000 in
private theorem dcoef5 (n j : ℕ) (hj : 5≤j) : (16:O₂) ∣ dcoef n j := by
  refine ⟨2^(j-5)*⟨2*_root_.bernoulli j,two_mul_bernoulli_mem_Z2 j⟩*(n.choose j:O₂),?_⟩
  apply Subtype.ext
  simp only [dcoef,Subring.coe_mul,Subring.coe_pow,Subring.coe_natCast]
  rw [show ((16:O₂):ℚ)=16 by rfl,show ((2:O₂):ℚ)=2 by rfl]
  conv_lhs => arg 1;arg 1;rw [show j=j-5+5 by omega,pow_add]
  ring

set_option maxHeartbeats 3000000 in
private theorem truncateDup {R : Type} [CommRing R] [CharP R 16]
    (φ : O₂ →+* R) (x : R) (n : ℕ) (hn : 5≤n) :
    eval₂ φ x (dpoly n) =
    D x n+D (x+1) n+8*(n.choose 4:R)*(x^(n-4)+(x+1)^(n-4)) := by
  have h2 : φ (dcoef n 2) = 6*(n.choose 2:R) := by
    have h := congrArg φ (dcoef2 n)
    rw [map_mul,map_mul,map_ofNat,map_ofNat,map_natCast] at h
    linear_combination (norm := grind) 11*h
  have h4 : φ (dcoef n 4) = 8*(n.choose 4:R) := by
    have h := congrArg φ (dcoef4 n)
    rw [map_mul,map_mul,map_ofNat,map_neg,map_ofNat,map_natCast] at h
    linear_combination (norm := grind) -h
  unfold dpoly
  rw [eval₂_finsetSum,← sum_range_add_sum_Ico _ (by omega : 5≤n+1)]
  have hz : ∑ j ∈ Ico 5 (n+1), eval₂ φ x (C (dcoef n j)*(X^(n-j)+(X+1)^(n-j)))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨y,hy⟩ := dcoef5 n j (mem_Ico.mp hj).1
    rw [eval₂_mul,eval₂_C,hy,map_mul,map_ofNat,show (16:R)=0 by grind,zero_mul,zero_mul]
  rw [hz,add_zero]
  simp only [sum_range_succ,sum_range_zero,eval₂_mul,eval₂_C,eval₂_add,eval₂_pow,eval₂_X,eval₂_one,
    dcoef0,dcoef1,dcoef3,map_zero,map_one,map_neg,map_natCast,h2,h4,Nat.sub_zero,chooseTwo n (by omega)]
  unfold D;ring

set_option maxHeartbeats 3000000 in
private theorem commonDup {H : ℚ[X]} (hH : H.Monic) (hZ : ∀ i, H.coeff i ∈ O₂)
    (n : ℕ) (hn : 5≤n)
    (hd : H ∣ Polynomial.bernoulli n-C (_root_.bernoulli n))
    (hchar : CharP ((ZMod 16)[X] ⧸ Ideal.span {((lift₂ H hZ).map (ρ 4) : (ZMod 16)[X])}) 16) :
    let a := Ideal.Quotient.mk (Ideal.span {((lift₂ H hZ).map (ρ 4) : (ZMod 16)[X])}) X
    D a n+D (a+1) n - D 1 n + 8*(n.choose 4:_)*(a^(n-4)+(a+1)^(n-4)-1)=0 := by
  let p := dpoly n
  have hdiv : lift₂ H hZ ∣ p-C (p.eval 0) := by
    apply (Polynomial.map_dvd_map O₂.subtype Subtype.val_injective (liftZ2_monic hZ hH).1).mp
    change ((liftWitness H hZ).choose).map O₂.subtype ∣ _
    have he : O₂.subtype (p.eval 0)=(2:ℚ)*_root_.bernoulli n := by
      rw [← eval₂_at_apply,eval₂_eq_eval_map,map_zero]
      unfold p;rw [dpoly_eq,eval_smul,bernoulli_eval_zero,smul_eq_mul]
    rw [map_subtype_liftZ2,Polynomial.map_sub,Polynomial.map_C,he]
    unfold p
    rw [dpoly_eq,smul_eq_C_mul,map_mul,← mul_sub]
    exact dvd_mul_of_dvd_right hd _
  let I := Ideal.span {((lift₂ H hZ).map (ρ 4) : (ZMod 16)[X])}
  let ψ := Ideal.Quotient.mk I
  let φ := ψ.comp (C.comp (ρ 4))
  have hz : ψ ((p-C (p.eval 0)).map (ρ 4))=0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    exact Polynomial.map_dvd _ hdiv
  have hφ : eval₂ φ (ψ X) p = ψ (p.map (ρ 4)) := by
    rw [show φ=ψ.comp (C.comp (ρ 4)) from rfl,← hom_eval₂];rfl
  have he : eval₂ φ (ψ X) p-eval₂ φ 0 p=0 := by
    rw [hφ,← map_zero φ,eval₂_at_apply,map_zero φ]
    rw [Polynomial.map_sub,Polynomial.map_C,map_sub] at hz
    exact hz
  unfold p at he
  rw [truncateDup φ _ n hn,truncateDup φ _ n hn,zero_add] at he
  have hD : D (0: (ZMod 16)[X] ⧸ I) n=0 := by
    unfold D;rw [zero_pow (by omega : n≠0),zero_pow (by omega : n-1≠0),zero_pow (by omega : n-2≠0)];ring
  rw [hD,zero_pow (by omega : n-4≠0),one_pow] at he
  dsimp only
  change D (ψ X) n+D (ψ X+1) n-D 1 n+8*(n.choose 4:_)*((ψ X)^(n-4)+(ψ X+1)^(n-4)-1)=0
  linear_combination he
set_option maxHeartbeats 3000000 in
private theorem qred16 {H : (ZMod 16)[X]} {G : (ZMod 2)[X]} (hm : H.Monic)
    (π : (ZMod 16)[X] ⧸ Ideal.span {H} →+* (ZMod 2)[X] ⧸ Ideal.span {G})
    (hπ : ∀ p, π (Ideal.Quotient.mk _ p)=Ideal.Quotient.mk _
      (p.map (ZMod.castHom (by decide : 2∣16) (ZMod 2)))) :
    Function.Surjective π ∧ (∀ x, 8*x=0 → π x=0) := by
  letI : Nontrivial (ZMod 16) := ZMod.nontrivial_iff.mpr (by decide)
  let φ := ZMod.castHom (by decide : 2∣16) (ZMod 2)
  constructor
  · intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    have hs : Function.Surjective φ := by
      intro z
      exact ⟨(z.val : ZMod 16),by rw [map_natCast,ZMod.natCast_zmod_val]⟩
    obtain ⟨q,hq⟩ := Polynomial.map_surjective φ hs p
    exact ⟨Ideal.Quotient.mk _ q, by rw [hπ, hq]⟩
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  let ψ := Ideal.Quotient.mk (Ideal.span {H})
  have he : ψ p=ψ (p %ₘ H) := by
    have hz : ψ H=0 := by rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    have hx := congrArg ψ (modByMonic_add_div p H)
    rw [map_add,map_mul,hz,zero_mul,add_zero] at hx
    exact hx.symm
  rw [he]
  intro h
  have hd : H ∣ C (8:ZMod 16)*(p %ₘ H) := by
    rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem,map_mul,map_ofNat,map_ofNat]
    exact h
  have hz : C (8:ZMod 16)*(p %ₘ H)=0 := by
    have hlt : (C (8:ZMod 16)*(p %ₘ H)).degree < H.degree := by
      calc
        _ ≤ (C (8:ZMod 16)).degree+(p %ₘ H).degree := degree_mul_le _ _
        _ ≤ 0+(p %ₘ H).degree := add_le_add_left degree_C_le _
        _ < H.degree := by rw [zero_add]; exact degree_modByMonic_lt p hm
    rw [← (Polynomial.modByMonic_eq_self_iff hm).mpr hlt]
    exact (modByMonic_eq_zero_iff_dvd hm).mpr hd
  rw [hπ]
  have hz' : (p %ₘ H).map φ=0 := by
    ext i
    rw [coeff_map,coeff_zero]
    have hi := congrArg (fun f => Polynomial.coeff f i) hz
    simp only [coeff_C_mul,coeff_zero] at hi
    exact (show ∀ x : ZMod 16, 8*x=0 → φ x=0 by decide) _ hi
  rw [hz',map_zero]
set_option maxHeartbeats 3000000 in
private theorem forceFour {R S : Type} [CommRing R] [CharP R 16] [CommRing S] [CharP S 2]
    (π : R →+* S) (hker : ∀ x, π x = 0 → (2:R) ∣ x)
    (hcan : ∀ x : R, 8*x=0 → π x=0)
    (hred : ∀ y : S, y^2=0 → y=0) (hsurj : Function.Surjective π)
    (a : R) (ha : IsUnit a) (hb : IsUnit (a+1)) (k : ℕ) (hk : 5≤k) (hodd : Odd k)
    (hn : π a^(k-2) = (π a+1)^(k-2))
    (hd : 2*(D a k + D (a+1) k)=0)
    (hf : π a^2+π a+1=0)
    (z : ℤ) (hz : 3*a*(a-1)=z) :
    (z=5 → k%4=1) ∧ (z=7 → k%4=3) := by
  have h4 : 4*(a^k+(a+1)^k - k*(a^(k-1)+(a+1)^(k-1)) +
       6*(k.choose 2 : R)*(a^(k-2)+(a+1)^(k-2)))=0 := by
    rw [chooseTwo k (by omega)]
    unfold D at hd;linear_combination 2*hd
  have hk' : k=2*((k-3)/2)+3 := by obtain ⟨j,hj⟩ := hodd;omega
  have hm (δ : R) (hc : ∃ b:R,(k:R)=1+2*δ+4*b) : 4*(a*(a-1)+1+2*δ)=0 := by
    obtain ⟨r,w,hw⟩ := oddApprox π hker hcan hsurj a ha hb k _ hk' δ hc hn h4
    have h1 : π a=(π r)^2 := by
      rw [hw];simp only [map_add,map_ofNat,map_mul,map_pow];grind
    have h2 : (π r)^2+π r+1=0 := by
      rw [h1] at hf
      have ht : ((π r)^2+π r+1)^2=0 := by linear_combination (norm := grind) hf
      exact hred _ ht
    obtain ⟨v,hv⟩ := hker (r-(a+1)) (by rw [map_sub,map_add,map_one,h1];grind)
    have h3 : r=a+1+2*v := by linear_combination hv
    obtain ⟨y,hy⟩ := hker (r^4+r^3-a) (by
      rw [map_sub,map_add,map_pow,map_pow,h1]
      linear_combination (norm := grind) (π r)^2*h2)
    rw [show r^4+r^3=a+2*y by linear_combination hy,h3] at hw
    linear_combination (norm := grind) -4*hw
  have h8 : (8:R)≠0 := by change (↑(8:ℕ):R)≠0;rw [Ne,CharP.cast_eq_zero_iff R 16];decide
  constructor
  · rintro rfl
    by_contra h
    have hc := congrArg (Nat.cast (R:=R)) (show k=3+4*(k/4) by omega)
    push_cast at hc
    have hr := hm 1 ⟨((k/4 : ℕ):R),by rw [hc];ring⟩
    push_cast at hz
    apply h8;linear_combination (norm := grind) 3*hr-4*hz
  · rintro rfl
    by_contra h
    have hc := congrArg (Nat.cast (R:=R)) (show k=1+4*(k/4) by omega)
    push_cast at hc
    have hr := hm 0 ⟨((k/4 : ℕ):R),by rw [hc];ring⟩
    push_cast at hz
    apply h8;linear_combination (norm := grind) 3*hr-4*hz

set_option maxHeartbeats 3000000 in
private theorem oddResidue {S : Type} [CommRing S] [CharP S 2] [Nontrivial S]
    (a : S) (hf : a^2+a+1=0) (z : ℤ) (hz : 3*a*(a-1)=z) : Odd z := by
  by_contra h
  obtain ⟨k,hk⟩ := Int.not_odd_iff_even.mp h
  rw [hk,Int.cast_add] at hz
  have : (1:S)=0 := by linear_combination (norm := grind) hf+hz
  exact one_ne_zero this

set_option maxHeartbeats 3000000 in
private theorem zformula {H : ℚ[X]} (hH : H.Monic) (hZ : ∀ i, H.coeff i ∈ O₂)
    (z : ℤ) (he : H=X*(X-1)-C ((z:ℚ)/3)) :
    let a := Ideal.Quotient.mk (Ideal.span {((lift₂ H hZ).map (ρ 4) : (ZMod 16)[X])}) X
    3*a*(a-1)=z := by
  have hd : lift₂ H hZ ∣ 3*X*(X-1)-C (z:O₂) := by
    apply (Polynomial.map_dvd_map O₂.subtype Subtype.val_injective (liftZ2_monic hZ hH).1).mp
    change ((liftWitness H hZ).choose).map O₂.subtype ∣ _
    rw [map_subtype_liftZ2,Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_sub,map_X,Polynomial.map_one,Polynomial.map_C,map_intCast,Polynomial.map_ofNat]
    refine ⟨3,?_⟩
    rw [he]
    have h3 : (3:ℚ[X])*C ((z:ℚ)/3)=C (z:ℚ) := by
      rw [← map_ofNat C 3,← map_mul];congr 1;ring
    linear_combination h3
  have hm := Polynomial.map_dvd (ρ 4) hd
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_sub,map_X,Polynomial.map_one,Polynomial.map_C,map_intCast,Polynomial.map_ofNat,
      ← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem,
      map_sub,map_mul,map_mul,map_ofNat,map_sub,map_one,map_intCast (C : ZMod (2^4) →+* (ZMod (2^4))[X]) z,map_intCast] at hm
  exact sub_eq_zero.mp hm
set_option maxHeartbeats 3000000 in
private theorem oddReduce {R : Type} [CommRing R] [CharP R 16] (a : R) (k : ℕ) (hodd : Odd k)
    (hp : D a k + D (a+1) k - D 1 k + 8*(k.choose 4:R)*(a^(k-4)+(a+1)^(k-4)-1)=0) :
    2*(D a k + D (a+1) k)=0 := by
    have hD : 2*D (1:R) k=0 := by
      obtain ⟨j,hj⟩ := hodd
      unfold D; simp only [one_pow]
      rcases show k%4=1 ∨ k%4=3 by omega with h|h
      · have hc := congrArg (Nat.cast (R:=R)) (show k=1+4*(k/4) by omega)
        push_cast at hc
        rw [hc]; clear * - k R;grind
      · have hc := congrArg (Nat.cast (R:=R)) (show k=3+4*(k/4) by omega)
        push_cast at hc
        rw [hc]; clear * - k R;grind
    linear_combination (norm := (clear * - k a R; grind)) 2*hp + hD


set_option maxHeartbeats 3000000 in
private theorem modThree {S : Type} [CommRing S] [CharP S 2] [Nontrivial S]
    (a : S) (ha : IsUnit a) (hf : a^2+a+1=0)
    (n : ℕ) (hn : a^n=(a+1)^n) : 3 ∣ n := by
  have ha2 : a+1=a^2 := by linear_combination (norm := grind) hf
  rw [ha2,← pow_mul,Nat.mul_comm 2,pow_mul,sq] at hn
  have hp : a^n=1 := (ha.pow n).mul_left_cancel (by rw [mul_one];exact hn.symm)
  have ho : orderOf a=3 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_ ?_
    · linear_combination (a-1)*hf
    · intro p hpp hpd
      have h := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hpd).resolve_left hpp.ne_one
      rw [h,show 3/3=1 by decide,pow_one]
      intro ht
      rw [ht] at hf
      have : (1:S)=0 := by linear_combination (norm := grind) hf
      exact one_ne_zero this
  rw [← ho,orderOf_dvd_iff_pow_eq_one];exact hp

set_option maxHeartbeats 3000000 in
private theorem qbound (k u : ℕ) (hk : 5≤k) (hu : 5≤u) (hodd : Odd k) (ho : Odd u)
    {P H : ℚ[X]} (hm : P.Monic) (hP : ∀ i, P.coeff i ∈ O₂)
    (hmod : (lift₂ P hP).map (ρ 1) = (X^(k-2)+(X+1)^(k-2) : (ZMod 2)[X]))
    (hmono : H.Monic) (hdeg : 1≤H.natDegree)
    (hHP : H ∣ P) (hB : H ∣ Polynomial.bernoulli k)
    (hE : H ∣ Polynomial.bernoulli (2*u)-C (_root_.bernoulli (2*u))) :
    H.natDegree=2 ∧ k%3=2 ∧ ∀ z : ℤ, H=X*(X-1)-C ((z:ℚ)/3) → Odd z ∧ (z=5 → k%4=1) ∧ (z=7 → k%4=3) := by
  have hZ : ∀ i, H.coeff i ∈ O₂ := monic_dvd_monic_Z2 hmono hm hP hHP
  obtain ⟨hM,hMd,hred,hpow,ha,hb,π,hπ,hker⟩ := odd_factor_quotient_setup
    (by omega : 3≤k) hodd hm hP hmod hmono hdeg hHP hZ 4 (by decide)
  let M : (ZMod 16)[X] := (lift₂ H hZ).map (ρ 4)
  let G : (ZMod 2)[X] := (lift₂ H hZ).map (ρ 1)
  let R := (ZMod 16)[X] ⧸ Ideal.span {M}
  let S := (ZMod 2)[X] ⧸ Ideal.span {G}
  let a : R := Ideal.Quotient.mk _ X
  let b : S := Ideal.Quotient.mk _ X
  have hL := liftZ2_monic hZ hmono
  have hG : G.Monic := hL.1.map (ρ 1)
  letI : Nontrivial (ZMod (2^1)) := ZMod.nontrivial_iff.mpr (by decide)
  have hGd : G.natDegree=H.natDegree := by
    exact (hL.1.natDegree_map (ρ 1)).trans hL.2
  letI : CharP R 16 := by
    apply charSixteen
    · change Ideal.Quotient.mk (Ideal.span {M}) (C (16:ZMod 16))=0
      rw [show (16:ZMod 16)=0 by decide,map_zero,map_zero]
    · intro h
      have : (8:ZMod 16)=0 := zmod_inj_quotient (e:=4) hM (by omega) 8 h
      exact (by decide : (8:ZMod 16)≠0) this
  letI : Nontrivial S := by
    refine ⟨0,1,?_⟩
    intro h
    exact (by decide : (1:ZMod (2^1))≠0) (zmod_inj_quotient (e:=1) hG (by omega) 1 h.symm)
  letI : CharP S 2 := by
    apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr
    change Ideal.Quotient.mk (Ideal.span {G}) (C (2:ZMod 2))=0
    rw [show (2:ZMod 2)=0 by decide,map_zero,map_zero]
  obtain ⟨hsur,hcan⟩ := qred16 (H:=M) (G:=G) hM π hπ
  have he : D a (2*u)+D (a+1) (2*u)-D 1 (2*u)+8*((2*u).choose 4:R)*(a^(2*u-4)+(a+1)^(2*u-4)-1)=0 :=
    commonDup hmono hZ _ (by omega) hE inferInstance
  have hkB : H ∣ Polynomial.bernoulli k-C (_root_.bernoulli k) := by
    rw [bernoulli_eq_zero_of_odd hodd (by omega),map_zero,sub_zero];exact hB
  have hd : 2*(D a k + D (a+1) k)=0 := by
    have hp := commonDup hmono hZ _ hk hkB inferInstance
    exact oddReduce a k hodd hp
  have hπa : π a=b := by
    have h := hπ X
    rw [map_X] at h
    exact h
  have hpow' : π a^(k-2)=(π a+1)^(k-2) := by
    rw [hπa];unfold b
    rw [map_add,map_one] at hpow
    exact hpow
  have hb' : IsUnit (a+1) := by rw [map_add,map_one] at hb;exact hb
  have hf : b^2+b+1=0 := by
    rw [← hπa];exact restrictTwo π hker hcan hred hsur a ha hb' k u (by omega) hodd hpow' hd ho he
  have hb0 : IsUnit b := hπa ▸ ha.map π
  rw [hπa] at hpow'
  have hk3 := modThree b hb0 hf _ hpow'
  refine ⟨?_,by omega,?_⟩
  have hdv : G ∣ X^2+X+1 := by
    rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem,map_add,map_add,map_pow,map_one]
    exact hf
  have h2 : (X^2+X+1 : (ZMod 2)[X]).natDegree=2 := by compute_degree!
  have hle := Polynomial.natDegree_le_of_dvd hdv (by intro hz;rw [hz,natDegree_zero] at h2;omega)
  by_contra hne
  have h1 : G.natDegree=1 := by omega
  have hlin : b+Ideal.Quotient.mk (Ideal.span {G}) (C (G.coeff 0))=0 := by
    rw [show b=Ideal.Quotient.mk (Ideal.span {G}) X from rfl,
      ← map_add,← hG.eq_X_add_C h1,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  rcases show G.coeff 0=0 ∨ G.coeff 0=1 by exact (show ∀ t : ZMod 2, t=0 ∨ t=1 by decide) _ with h|h
  · rw [h,map_zero,map_zero,add_zero] at hlin
    exact hb0.ne_zero hlin
  · rw [h,map_one,map_one] at hlin
    have hh : IsUnit (b+1) := by rw [← hπa,← map_one π,← map_add]; exact hb'.map π
    exact hh.ne_zero hlin

  · intro z heq
    have hz : 3*a*(a-1)=z := zformula hmono hZ z heq
    rw [← hπa] at hf
    have hz' := congrArg π hz
    rw [map_mul,map_mul,map_ofNat,map_sub,map_one,map_intCast] at hz'
    rw [← hπa] at hpow'
    exact ⟨oddResidue _ hf _ hz',forceFour π hker hcan hred hsur a ha hb' k hk hodd hpow' hd hf z hz⟩
noncomputable section
variable (p : ℕ) [Fact p.Prime]

set_option maxHeartbeats 3000000 in
private def N : AbsoluteValue ℚ ℝ where
  toFun x := (padicNorm p x : ℝ)
  map_mul' x y := by rw [padicNorm.mul,Rat.cast_mul]
  nonneg' x := by exact_mod_cast padicNorm.nonneg (p:=p) x
  eq_zero' x := by
    rw [Rat.cast_eq_zero]
    exact ⟨fun h => padicNorm.zero_of_padicNorm_eq_zero h,fun h => by rw [h,padicNorm.zero]⟩
  add_le' x y := by exact_mod_cast padicNorm.triangle_ineq (p:=p) x y

set_option maxHeartbeats 3000000 in
private theorem nonarchN : IsNonarchimedean (N p) := by
  intro x y
  change (padicNorm p (x+y) : ℝ) ≤ max (padicNorm p x : ℝ) (padicNorm p y : ℝ)
  rw [← Rat.cast_max]
  exact_mod_cast (padicNorm.nonarchimedean (p:=p) (q:=x) (r:=y))

set_option maxHeartbeats 3000000 in
private theorem Np : N p p = (p:ℝ)⁻¹ := by
  change (padicNorm p p : ℝ)=_
  rw [padicNorm.padicNorm_p_of_prime];push_cast;rfl
set_option maxHeartbeats 3000000 in
private theorem Nint (i : ℤ) : N p i ≤ 1 := by
  change (padicNorm p i : ℝ)≤_
  exact_mod_cast (padicNorm.of_int (p:=p) i)

set_option maxHeartbeats 3000000 in
private theorem Nnat (i : ℕ) : N p i ≤ 1 := by
  change (padicNorm p i : ℝ)≤_
  exact_mod_cast (padicNorm.of_nat (p:=p) i)

set_option maxHeartbeats 3000000 in
private theorem Nunit (i : ℕ) (h : ¬p ∣ i) : N p i=1 := by
  change (padicNorm p i : ℝ)=_
  rw [(padicNorm.nat_eq_one_iff i).mpr h,Rat.cast_one]

set_option maxHeartbeats 3000000 in
private theorem Na (x y : ℚ) (hne : N p x ≠ N p y) :
    N p (x+y)=max (N p x) (N p y) := by
  have h : padicNorm p x ≠ padicNorm p y := fun h => hne (congrArg (Rat.cast (K:=ℝ)) h)
  change (padicNorm p (x+y):ℝ)=_
  rw [padicNorm.add_eq_max_of_ne h,Rat.cast_max];rfl

set_option maxHeartbeats 3000000 in
private theorem NbernEven (k : ℕ) : N p (_root_.bernoulli (2*k)) ≤ p ∧
    (p=3 → 0<k → N p (_root_.bernoulli (2*k))=3) := by
  let S := (range (2*k+2)).filter (fun q => q.Prime ∧ q-1 ∣ 2*k)
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
  let t := ∑ q ∈ S.erase p, (1:ℚ)/q
  have ht : N p t ≤ 1 := by
    change (padicNorm p t:ℝ)≤1
    suffices padicNorm p t ≤ 1 by exact_mod_cast this
    apply padicNorm.sum_le' _ (by norm_num)
    intro q hq
    obtain ⟨hqp,hmem⟩ := mem_erase.mp hq
    have hpr := (mem_filter.mp hmem).2.1
    have hne : ¬ p ∣ q := fun h => hqp (((Nat.dvd_prime hpr).mp h).resolve_left (Fact.out : p.Prime).ne_one).symm
    rw [padicNorm.div,padicNorm.one,(padicNorm.nat_eq_one_iff _).mpr hne,div_one]
  have hu : N p ((z:ℚ)-t) ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (nonarchN p _ _).trans (max_le (Nint _ _) ?_)
    simpa using ht
  have hp : 1<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  by_cases h : p ∈ S
  · have hh : _root_.bernoulli (2*k)=(z:ℚ)-t+ -(1/(p:ℚ)) := by
      have h' : (z:ℚ)=_root_.bernoulli (2*k)+(1/(p:ℚ)+t) := by
        unfold t
        rw [add_sum_erase S (fun q => (1:ℚ)/q) h];exact hz
      linarith
    have hn : N p (-(1/(p:ℚ)))=(p:ℝ) := by
      rw [map_neg_eq_map,one_div,map_inv₀,Np,inv_inv]
    rw [hh,Na p _ _ (by linarith),hn,max_eq_right (by linarith)]
    exact ⟨le_rfl,by intro he _;rw [he];norm_num⟩
  · have hh : _root_.bernoulli (2*k)=(z:ℚ)-t := by
      unfold t;rw [erase_eq_of_notMem h];exact eq_sub_of_add_eq hz.symm
    rw [hh]
    exact ⟨hu.trans hp.le,by intro he hk;exfalso;apply h;rw [he];exact mem_filter.mpr ⟨mem_range.mpr (by omega),by decide,by norm_num⟩⟩

set_option maxHeartbeats 3000000 in
private theorem Nbern (n : ℕ) (hp : 3≤p) : N p (_root_.bernoulli n) ≤ p := by
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨k,hk⟩ := he
    rw [hk,← two_mul];exact (NbernEven p k).1
  by_cases hn : n=1
  · rw [hn,_root_.bernoulli_one, neg_div,map_neg_eq_map,one_div,map_inv₀,
        show N p 2=1 by simpa using Nunit p 2 (by intro hd;have := Nat.le_of_dvd (by decide : 0<2) hd;omega),inv_one]
    exact_mod_cast (show 1≤p by omega)
  rw [bernoulli_eq_zero_of_odd ho (by have := ho.pos;omega),map_zero];positivity

set_option maxHeartbeats 3000000 in
private theorem gBound (r : ℝ) (hr : 0<r) (n : ℕ) (hp : 3≤p)
    (h : ∀ j, N p (_root_.bernoulli j) ≤ r^j) :
    gaussNorm (N p) r (Polynomial.bernoulli n) ≤ r^n := by
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm (N p) r (Polynomial.bernoulli n)
  rw [hi,coeff_bernoulli]
  split_ifs with h'
  · rw [map_mul]
    calc
      _ ≤ (r^(n-i)*1)*r^i := mul_le_mul_of_nonneg_right (mul_le_mul (h _) (Nnat p _) (by exact (N p).nonneg _) (by positivity)) (by positivity)
      _ = r^n := by rw [mul_one,← pow_add,Nat.sub_add_cancel h']
  · rw [map_zero,zero_mul];positivity

set_option maxHeartbeats 3000000 in
private theorem NrBound (r : ℝ) (hp : 3≤p) (hr : 1≤r)
    (h3 : (p:ℝ)≤r^3) (h2 : p=3 → (p:ℝ)≤r^2) :
    ∀ j, N p (_root_.bernoulli j) ≤ r^j := by
  intro j
  rcases j with _|_|_|j
  · simp [_root_.bernoulli_zero]
  · rw [_root_.bernoulli_one,neg_div,map_neg_eq_map,one_div,map_inv₀,
      show N p 2=1 by simpa using Nunit p 2 (by intro hd;have := Nat.le_of_dvd (by decide : 0<2) hd;omega),inv_one,pow_one];exact hr
  · by_cases he : p=3
    · exact (Nbern p _ hp).trans (h2 he)
    have hu : ¬ p ∣ 6 := by
      intro hd
      have hl := Nat.le_of_dvd (by decide : 0<6) hd
      have hpr := (Fact.out : Nat.Prime p)
      rcases hpr.dvd_mul.mp (show p ∣ 2*3 from hd) with h|h
      · have := Nat.le_of_dvd (by decide : 0<2) h;omega
      · have := Nat.le_of_dvd (by decide : 0<3) h;omega
    have hb : _root_.bernoulli 2=1/6 := by rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2≠1),bernoulli'_two]
    change N p (_root_.bernoulli 2)≤r^2
    rw [hb,one_div,map_inv₀,show N p 6=1 by simpa using Nunit p 6 hu,inv_one]
    exact one_le_pow₀ hr
  · exact (Nbern p _ hp).trans (h3.trans (pow_le_pow_right₀ hr (by omega)))

set_option maxHeartbeats 3000000 in
private def Q (c : ℚ) : ℚ[X] := X*(X-1)-C c

set_option maxHeartbeats 3000000 in
private theorem Qmonic (c : ℚ) : (Q c).Monic := by
  unfold Q
  apply (monic_X.mul (monic_X_sub_C (1:ℚ))).sub_of_left
  compute_degree!
  rw [show (X-1:ℚ[X]).degree=1 by simpa using degree_X_sub_C (1:ℚ)]
  norm_num
set_option maxHeartbeats 3000000 in
private theorem Qdeg (c : ℚ) : (Q c).natDegree=2 := by unfold Q;compute_degree!

set_option maxHeartbeats 3000000 in
private theorem Qlead (c : ℚ) {n : ℕ} (h : Q c ∣ Polynomial.bernoulli n) (hp : 3≤p)
    (r : ℝ) (hr : 1≤r) (h3 : (p:ℝ)≤r^3) (h2 : p=3 → (p:ℝ)≤r^2) :
    N p c ≤ r^2 := by
  have hr' : 0<r := by linarith
  have hb : (Polynomial.bernoulli n).natDegree=n ∧ (Polynomial.bernoulli n).Monic := by
    have h1 : (Polynomial.bernoulli n).coeff n=1 := by simp [coeff_bernoulli,_root_.bernoulli_zero]
    have hdeg : (Polynomial.bernoulli n).natDegree=n := by
      refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) (le_natDegree_of_ne_zero (by rw [h1];norm_num))
      rw [coeff_bernoulli, if_neg (by omega)]
    exact ⟨hdeg,by rw [Monic.def,leadingCoeff,hdeg,h1]⟩
  obtain ⟨T,hT⟩ := h
  rw [hT] at hb
  have ht : T.Monic := by
    have hu := hb.2.leadingCoeff
    rw [leadingCoeff_mul,(Qmonic c).leadingCoeff,one_mul] at hu;exact hu
  have hd := hb.1
  rw [(Qmonic c).natDegree_mul' ht.ne_zero,Qdeg] at hd
  have hu := gBound p r hr' n hp (NrBound p r hp hr h3 h2)
  rw [hT,gaussNorm_mul (nonarchN p) hr'] at hu
  have hx := le_gaussNorm (N p) (Q c) hr'.le 0
  simp only [Q,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_X,eval_one,eval_C,zero_mul,zero_sub,map_neg_eq_map,pow_zero,mul_one] at hx
  have hy := le_gaussNorm (N p) T hr'.le T.natDegree
  rw [ht.coeff_natDegree,map_one,one_mul] at hy
  apply le_of_mul_le_mul_right _ (by positivity : 0<r^T.natDegree)
  calc
    _ ≤ _ := mul_le_mul hx hy (by positivity) (gaussNorm_nonneg _ _ hr'.le)
    _ ≤ _ := hu
    _ = _ := by rw [← pow_add,hd]

set_option maxHeartbeats 3000000 in
private theorem Qden (c : ℚ) {n : ℕ} (h : Q c ∣ Polynomial.bernoulli n) (hp : 3≤p) :
    N p (3*c) < p := by
  have hpr : (3:ℝ) ≤ p := by exact_mod_cast hp
  rw [map_mul]
  by_cases he : p=3
  · have hq := Qlead p c h hp (Real.sqrt p) (Real.one_le_sqrt.mpr (by linarith))
      (by rw [pow_succ, Real.sq_sqrt (by positivity)]; nlinarith [Real.one_le_sqrt.mpr (show 1≤(p:ℝ) by linarith)])
      (by intro _;rw [Real.sq_sqrt (by positivity)])
    rw [Real.sq_sqrt (by positivity)] at hq
    have h3 : N p 3=(p:ℝ)⁻¹ := by simpa [he] using Np p
    rw [h3,inv_mul_lt_iff₀ (by linarith : (0:ℝ)<p)];nlinarith
  · have hp4 : (4:ℝ)≤p := by exact_mod_cast (show 4≤p by omega)
    have hr : (3:ℝ)/2 ≤ Real.sqrt (p-1) := by rw [Real.le_sqrt (by norm_num) (by linarith)];linarith
    have hq := Qlead p c h hp (Real.sqrt (p-1)) (by linarith)
      (by rw [pow_succ,Real.sq_sqrt (by linarith)];nlinarith)
      (fun h' => False.elim (he h'))
    rw [Real.sq_sqrt (by linarith)] at hq
    have h3 : N p 3=1 := by simpa using Nunit p 3 (by intro hd;have := Nat.le_of_dvd (by decide : 0<3) hd;omega)
    rw [h3,one_mul];linarith

set_option maxHeartbeats 3000000 in
private theorem Ndvd (i : ℤ) (h : (p:ℤ) ∣ i) : N p i ≤ (p:ℝ)⁻¹ := by
  obtain ⟨u,rfl⟩ := h
  rw [Int.cast_mul,Int.cast_natCast,map_mul,Np]
  exact mul_le_of_le_one_right (by positivity) (Nint p _)

set_option maxHeartbeats 3000000 in
private theorem Nden (c : ℚ) (h : N p c < p) : ¬p ∣ c.den := by
  intro hd
  have hp := (Fact.out : p.Prime).pos
  have hn : ¬(p:ℤ) ∣ c.num := by
    rw [← Int.dvd_natAbs]
    exact fun h' => (Fact.out : p.Prime).not_dvd_one (c.reduced ▸ Nat.dvd_gcd (by exact_mod_cast h') hd)
  have hu : N p c.num = 1 := by
    change (padicNorm p c.num:ℝ)=1
    rw [(padicNorm.int_eq_one_iff _).mpr hn,Rat.cast_one]
  have hb : N p c.den ≤ (p:ℝ)⁻¹ := by simpa using Ndvd p c.den (by exact_mod_cast hd)
  have he : N p c * N p c.den=1 := by rw [← map_mul,Rat.mul_den_eq_num,hu]
  have hl := mul_le_mul_of_nonneg_left hb ((N p).nonneg c)
  rw [he,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hl
  linarith

set_option maxHeartbeats 3000000 in
private theorem Ninv (i : ℕ) (hi : 0 < i) : N p (i:ℚ)⁻¹ ≤ i := by
  rw [map_inv₀]
  change (padicNorm p i : ℝ)⁻¹ ≤ i
  rw [padicNorm.eq_zpow_of_nonzero (by positivity),padicValRat.of_nat,zpow_neg,zpow_natCast,Rat.cast_inv,inv_inv]
  exact_mod_cast Nat.le_of_dvd hi (pow_padicValNat_dvd (p:=p) (n:=i))

set_option maxHeartbeats 3000000 in
private theorem primeRadius (i : ℕ) (hi : 2 ≤ i) (r : ℝ) (hr : 0<r) (hr1 : (p:ℝ)*r ≤ 11/10)
    (hp : 3≤p) : (p:ℝ)*i*r^i ≤ 1 := by
  have h3 : (3:ℝ)≤p := by exact_mod_cast hp
  have hr2 : r ≤ 11/30 := by nlinarith
  induction i,hi using Nat.le_induction with
  | base => norm_num; nlinarith [mul_le_mul_of_nonneg_right hr1 hr.le]
  | succ i hi ih =>
    have his : (2:ℝ) ≤ i := by exact_mod_cast hi
    rw [pow_succ,Nat.cast_add_one]
    apply le_trans _ ih
    nlinarith [mul_le_mul_of_nonneg_left (show ((i:ℝ)+1)*r ≤ i by nlinarith) (show 0≤(p:ℝ)*r^i by positivity)]

set_option maxHeartbeats 3000000 in
private def Fshift (n : ℕ) : ℚ[X] := C ((n:ℚ)⁻¹)*(Polynomial.bernoulli n - C (_root_.bernoulli n))
set_option maxHeartbeats 3000000 in
private theorem Fshift_zero (n : ℕ) : (Fshift n).eval 0=0 := by simp [Fshift,bernoulli_eval_zero]
set_option maxHeartbeats 3000000 in
private theorem Fshift_bound (n : ℕ) (hn : 4≤n) (he : Even n) (hp : 3≤p)
    (r : ℝ) (hr : 0<r) (hr1 : (p:ℝ)*r≤11/10) :
    gaussNorm (N p) r (Fshift n) ≤ 1 := by
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm (N p) r (Fshift n)
  rw [hi]
  by_cases h : i=0
  · rw [h,coeff_zero_eq_eval_zero,Fshift_zero,map_zero,zero_mul];norm_num
  rw [Fshift,coeff_C_mul,coeff_sub,coeff_C,if_neg h,sub_zero,coeff_bernoulli]
  by_cases hi' : i≤n
  · rw [if_pos hi']
    by_cases hi1 : i=1
    · have ho : Odd (n-1) := by obtain ⟨t,ht⟩ := he;exact ⟨t-1,by omega⟩
      rw [hi1,bernoulli_eq_zero_of_odd ho (by omega),zero_mul,mul_zero,map_zero,zero_mul]
      norm_num
    have hc : (n:ℚ)⁻¹*(n.choose i:ℚ)=(i:ℚ)⁻¹*((n-1).choose (i-1):ℚ) := by
      have hu : i*n.choose i=n*(n-1).choose (i-1) := by
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
        rw [Nat.succ_sub_one,Nat.succ_sub_one,mul_comm,← Nat.add_one_mul_choose_eq]
      rw [inv_mul_eq_div, inv_mul_eq_div,div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast (show n.choose i*i=(n-1).choose (i-1)*n by rw [mul_comm,hu,mul_comm])
    rw [mul_left_comm,hc,map_mul,map_mul]
    apply le_trans _ (primeRadius p i (by omega) r hr hr1 hp)
    refine mul_le_mul_of_nonneg_right (mul_le_mul (Nbern p _ hp) ?_ (mul_nonneg ((N p).nonneg _) ((N p).nonneg _)) (by positivity)) (by positivity)
    exact (mul_le_of_le_one_right ((N p).nonneg _) (Nnat p _)).trans (Ninv p i (by omega))
  rw [if_neg hi',mul_zero,map_zero,zero_mul];norm_num

set_option maxHeartbeats 3000000 in
private theorem shiftTwice (n : ℕ) (hn : 4≤n) :
    (Fshift n).comp (2+X) = Fshift n + X^(n-1)+(1+X)^(n-1) := by
  have h1 : (Fshift n).comp (1+X) = Fshift n + X^(n-1) := by
    have hh : C ((n:ℚ)⁻¹)*(n:ℚ[X])=1 := by
      rw [← map_natCast C n,← map_mul,inv_mul_cancel₀ (by positivity),map_one]
    rw [Fshift,mul_comp, C_comp, sub_comp,bernoulli_comp_one_add_X,C_comp,nsmul_eq_mul]
    linear_combination X^(n-1)*hh
  have hh := congrArg (fun p : ℚ[X] => p.comp (1+X)) h1
  rw [comp_assoc,add_comp,one_comp,X_comp,show (1+(1+X) : ℚ[X])=2+X by ring,
      add_comp,h1,X_pow_comp] at hh
  exact hh

set_option maxHeartbeats 3000000 in
private theorem geomGauss (n : ℕ) (r : ℝ) (hr : 0<r) (hr1 : r≤1) :
    gaussNorm (N p) r (X^(n-1):ℚ[X]) ≤ 1 ∧ gaussNorm (N p) r ((1+X)^(n-1):ℚ[X]) ≤ 1 := by
  have h1 : gaussNorm (N p) r 1=1 := by rw [← C_1,gaussNorm_C,map_one]
  have hx : gaussNorm (N p) r X≤1 := by
    rw [← monomial_one_one_eq_X,gaussNorm_monomial,map_one,pow_one,one_mul];exact hr1
  have ha : gaussNorm (N p) r (1+X)≤1 :=
    (isNonarchimedean_gaussNorm (N p) (nonarchN p) hr.le _ _).trans (max_le h1.le hx)
  have hu (T : ℚ[X]) (ht : gaussNorm (N p) r T≤1) (j : ℕ) : gaussNorm (N p) r (T^j)≤1 := by
    induction j with
    | zero => rw [pow_zero,h1]
    | succ j ih =>
      rw [pow_succ,gaussNorm_mul (nonarchN p) hr]
      exact mul_le_one₀ ih (gaussNorm_nonneg _ _ hr.le) ht
  exact ⟨hu _ hx _,hu _ ha _⟩

set_option maxHeartbeats 3000000 in
private theorem Qconstant (c : ℚ) {n : ℕ} (hn : 4≤n) (he : Even n)
    (h : Q c ∣ Polynomial.bernoulli n - C (_root_.bernoulli n)) (hp : 3≤p)
    (r : ℝ) (hr : 0<r) (hr1 : (p:ℝ)*r≤11/10) :
    N p 3*r ≤ N p (2-c) ∧ r^2 ≤ N p (2-c) := by
  have hp' : (3:ℝ)≤p := by exact_mod_cast hp
  have hr' : r≤1 := by nlinarith
  let G := (Fshift n).comp (2+X)
  let H := (Q c).comp (2+X)
  have hd : H ∣ G := by
    obtain ⟨T,ht⟩ : Q c ∣ Fshift n := dvd_mul_of_dvd_right h _
    unfold H G;rw [ht,mul_comp];exact dvd_mul_right _ _
  have hG : gaussNorm (N p) r G ≤ 1 := by
    obtain ⟨ha,hb⟩ := geomGauss p n r hr hr'
    have hna := isNonarchimedean_gaussNorm (N p) (nonarchN p) hr.le
    unfold G;rw [shiftTwice n hn]
    exact (hna _ _).trans (max_le ((hna _ _).trans (max_le (Fshift_bound p n hn he hp r hr hr1) ha)) hb)
  have hg : G.coeff 0=1 := by
    unfold G;rw [shiftTwice n hn,coeff_zero_eq_eval_zero,eval_add,eval_add,eval_pow,eval_pow,Fshift_zero,eval_add,
      eval_one,eval_X,zero_pow (by omega : n-1≠0),add_zero,add_zero,one_pow,zero_add]
  have hH : H=X^2+C (3:ℚ)*X+C (2-c) := by
    unfold H Q
    rw [sub_comp,mul_comp,X_comp,sub_comp,X_comp,one_comp,C_comp,map_sub,map_ofNat,map_ofNat]
    ring
  obtain ⟨T,hT⟩ := hd
  rw [hT,gaussNorm_mul (nonarchN p) hr] at hG
  rw [hT,coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero T] at hg
  have hh : H.eval 0=2-c := by unfold H Q;simp [eval_comp];ring
  rw [hh] at hg
  have h0 := le_gaussNorm (N p) T hr.le 0
  rw [pow_zero,mul_one] at h0
  have heq : N p (2-c)* N p (T.coeff 0)=1 := by rw [← map_mul,hg,map_one]
  have ht : 0<N p (T.coeff 0) := by
    by_contra! hx
    have hz := le_antisymm hx ((N p).nonneg _)
    rw [hz,mul_zero] at heq;norm_num at heq
  have hu : gaussNorm (N p) r H≤N p (2-c) := by
    apply le_of_mul_le_mul_right _ ht
    rw [heq]
    exact (mul_le_mul_of_nonneg_left h0 (gaussNorm_nonneg _ _ hr.le)).trans hG
  have ha := (le_gaussNorm (N p) H hr.le 1).trans hu
  have hb := (le_gaussNorm (N p) H hr.le 2).trans hu
  rw [hH,coeff_add,coeff_add,coeff_C,coeff_X_pow,coeff_C_mul,coeff_X] at ha hb
  constructor
  · simpa using ha
  · simpa using hb

set_option maxHeartbeats 3000000 in
private theorem denClear {n : ℕ} (c : ℚ) (h : Q c ∣ Polynomial.bernoulli n)
    (ho : Odd c.den) : ∃ z : ℤ, 3*c=(z:ℚ) := by
  have hd : (3*c).den=1 := by
    by_contra hd
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
    letI := Fact.mk hp
    rcases hp.eq_two_or_odd with h2|h3
    · subst p
      have h : N 2 (3*c) ≤ 1 := by
        rw [map_mul,show N 2 3 = 1 by simpa using Nunit 2 3 (by decide),one_mul]
        rw [← Rat.num_div_den c]
        rw [div_eq_mul_inv,map_mul,map_inv₀,Nunit 2 _ (by obtain ⟨t,ht⟩ := ho;omega),inv_one,mul_one]
        exact Nint _ _
      exact Nden 2 _ (lt_of_le_of_lt h (by norm_num)) hpd
    have hl := hp.two_le
    exact Nden p _ (Qden p c h (by omega)) hpd
  refine ⟨(3*c).num,?_⟩
  simpa [hd] using (Rat.num_div_den (3*c)).symm

set_option maxHeartbeats 3000000 in
private theorem primeSupport {l : ℕ} (c : ℚ) (z : ℤ) (hz : 3*c=(z:ℚ)) (ho : Odd z)
    (hl : 4≤l) (he : Even l)
    (h : Q c ∣ Polynomial.bernoulli l - C (_root_.bernoulli l)) :
    (6-z).natAbs=3^((6-z).natAbs.primeFactorsList.length) := by
  have hodd : Odd (6-z) := by
    obtain ⟨t,ht⟩ := ho;exact ⟨2-t,by omega⟩
  refine Nat.eq_prime_pow_of_unique_prime_dvd (by obtain ⟨t,ht⟩ := hodd;omega) ?_
  intro p hp hd
  have hd' : (p:ℤ) ∣ 6-z := by rwa [← Int.dvd_natAbs,Int.natCast_dvd_natCast]
  by_contra h3
  have hP : 5≤p := by
    have := hp.two_le
    rcases hp.eq_two_or_odd with h2|h' <;> try omega
    rw [h2] at hd'
    obtain ⟨t,ht⟩ := hodd;omega
  letI := Fact.mk hp
  have hn := Ndvd p _ hd'
  rw [Int.cast_sub,Int.cast_ofNat,← hz,show (6:ℚ)-3*c=3*(2-c) by ring,map_mul,
    show N p 3=1 by simpa using Nunit p 3 (by intro hd;have := Nat.le_of_dvd (by decide : 0<3) hd;omega),one_mul] at hn
  have hpp : (0:ℝ)<p := by positivity
  have hh := (Qconstant p c hl he h (by omega) (11/10/(p:ℝ)) (by positivity)
    (by rw [mul_div_cancel₀ _ hpp.ne'])).1
  rw [show N p 3=1 by simpa using Nunit p 3 (by intro hd;have := Nat.le_of_dvd (by decide : 0<3) hd;omega),one_mul] at hh
  exact (not_lt_of_ge (hh.trans hn)) (by rw [← one_div];exact div_lt_div_of_pos_right (by norm_num) hpp)

set_option maxHeartbeats 3000000 in
private theorem evalSmall (T : ℚ[X]) (hc : ∀ j, N 3 (T.coeff j) ≤ 3) (x : ℚ)
    (hx : N 3 x≤1) : N 3 (T.eval x) ≤ 3 := by
  rw [eval_eq_sum_range]
  change (padicNorm 3 _ : ℝ)≤3
  norm_cast
  apply padicNorm.sum_le' _ (by norm_num)
  intro i _
  have hi : N 3 (T.coeff i*x^i) ≤ 3 := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_right ((N 3).nonneg _) (pow_le_one₀ ((N 3).nonneg _) hx)).trans (hc i)
  change (padicNorm 3 _ : ℝ) ≤ 3 at hi
  exact_mod_cast hi

set_option maxHeartbeats 3000000 in
private theorem quotientSmall (c : ℚ) (T : ℚ[X]) (k : ℕ)
    (h : Polynomial.bernoulli k=Q c*T) :
    ∀ j, N 3 (T.coeff j)≤3 := by
  have hu : gaussNorm (N 3) 1 (Polynomial.bernoulli k) ≤ 3 := by
    obtain ⟨i,hi⟩ := exists_eq_gaussNorm (N 3) 1 (Polynomial.bernoulli k)
    rw [hi,one_pow,mul_one,coeff_bernoulli]
    split_ifs
    · rw [map_mul]
      exact (mul_le_of_le_one_right ((N 3).nonneg _) (Nnat 3 _)).trans (by simpa using Nbern 3 (k-i) (by decide))
    · rw [map_zero];norm_num
  have hq := le_gaussNorm (N 3) (Q c) (show (0:ℝ)≤1 by norm_num) (Q c).natDegree
  rw [(Qmonic c).coeff_natDegree,map_one,one_pow,one_mul] at hq
  rw [h,gaussNorm_mul (nonarchN 3) (by norm_num)] at hu
  intro j
  have ht := le_gaussNorm (N 3) T (show (0:ℝ)≤1 by norm_num) j
  rw [one_pow,mul_one] at ht
  exact ht.trans ((le_mul_of_one_le_left (gaussNorm_nonneg _ _ (by norm_num)) hq).trans hu)

set_option maxHeartbeats 3000000 in
private theorem derivThree (k : ℕ) (hk : 5≤k) (ho : Odd k) (h3 : k%3=2)
    (x : ℚ) (hx : x=0 ∨ x=2) : N 3 ((derivative (Polynomial.bernoulli k)).eval x) = 3 := by
  rw [derivative_bernoulli,eval_mul,eval_natCast,map_mul,Nunit 3 _ (by omega),one_mul]
  have hb : N 3 (_root_.bernoulli (k-1))=3 := by
    obtain ⟨j,hj⟩ := ho
    rw [hj,Nat.add_sub_cancel]
    exact (NbernEven 3 j).2 rfl (by omega)
  rcases hx with rfl|rfl
  · rwa [bernoulli_eval_zero]
  rw [show (2:ℚ)=1+1 by norm_num,bernoulli_eval_one_add,bernoulli_eval_one,
    ← bernoulli_eq_bernoulli'_of_ne_one (by omega : k-1≠1),one_pow,mul_one]
  have hu := Nnat 3 (k-1)
  rw [Na 3 _ _ (by linarith),max_eq_left (by linarith),hb]

set_option maxHeartbeats 3000000 in
private theorem noNine (k : ℕ) (hk : 5≤k) (ho : Odd k) (h3 : k%3=2)
    (c : ℚ) (h : Q c ∣ Polynomial.bernoulli k)
    (x : ℚ) (hx : x=0 ∨ x=2)
    (hz : N 3 ((Q c).eval x) ≤ (3:ℝ)⁻¹) (h0 : (x=0 → c≠0)) : False := by
  obtain ⟨T,hT⟩ := h
  have hB := quotientSmall c T k hT
  have hD : ∀ j, N 3 ((derivative T).coeff j) ≤ 3 := by
    intro j
    rw [coeff_derivative,map_mul,← Nat.cast_add_one]
    exact (mul_le_of_le_one_right ((N 3).nonneg _) (Nnat 3 _)).trans (hB _)
  have hX : N 3 x≤1 := by rcases hx with rfl|rfl; simp;simpa using Nnat 3 2
  have hA : N 3 ((Q c).eval x * (derivative T).eval x) ≤ 1 := by
    rw [map_mul]
    exact (mul_le_mul hz (evalSmall _ hD _ hX) ((N 3).nonneg _) (by norm_num)).trans (by norm_num)
  have hB' : N 3 ((derivative (Q c)).eval x * T.eval x) ≤ 1 := by
    rcases hx with rfl|rfl
    · have hh := congrArg (Polynomial.eval 0) hT
      rw [bernoulli_eval_zero,bernoulli_eq_zero_of_odd ho (by omega),eval_mul] at hh
      have hh0 : (Q c).eval 0 ≠ 0 := by simp [Q,h0 rfl]
      rw [(mul_eq_zero.mp hh.symm).resolve_left hh0,mul_zero,map_zero];norm_num
    · have h2 : (derivative (Q c)).eval 2=3 := by simp [Q];norm_num
      rw [h2,map_mul,show N 3 3=(3:ℝ)⁻¹ by simpa using Np 3]
      exact (mul_le_mul_of_nonneg_left (evalSmall _ hB _ hX) (by norm_num : (0:ℝ)≤3⁻¹)).trans (by norm_num)
  have hu := derivThree _ hk ho h3 x hx
  rw [hT,derivative_mul,eval_add,eval_mul,eval_mul] at hu
  have hle := (nonarchN 3 _ _).trans (max_le hB' hA)
  linarith

set_option maxHeartbeats 3000000 in
private theorem casesQ {k l : ℕ} (hk : 5≤k) (ho : Odd k) (h3 : k%3=2)
    (hl : 4≤l) (he : Even l)
    (c : ℚ) (h : Q c ∣ Polynomial.bernoulli k)
    (hE : Q c ∣ Polynomial.bernoulli l - C (_root_.bernoulli l))
    (z : ℤ) (hz : 3*c=(z:ℚ)) (hz' : Odd z) :
    z=3 ∨ z=5 ∨ z=7 := by
  have hp := primeSupport c z hz hz' hl he hE
  have hn : ¬(9:ℤ) ∣ 6-z := by
    rintro ⟨j,hj⟩
    have hq : 2-c=3*(j:ℚ) := by
      have hh : (6:ℚ)-z=9*(j:ℚ) := by exact_mod_cast hj
      linarith
    apply noNine k hk ho h3 c h 2 (Or.inr rfl) _ (by norm_num)
    rw [Q,eval_sub,eval_mul,eval_X,eval_sub,eval_X,eval_one,eval_C,show (2:ℚ)*(2-1)=2 by norm_num,hq,
        map_mul,show N 3 3=(3:ℝ)⁻¹ by simpa using Np 3]
    exact mul_le_of_le_one_right (by norm_num) (Nint _ _)
  have hb : (6-z).natAbs.primeFactorsList.length≤1 := by
    by_contra! h'
    apply hn
    rw [← Int.dvd_natAbs]
    change ((9:ℕ):ℤ) ∣ ((6-z).natAbs:ℤ)
    rw [Int.natCast_dvd_natCast,hp]
    exact pow_dvd_pow 3 (show 2≤(6-z).natAbs.primeFactorsList.length by omega)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h0|h1
  · rw [h0,pow_zero,Int.natAbs_eq_iff] at hp;omega
  rw [h1,pow_one,Int.natAbs_eq_iff] at hp
  rcases hp with h'|h'
  · omega
  have hz9 : z=9 := by omega
  have hc : c=3 := by rw [hz9] at hz;norm_num at hz;linarith
  exfalso
  apply noNine k hk ho h3 c h 0 (Or.inl rfl) _ (by rw [hc];norm_num)
  simpa [Q,hc] using (Np 3).le

set_option maxHeartbeats 3000000 in
open Set in
private theorem signOddAux (i : ℕ) : ∀ x ∈ Icc (0:ℝ) (1/2),
    ((2*i+1)%4=1 → bernoulliFun (2*i+1) x ≤ 0) ∧ ((2*i+1)%4=3 → 0 ≤ bernoulliFun (2*i+1) x) := by
  induction i with
  | zero =>
    intro x hx
    have := hx.2
    norm_num;linarith
  | succ i ih =>
    let n := 2*(i+1)+1
    have hn : 1<n := by unfold n;omega
    have ho : Odd n := ⟨i+1,rfl⟩
    have h0 : bernoulliFun n 0=0 := by rw [bernoulliFun_eval_zero,bernoulli_eq_zero_of_odd ho hn,Rat.cast_zero]
    have hr : bernoulliFun n (1/2)=0 := by
      have h := bernoulli_eval_one_sub n (1/2)
      rw [show (1:ℚ)-1/2=1/2 by norm_num,ho.neg_one_pow] at h
      have he : (Polynomial.bernoulli n).eval (1/2)=0 := by linarith
      unfold bernoulliFun
      have hq := congrArg (algebraMap ℚ ℝ) he
      rw [← eval₂_at_apply,← eval_map,map_zero,map_div₀,map_one,map_ofNat] at hq
      exact hq
    let s := Icc (0:ℝ) (1/2)
    let d := fun x => (n:ℝ)*bernoulliFun (n-1) x
    let d₂ := fun x => (n:ℝ)*((↑(n-1:ℕ):ℝ)*bernoulliFun (2*i+1) x)
    have hd : ∀ x ∈ interior s, HasDerivWithinAt (bernoulliFun n) (d x) (interior s) x :=
      fun x _ => (hasDerivAt_bernoulliFun n x).hasDerivWithinAt
    have hd' : ∀ x ∈ interior s, HasDerivWithinAt d (d₂ x) (interior s) x := by
      intro x _
      have h := (hasDerivAt_bernoulliFun (n-1) x).const_mul (n:ℝ)
      rw [show n-1-1=2*i+1 by unfold n;omega] at h
      exact h.hasDerivWithinAt
    intro x hx
    have hu : (0:ℝ)∈s := by unfold s;constructor <;> norm_num
    have hv : (1/2:ℝ)∈s := by unfold s;constructor <;> norm_num
    have ha : 0 ≤ 1-2*x := by linarith [hx.2]
    have hb : 0 ≤ 2*x := by linarith [hx.1]
    have hsum : 1-2*x+2*x=1 := by ring
    have hlin : (1-2*x) • (0:ℝ)+(2*x) • (1/2:ℝ)=x := by simp [smul_eq_mul];ring
    constructor
    · intro he
      have hc : ConvexOn ℝ s (bernoulliFun n) := by
        refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (continuous_bernoulliFun n).continuousOn hd hd' ?_
        intro y hy
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity) ((ih y (interior_subset hy)).2 (by omega)))
      have h := hc.2 hu hv ha hb hsum
      rw [hlin,h0,hr,smul_zero,smul_zero,zero_add] at h;exact h
    · intro he
      have hc : ConcaveOn ℝ s (bernoulliFun n) := by
        refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (continuous_bernoulliFun n).continuousOn hd hd' ?_
        intro y hy
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) ((ih y (interior_subset hy)).1 (by omega)))
      have h := hc.2 hu hv ha hb hsum
      rw [hlin,h0,hr,smul_zero,smul_zero,zero_add] at h;exact h

set_option maxHeartbeats 3000000 in
private theorem realReflect (k : ℕ) (ho : Odd k) (x : ℝ) :
    bernoulliFun k (1-x) = -bernoulliFun k x := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (bernoulli_comp_one_sub_X k)
  rw [ho.neg_one_pow,Polynomial.map_comp,Polynomial.map_mul,Polynomial.map_neg,Polynomial.map_one,Polynomial.map_sub,Polynomial.map_one,map_X] at h
  have hh := congrArg (Polynomial.eval x) h
  simpa [bernoulliFun,eval_comp] using hh

set_option maxHeartbeats 3000000 in
private theorem realShift (k : ℕ) (x : ℝ) :
    bernoulliFun k (1+x) = bernoulliFun k x + k*x^(k-1) := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (bernoulli_comp_one_add_X k)
  rw [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_one,map_X,Polynomial.map_add,nsmul_eq_mul,Polynomial.map_mul,
      Polynomial.map_natCast,Polynomial.map_pow,map_X] at h
  have hh := congrArg (Polynomial.eval x) h
  simpa [bernoulliFun,eval_comp] using hh

set_option maxHeartbeats 3000000 in
private theorem realAtQ (c : ℚ) (k : ℕ) (h : Q c ∣ Polynomial.bernoulli k)
    (x : ℝ) (hx : x*(x-1)=(c:ℝ)) : bernoulliFun k x=0 := by
  obtain ⟨P,hP⟩ := h
  unfold bernoulliFun
  rw [hP,Polynomial.map_mul,eval_mul]
  have hz : ((Q c).map (algebraMap ℚ ℝ)).eval x=0 := by simp [Q,hx]
  rw [hz,zero_mul]

set_option maxHeartbeats 3000000 in
private theorem rightSign (k : ℕ) (hk : k%4=1) (h : Q (5/3) ∣ Polynomial.bernoulli k) : False := by
  let y := (Real.sqrt (23/3)-1)/2
  have hy2 : (Real.sqrt (23/3))^2=23/3 := Real.sq_sqrt (by norm_num)
  have hy : 1/2 < y := by unfold y;nlinarith [Real.sqrt_nonneg (23/3)]
  have hy' : y < 1 := by unfold y;nlinarith
  have ho : Odd k := ⟨k/2,by omega⟩
  obtain ⟨i,hi⟩ := ho
  have he : bernoulliFun k (1+y)=0 := by
    apply realAtQ _ _ h
    unfold y;push_cast;nlinarith
  have hs := (signOddAux i (1-y) ⟨by linarith,by linarith⟩).1 (by omega)
  rw [← hi, realReflect _ (show Odd k from ⟨_,hi⟩)] at hs
  rw [realShift] at he
  have hk' : 0<k := by omega
  have hy0 : 0<y := by linarith
  linarith [show 0<(k:ℝ)*y^(k-1) by positivity]

set_option maxHeartbeats 3000000 in
private theorem leftSign (k : ℕ) (hk : k%4=3) (h : Q (7/3) ∣ Polynomial.bernoulli k) : False := by
  let y := (Real.sqrt (31/3)-3)/2
  have hy2 : (Real.sqrt (31/3))^2=31/3 := Real.sq_sqrt (by norm_num)
  have hy : 0 < y := by unfold y;nlinarith [Real.sqrt_nonneg (31/3)]
  have hy' : y < 1/2 := by unfold y;nlinarith
  have ho : Odd k := ⟨k/2,by omega⟩
  obtain ⟨i,hi⟩ := ho
  have he : bernoulliFun k (1+(1+y))=0 := by
    apply realAtQ _ _ h
    unfold y;push_cast;nlinarith
  have hs := (signOddAux i y ⟨hy.le,hy'.le⟩).2 (by omega)
  rw [← hi] at hs
  rw [realShift,realShift] at he
  have hk' : 0<k := by omega
  linarith [show 0<(k:ℝ)*y^(k-1) by positivity,show 0<(k:ℝ)*(1+y)^(k-1) by positivity]
set_option maxHeartbeats 3000000 in
private theorem reflectedShape {H : ℚ[X]} (hm : H.Monic) (hd : H.natDegree=2)
    (hH : H.comp (1-X) ∣ H) :
    H = Q (-H.coeff 0) := by
  have hh : H=X^2+C (H.coeff 1)*X+C (H.coeff 0) := by
    conv_lhs => rw [H.as_sum_range_C_mul_X_pow,hd,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_one,show H.coeff 2=1 by rw [← hd,hm.coeff_natDegree],C_1]
    ring
  have hdiv : H ∣ H.comp (1-X) := by
    obtain ⟨U,hU⟩ := hH
    have hv := congrArg (fun P : ℚ[X] => P.comp (1-X)) hU
    rw [mul_comp,comp_assoc,sub_comp,one_comp,X_comp,sub_sub_cancel,comp_X] at hv
    exact ⟨_,hv⟩
  have hlin : H.comp (1-X)-H=C (1+H.coeff 1)*(1-2*X) := by
    conv_lhs => rw [hh,add_comp,add_comp,X_pow_comp,mul_comp,C_comp,X_comp,C_comp]
    rw [map_add,map_one];ring
  have h0 : H.comp (1-X)-H=0 := by
    by_contra h
    have hd' := Polynomial.natDegree_le_of_dvd (dvd_sub hdiv (dvd_refl H)) h
    rw [hlin,hd] at hd'
    have hl : (C (1+H.coeff 1)*(1-2*X)).natDegree≤1 := by compute_degree!
    omega
  rw [hlin] at h0
  have h1 := congrArg (Polynomial.eval 0) h0
  simp at h1
  conv_lhs => rw [hh,show H.coeff 1= -1 by linarith,map_neg,map_one]
  unfold Q;rw [map_neg];ring

set_option maxHeartbeats 3000000 in
private theorem commonShape {k l : ℕ} (ho : Odd k) (he : Even l) {R H : ℚ[X]}
    (hR : Polynomial.bernoulli k = X*(X-1)*(X-C (1/2 : ℚ))*R)
    (hm : H.Monic) (hd : H.natDegree=2)
    (h1 : H ∣ R) (h2 : H ∣ Polynomial.bernoulli l-C (_root_.bernoulli l))
    (hmax : ∀ P, P ∣ R → P ∣ Polynomial.bernoulli l-C (_root_.bernoulli l) → P ∣ H) :
    H=Q (-H.coeff 0) := by
  have hr : R.comp (1-X)=R := by
    have h := bernoulli_comp_one_sub_X k
    rw [ho.neg_one_pow,hR,mul_comp] at h
    have hp : (X*(X-1)*(X-C (1/2 : ℚ))).comp (1-X)= -(X*(X-1)*(X-C (1/2 : ℚ))) := by
      rw [mul_comp,mul_comp,sub_comp,sub_comp,X_comp,one_comp,C_comp]
      have h2 : (2:ℚ[X])*C (1/2:ℚ)=1 := by rw [← map_ofNat C 2,← map_mul];norm_num
      linear_combination (X-X^2)*h2
    rw [hp,neg_mul,neg_one_mul,neg_inj] at h
    exact mul_left_cancel₀ (by exact mul_ne_zero (mul_ne_zero X_ne_zero (by simpa using X_sub_C_ne_zero (1:ℚ))) (X_sub_C_ne_zero _)) h
  apply reflectedShape hm hd
  apply hmax
  · obtain ⟨U,hU⟩ := h1
    have h := congrArg (fun P : ℚ[X] => P.comp (1-X)) hU
    rw [hr,mul_comp] at h;exact ⟨_,h⟩
  · obtain ⟨U,hU⟩ := h2
    have h := congrArg (fun P : ℚ[X] => P.comp (1-X)) hU
    rw [sub_comp,bernoulli_comp_one_sub_X,he.neg_one_pow,one_mul,C_comp,mul_comp] at h
    exact ⟨_,h⟩

set_option maxHeartbeats 3000000 in
private theorem eleven {R : ℚ[X]}
    (hR : Polynomial.bernoulli 11=X*(X-1)*(X-C (1/2 : ℚ))*R) :
    Q 1 ∣ R := by
  let T : ℚ[X] := 3*X^6-9*X^5+2*X^4+11*X^3+3*X^2-10*X-5
  let P : ℚ[X] := X*(X-1)*(2*X-1)*Q 1*T
  have hP : P=6*Polynomial.bernoulli 11 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
    rintro _ ⟨m,rfl⟩
    change P.eval (m:ℚ)=(6*Polynomial.bernoulli 11).eval (m:ℚ)
    induction m with
    | zero =>
      simp [P,bernoulli_eval_zero,bernoulli_eq_zero_of_odd (by decide : Odd 11) (by decide)]
    | succ m ih =>
      conv_rhs at ih => rw [eval_mul,eval_ofNat]
      rw [Nat.cast_succ,add_comm]
      conv_rhs => rw [eval_mul,eval_ofNat,bernoulli_eval_one_add] 
      conv_rhs => rw [mul_add,← ih]
      simp only [P,T,Q,eval_add,eval_sub,eval_mul,eval_X,eval_ofNat,eval_one,eval_pow,eval_C]
      norm_num;ring
  have h2 : (2:ℚ[X])*C (1/2:ℚ)=1 := by rw [← map_ofNat C 2,← map_mul];norm_num
  have h6 : 6*R=Q 1*(2*T) := by
    apply mul_left_cancel₀ (show (X*(X-1)*(X-C (1/2:ℚ)))≠0 from
      mul_ne_zero (mul_ne_zero X_ne_zero (by simpa using X_sub_C_ne_zero (1:ℚ))) (X_sub_C_ne_zero _))
    rw [hR] at hP;unfold P at hP
    linear_combination -hP+X*(X-1)*Q 1*T*h2
  refine ⟨C (1/6 : ℚ)*(2*T),?_⟩
  have h6' : (6:ℚ[X])*C (1/6:ℚ)=1 := by rw [← map_ofNat C 6,← map_mul];norm_num
  linear_combination C (1/6:ℚ)*h6-R*h6'

set_option maxHeartbeats 3000000 in
private theorem mixedImpossible (k u : ℕ) (hk : 13<k) (hu : 5≤u)
    (hodd : Odd k) (ho : Odd u)
    {P : ℚ[X]} (hP : ∀ i, P.coeff i ∈ O₂)
    (heq : Polynomial.bernoulli k = X*(X-1)*(X-C (1/2:ℚ))*P)
    (hm : P.Monic)
    (hmod : (lift₂ P hP).map (ρ 1) = (X^(k-2)+(X+1)^(k-2) : (ZMod 2)[X]))
    {T : ℚ[X]} (_ht : T.Monic) (htd : 1≤T.natDegree)
    (hT : T ∣ P) (hTe : T ∣ Polynomial.bernoulli (2*u)-C (_root_.bernoulli (2*u))) : False := by
  let L := Polynomial.bernoulli (2*u)-C (_root_.bernoulli (2*u))
  let H := normalize (gcd P L)
  have hmH : H.Monic := Polynomial.monic_normalize (by
    intro he
    have hh := gcd_dvd_left P L
    rw [he,zero_dvd_iff] at hh
    exact hm.ne_zero hh)
  have h1 : H ∣ P := normalize_dvd_iff.mpr (gcd_dvd_left P L)
  have h2 : H ∣ L := normalize_dvd_iff.mpr (gcd_dvd_right P L)
  have hmax : ∀ U, U ∣ P → U ∣ L → U ∣ H := fun U hU hUL =>
    dvd_normalize_iff.mpr (dvd_gcd hU hUL)
  have hdeg := htd.trans (natDegree_le_of_dvd (hmax T hT hTe) hmH.ne_zero)
  have hB : H ∣ Polynomial.bernoulli k := by rw [heq];exact dvd_mul_of_dvd_right h1 _
  obtain ⟨hd,h3,hzcond⟩ := qbound k u (by omega) hu hodd ho hm hP hmod hmH hdeg h1 hB h2
  have he : Even (2*u) := even_two_mul _
  have hshape := commonShape hodd he heq hmH hd h1 h2 hmax
  let c := -H.coeff 0
  have hc : H=Q c := hshape
  have hcodd : Odd c.den := by
    unfold c
    rw [Rat.neg_den]
    exact monic_dvd_monic_Z2 hmH hm hP h1 0
  have hb' : Q c ∣ Polynomial.bernoulli k := hc ▸ hB
  have he' : Q c ∣ Polynomial.bernoulli (2*u)-C (_root_.bernoulli (2*u)) := hc ▸ h2
  obtain ⟨z,hz⟩ := denClear c hb' hcodd
  have hcz : c=(z:ℚ)/3 := by linarith
  obtain ⟨hzodd,h5,h7⟩ := hzcond z (by rw [← hcz];exact hc)
  rcases casesQ (by omega : 5≤k) hodd h3 (by omega : 4≤2*u) he c hb' he' z hz hzodd with h3'|h5'|h7'
  · have hc1 : c=1 := by rw [h3'] at hz;norm_num at hz;linarith
    have hH1 : H=Q 1 := by rw [hc,hc1]
    obtain ⟨P₀,hP₀,heq₀,hm₀,hmod₀⟩ := bernoulli_odd_factor 11 (by decide) (by decide)
    have hdiv : H ∣ P₀ := by rw [hH1];exact eleven heq₀
    exact even_even_no_common_factor (by decide : 3≤11) (by decide) hodd (by omega)
      heq₀ heq hm₀ hP₀ hmod₀ hm hP hmod hmH hdeg hdiv h1
  · apply rightSign k (h5 h5')
    have hc5 : c=5/3 := by rw [h5'] at hz;norm_num at hz;linarith
    rw [← hc5];exact hb'
  · apply leftSign k (h7 h7')
    have hc7 : c=7/3 := by rw [h7'] at hz;norm_num at hz;linarith
    rw [← hc7];exact hb'

set_option maxHeartbeats 3000000 in
theorem mixedResult : ∀ n m : ℕ, 12 < n → 12 < m → Even n → Odd m → m % 4 = 1 →
    gcd (f n) (f m) ∣ f 1 := by
  intro n m hn hm hen hom hmod
  obtain ⟨P,hP,heq,hmon,hmod₂⟩ := bernoulli_odd_factor (n+1) (by omega) hen.add_one
  apply mixed_gcd_dvd_f1 (by omega) (by omega) hen hom heq
    (even_bernoulli_eval_half_sub_ne_zero (by omega) hom.add_one)
  intro T hT hd h1 h2
  have hu : Odd ((m+1)/2) := ⟨m/4,by omega⟩
  rw [show m+1=2*((m+1)/2) by omega] at h2
  exact mixedImpossible (n+1) ((m+1)/2) (by omega) (by omega) hen.add_one hu hP heq hmon hmod₂ hT hd h1 h2
end
end MixedFaulhaber

theorem OMA.solution : OMA.R_mse_5049175_R1_H2_R1_H2_R1_H3_R1.H1 :=
  MixedFaulhaber.mixedResult

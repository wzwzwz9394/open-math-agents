import OMAReductions.R_arxiv_1801_04770_R2_H1_R2
import Mathlib

/-!
# The base two branch via two quartics and a binary quintic

An odd index contributing a power gives a solution to a generalized
Pell equation. Together with the unit solution, two different indices
would give three solutions. This treats exponents 8 and 12 subject to a
classical quartic bound. In exponent 10, a short vector in a quadratic
order gives an explicit binary quintic of right-hand side one.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f62666c86b860088eee602054349baf4c5c55af1/reductions/arxiv-1801.04770.R2.H1.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/reductions/arxiv-1801.04770.R2.lean (odd_trace_identities by @yuka30240)

namespace OMA.R_arxiv_1801_04770_R2_H1_R2_H3_R1

open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2 OMA.R_arxiv_1801_04770_R2_H1_R2

/-- Two instances of Akhtari, arXiv:0903.1742. The solution (1,1)
already accounts for one of the at most two positive solutions. -/
def H1 : Prop :=
  ∀ a x y u v : ℤ, (a = 128 ∨ a = 2048) → 1 < x → 1 < y →
    a*x^4 - (a-1)*u^2 = 1 → a*y^4 - (a-1)*v^2 = 1 → x = y

/-- A single Thue equation in two integers. -/
def H2 : Prop :=
  ∀ x y : ℤ, x^5 - 1275*x^4*y - 3830*x^3*y^2 + 322570*x^2*y^3 +
    406405*x*y^4 - 4047615*y^5 = 1 → y = 0

section ShortVector
open QuadraticAlgebra

lemma small_vector (t : ℕ) (ht : 1 ≤ t) (a b : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧
      -(3*(t:ℤ)) ≤ u ∧ u ≤ 3*t ∧ -(t:ℤ) ≤ 3*v ∧ 3*v ≤ t ∧
      (t:ℤ)^2 ∣ v*a-b*u := by
  let : NeZero (t^2) := ⟨pow_ne_zero _ (by omega)⟩
  let L := fun w : Fin (3*t+1) × Fin (t/3+1) =>
    (((w.2.val:ℤ)*a-b*(w.1.val:ℤ) : ℤ) : ZMod (t^2))
  have hc : Fintype.card (ZMod (t^2)) <
      Fintype.card (Fin (3*t+1) × Fin (t/3+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    nlinarith [show t < 3*(t/3+1) by omega]
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt L hc
  refine ⟨(x.1.val:ℤ)-y.1.val,(x.2.val:ℤ)-y.2.val,?_,by omega,by omega,by omega,by omega,?_⟩
  · by_contra! h
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have hv := sub_eq_zero.mpr he
    dsimp only [L] at hv
    rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
    push_cast at hv
    convert hv using 1
    ring

lemma norm_range (t : ℕ) (u v : ℤ) (hne : u ≠ 0 ∨ v ≠ 0)
    (hu : -(3*(t:ℤ)) ≤ u) (hu' : u ≤ 3*t)
    (hv : -(t:ℤ) ≤ 3*v) (hv' : 3*v ≤ t) :
    let w : QuadraticAlgebra ℤ (-128) 1 := ⟨u,v⟩
    0 < w.norm ∧ 9*w.norm ≤ 218*(t:ℤ)^2 := by
  dsimp only [norm_def]
  constructor
  · have h : 0 < u^2+v^2 := by
      rcases hne with h|h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
    nlinarith [sq_nonneg (u+v),sq_nonneg v]
  · have ha := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu')
    have hb := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hv')
    have hab : u*v ≤ (t:ℤ)^2 := by
      have h₀ := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv')
      have h₁ := mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv)
      nlinarith only [h₀,h₁]
    nlinarith only [ha,hb,hab]

end ShortVector


section Denominators
open QuadraticAlgebra

set_option maxHeartbeats 900000 in
lemma trace_five (η : QuadraticAlgebra ℤ (-128) 1) :
    let s := 2*η.re+η.im
    s^5 = 2*(η^5).re+(η^5).im + 5*η.norm*s*(s^2-η.norm) := by
  simp only [norm_def,pow_succ,pow_zero,re_one,im_one,re_mul,im_mul]
  ring

/-- A rational prime not dividing 511 has reduced residue algebra. -/
lemma prime_root (η : QuadraticAlgebra ℤ (-128) 1) {k : ℤ}
    (hp : Prime k) (hs : ¬ k ∣ 511)
    (he : (k:QuadraticAlgebra ℤ (-128) 1) ∣ η^5) :
    ∃ v : QuadraticAlgebra ℤ (-128) 1, η = v*(k:QuadraticAlgebra ℤ (-128) 1) := by
  obtain ⟨d,hd⟩ := he
  have hn := congrArg QuadraticAlgebra.norm hd
  rw [map_pow,map_mul,norm_intCast] at hn
  have hk' : k ∣ η.norm := by
    apply hp.dvd_of_dvd_pow (n := 5)
    rw [hn]
    exact dvd_mul_of_dvd_left (dvd_pow_self k (by decide : (2:ℕ) ≠ 0)) _
  let s := 2*η.re+η.im
  have ht : k ∣ s := by
    apply hp.dvd_of_dvd_pow (n := 5)
    have h5 := trace_five η
    change s^5 = _ at h5
    rw [h5,hd]
    simp only [re_mul,im_mul,re_intCast,im_intCast,mul_zero,zero_mul,add_zero]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_mul_right k _) _)
      (dvd_mul_right k _)) (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hk' _) _) _)
  have hD : k ∣ 511 * η.im^2 := by
    rw [show 511*η.im^2 = 4*η.norm-s^2 by dsimp only [s,norm_def]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hk' 4) (dvd_pow ht (by decide : (2:ℕ) ≠ 0))
  have hi := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hD).resolve_left hs)
  have hr : k ∣ η.re := by
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [show η.re^2 = η.norm - (η.re+128*η.im)*η.im by rw [norm_def];ring]
    exact dvd_sub hk' (dvd_mul_of_dvd_right hi _)
  obtain ⟨r,hr⟩ := hr
  obtain ⟨i,hi⟩ := hi
  refine ⟨⟨r,i⟩,?_⟩
  ext <;> simp [hr,hi] <;> ring

lemma divide_prime (η d : QuadraticAlgebra ℤ (-128) 1) {k : ℤ}
    (hp : Prime k) (hs : ¬ k ∣ 511)
    (he : η^5 = d * (k:QuadraticAlgebra ℤ (-128) 1)^5) :
    ∃ v : QuadraticAlgebra ℤ (-128) 1, v^5 = d := by
  have hd : (k:QuadraticAlgebra ℤ (-128) 1) ∣ η^5 := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : (5:ℕ) ≠ 0)) _
  obtain ⟨v,hv⟩ := prime_root η hp hs hd
  rw [hv,mul_pow,← Int.cast_pow] at he
  refine ⟨v,?_⟩
  have hnz := pow_ne_zero 5 hp.ne_zero
  ext
  · apply mul_right_cancel₀ hnz
    simpa only [re_mul,re_intCast,im_intCast,Int.cast_id,mul_zero,add_zero] using congrArg QuadraticAlgebra.re he
  · apply mul_right_cancel₀ hnz
    simpa only [im_mul,re_intCast,im_intCast,Int.cast_id,mul_zero,add_zero,zero_add] using congrArg QuadraticAlgebra.im he

/-- Content two actually forces content 32 because the original norm is odd. -/
lemma parity_lift (α η d : QuadraticAlgebra ℤ (-128) 1)
    (ho : Odd α.norm) (hd : η^5 = α*d)
    (hr : (2:ℤ) ∣ d.re) (hi : (2:ℤ) ∣ d.im) : (32:ℤ) ∣ d.im := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨i,hi⟩ := hi
  have he : ((2:ℤ):QuadraticAlgebra ℤ (-128) 1) ∣ η^5 := by
    rw [hd]
    apply dvd_mul_of_dvd_right
    refine ⟨⟨r,i⟩,?_⟩
    ext <;> simp [hr,hi]
  have hp : Prime (2:ℤ) := by norm_num
  obtain ⟨v,hv⟩ := prime_root η hp (by decide) he
  have heq : algebraMap ℤ (QuadraticAlgebra ℤ (-128) 1) α.norm*d =
      ((32:ℤ):QuadraticAlgebra ℤ (-128) 1) * (star α * v^5) := by
    rw [algebraMap_norm_eq_mul_star,mul_comm α (star α),mul_assoc,← hd,hv]
    push_cast
    ring
  have hdiv : (32:ℤ) ∣ α.norm*d.im := by
    refine ⟨(star α * v^5).im,?_⟩
    simpa using congrArg QuadraticAlgebra.im heq
  have hc : IsCoprime (2:ℤ) α.norm := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨-j,1,by rw [hj];ring⟩
  have hcp : IsCoprime ((2:ℤ)^5) α.norm := hc.pow_left
  norm_num at hcp
  exact hcp.dvd_of_dvd_mul_left hdiv


end Denominators

section Residual
open QuadraticAlgebra

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Multiplying the norm equation by four leaves one square to test
for each possible nonzero imaginary coordinate. -/
lemma residual_table :
    (List.range 25).all (fun c => (List.range 249).all (fun i =>
      let s := Nat.sqrt (4*c^5-511*(i+1)^2)
      decide (s^2 + 511*(i+1)^2 = 4*c^5 → 4 ∣ i+1 ∧ 4 ∣ s ∧ ¬32 ∣ i+1))) = true := by
  decide +kernel

lemma bounded_form {s b c : ℕ} (hc : c ≤ 24)
    (h : s^2+511*b^2 = 4*c^5) (hn : b ≠ 0) : 4 ∣ b ∧ 4 ∣ s ∧ ¬32 ∣ b := by
  have h₁ := Nat.pow_le_pow_left hc 5
  have hb : b < 250 := by
    by_contra! he
    have h₂ := Nat.pow_le_pow_left he 2
    omega
  obtain ⟨i,hi⟩ : ∃ i, b=i+1 := ⟨b-1,by omega⟩
  subst b
  have ht := residual_table
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  have hr := ht c (by omega) i (by omega)
  rw [show 4*c^5-511*(i+1)^2 = s^2 by omega,Nat.sqrt_eq'] at hr
  exact hr h

lemma rational_small (d : QuadraticAlgebra ℤ (-128) 1) (c : ℤ)
    (hc : 0 < c) (hsmall : c ≤ 24) (h : d.norm = c^5)
    (hlift : (2:ℤ) ∣ d.re → (2:ℤ) ∣ d.im → (32:ℤ) ∣ d.im) :
    d.im = 0 := by
  have h' : (2*d.re+d.im)^2 + 511*d.im^2 = 4*c^5 := by
    rw [← h,norm_def]
    ring
  have h'' : (2*d.re+d.im).natAbs^2+511*d.im.natAbs^2 = 4*c.toNat^5 := by
    zify
    rw [Int.toNat_of_nonneg hc.le,sq_abs,sq_abs]
    exact h'
  by_contra hne
  obtain ⟨hb,hs,hn⟩ := bounded_form (by omega : c.toNat ≤ 24) h'' (by omega)
  have hb' : (4:ℤ) ∣ d.im := Int.dvd_natAbs.mp (by exact_mod_cast hb)
  have hs' : (4:ℤ) ∣ 2*d.re+d.im := Int.dvd_natAbs.mp (by exact_mod_cast hs)
  have hh := hlift (by omega) (by omega)
  exact hn (by exact_mod_cast (Int.dvd_natAbs.mpr hh))

/-- Small rational residuals are already fifth powers of integers. -/
lemma rational_fifth {z c : ℤ} (hc : 0 < c) (hsmall : c ≤ 24) (hz : z^2 = c^5) :
    ∃ w : ℤ, (w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4) ∧ (z = w^5 ∨ z = -w^5) := by
  have hs : IsSquare c := by
    have hd : (c^2)^2 ∣ z^2 := ⟨c,by rw [hz];ring⟩
    obtain ⟨w,hw⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp hd
    refine ⟨w,?_⟩
    apply mul_left_cancel₀ (show c^4 ≠ 0 by positivity)
    rw [hw] at hz
    linear_combination -hz
  obtain ⟨w,hw⟩ := hs
  let v := |w|
  have hv : v^2 = c := by rw [show v = |w| from rfl,sq_abs,sq,hw]
  have hv0 : 0 ≤ v := abs_nonneg _
  have hl : v < 5 := by nlinarith
  have hu : v ≠ 0 := by rintro h; rw [h] at hv; norm_num at hv; omega
  refine ⟨v,by omega,?_⟩
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [hz,← hv,← pow_mul,← pow_mul]

end Residual


section Descent
open QuadraticAlgebra

/-- The linear condition is Tr(ωα)=1, for ω²=ω−128. -/
lemma conjugate_coprime (α : QuadraticAlgebra ℤ (-128) 1)
    (h : α.re-255*α.im = 1) : IsCoprime α (star α) := by
  refine ⟨⟨0,1⟩,⟨1,-1⟩,?_⟩
  ext <;> simp <;> linarith

lemma short_multiple {t : ℕ} (ht : 1 ≤ t)
    (α : QuadraticAlgebra ℤ (-128) 1) (h : α.re-255*α.im = 1)
    (hn : α.norm = (t:ℤ)^10) :
    ∃ η : QuadraticAlgebra ℤ (-128) 1,
      0 < η.norm ∧ 9*η.norm ≤ 218*(t:ℤ)^2 ∧ α ∣ η^5 := by
  obtain ⟨u,v,hnz,hu,hu',hv,hv',k,hk⟩ := small_vector t ht α.re α.im
  let η : QuadraticAlgebra ℤ (-128) 1 := ⟨u,v⟩
  have hη := norm_range t u v hnz hu hu' hv hv'
  refine ⟨η,hη.1,hη.2,?_⟩
  have hc : (η * star α).re = (t:ℤ)^2 *
      ((u-255*v)*(t:ℤ)^8+(255*α.re+383*α.im)*k) := by
    rw [norm_def] at hn
    simp only [η,re_mul,re_star,im_star]
    linear_combination
      -(u*(α.re+α.im)+128*α.im*v) * h + (u-255*v)*hn +
        (255*α.re+383*α.im)*hk
  have hd : (η * star α).im = (t:ℤ)^2*k := by
    simp only [η,im_mul,re_star,im_star]
    linarith only [hk]
  let β : QuadraticAlgebra ℤ (-128) 1 :=
    ⟨(u-255*v)*(t:ℤ)^8+(255*α.re+383*α.im)*k,k⟩
  have hβ : η * star α = (algebraMap ℤ _ ((t:ℤ)^2))*β := by
    ext
    · simpa only [β,re_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using hc
    · simpa only [β,im_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using hd
  apply (show IsCoprime α ((star α)^5) from
    (conjugate_coprime α h).pow_right).dvd_of_dvd_mul_right
  rw [← mul_pow,hβ,mul_pow,← map_pow,← pow_mul]
  change α ∣ algebraMap ℤ _ ((t:ℤ)^10)*β^5
  rw [← hn,algebraMap_norm_eq_mul_star,mul_assoc]
  exact dvd_mul_right _ _

lemma small_power {t : ℕ} (ht : 1 ≤ t) (ho : Odd t)
    (α : QuadraticAlgebra ℤ (-128) 1) (h : α.re-255*α.im = 1)
    (hn : α.norm = (t:ℤ)^10) :
    ∃ (η : QuadraticAlgebra ℤ (-128) 1) (w : ℤ),
      (w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4) ∧ η^5 = α * (w:QuadraticAlgebra ℤ (-128) 1)^5 := by
  obtain ⟨η,hpos,hb,d,hd⟩ := short_multiple ht α h hn
  have hh := congrArg QuadraticAlgebra.norm hd
  rw [map_pow,map_mul,hn,show 10 = (2:ℕ)*5 by decide,pow_mul] at hh
  obtain ⟨c,hc⟩ :=
    (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (5:ℕ) ≠ 0)).mp
      (show ((t:ℤ)^2)^5 ∣ η.norm^5 from ⟨d.norm,hh⟩)
  have ht' : 0 < (t:ℤ)^2 := by positivity
  rw [hc] at hpos hb hh
  have hc₀ := pos_of_mul_pos_right hpos ht'.le
  have hle : c ≤ 24 := by
    have hs : 9*c ≤ 218 := by
      apply le_of_mul_le_mul_left _ ht'
      linarith only [hb]
    omega
  rw [mul_pow] at hh
  have hnorm : d.norm = c^5 :=
    (mul_left_cancel₀ (pow_ne_zero _ ht'.ne') hh).symm
  have htodd : Odd (t:ℤ) := by exact_mod_cast ho
  have hodd : Odd α.norm := by rw [hn]; exact htodd.pow
  have hzero := rational_small d c hc₀ hle hnorm (parity_lift α η d hodd hd)
  have hr : d = (d.re : QuadraticAlgebra ℤ (-128) 1) := by ext <;> simp [hzero]
  have hsq : d.re^2 = c^5 := by
    rw [← hnorm,hr,norm_intCast] <;> simp
  obtain ⟨w,hw,hww⟩ := rational_fifth hc₀ hle hsq
  rcases hww with he|he
  · refine ⟨η,w,hw,?_⟩
    calc
      η^5 = α*d := hd
      _ = α*(d.re : QuadraticAlgebra ℤ (-128) 1) := congrArg (α * ·) hr
      _ = _ := by rw [he,Int.cast_pow]
  · refine ⟨-η,w,hw,?_⟩
    rw [show (-η)^5 = -(η^5) by ring,hd]
    have hd' : d = (-((w:QuadraticAlgebra ℤ (-128) 1)^5)) := by
      exact hr.trans (by rw [he,Int.cast_neg,Int.cast_pow])
    rw [hd',mul_neg,neg_neg]

end Descent


section Extraction
open QuadraticAlgebra

theorem principal (t : ℕ) (ht : 1 ≤ t) (ho : Odd t)
    (α : QuadraticAlgebra ℤ (-128) 1) (h : α.re-255*α.im = 1)
    (hn : α.norm = (t:ℤ)^10) :
    ∃ β : QuadraticAlgebra ℤ (-128) 1, β^5 = α := by
  obtain ⟨η,w,hw,he⟩ := small_power ht ho α h hn
  have h2 : Prime (2:ℤ) := by norm_num
  have h3 : Prime (3:ℤ) := by norm_num
  have hd2 : ¬ (2:ℤ) ∣ 511 := by decide
  have hd3 : ¬ (3:ℤ) ∣ 511 := by decide
  rcases hw with rfl|rfl|rfl|rfl
  · exact ⟨η, by simpa using he⟩
  · exact divide_prime η α h2 hd2 he
  · exact divide_prime η α h3 hd3 he
  · let γ := α * (((2:ℤ):QuadraticAlgebra ℤ (-128) 1)^5)
    have hγ : η^5 = γ * (((2:ℤ):QuadraticAlgebra ℤ (-128) 1)^5) := by
      rw [he]
      dsimp only [γ]
      push_cast
      ring
    obtain ⟨v,hv⟩ := divide_prime η γ h2 hd2 hγ
    exact divide_prime v α h2 hd2 hv

end Extraction


section Quintic
open QuadraticAlgebra

/-- The sign of y can be chosen so that y=1+256h. -/
lemma orientation {T y : ℤ} (he : 512*T - 511*y^2 = 1) :
    ∃ h : ℤ, T = 1 + 511*h + 65408*h^2 := by
  have hodd : ¬ (2:ℤ) ∣ y := by
    intro hy
    have := dvd_pow hy (by decide : (2:ℕ) ≠ 0)
    omega
  obtain ⟨Y,hY,j,hj⟩ : ∃ Y : ℤ, Y^2 = y^2 ∧ (4:ℤ) ∣ Y-1 := by
    by_cases h : (4:ℤ) ∣ y-1
    · exact ⟨y,rfl,h⟩
    exact ⟨-y,by ring,by omega⟩
  have hy : Y = 4*j+1 := by omega
  have hd : (256:ℤ) ∣ (Y-1)*(2*j+1) := by
    refine ⟨Y^2-T,?_⟩
    rw [← hY] at he
    rw [hy] at he ⊢
    linarith only [he]
  have hc : IsCoprime (2:ℤ) (2*j+1) := ⟨-j,1,by ring⟩
  have hc' : IsCoprime ((2:ℤ)^8) (2*j+1) := hc.pow_left
  norm_num at hc'
  obtain ⟨h,hh⟩ := hc'.dvd_of_dvd_mul_right hd
  have hY' : Y = 256*h+1 := by omega
  rw [← hY,hY'] at he
  refine ⟨h,?_⟩
  linarith only [he]

set_option maxHeartbeats 1300000 in
lemma trace_form (η : QuadraticAlgebra ℤ (-128) 1) :
    let x := η.re
    let y := η.im
    (η^5).re-255*(η^5).im = x^5 - 1275*x^4*y - 3830*x^3*y^2 + 322570*x^2*y^3 +
      406405*x*y^4 - 4047615*y^5 := by
  simp only [pow_succ,pow_zero,re_one,im_one,re_mul,im_mul]
  ring

theorem tenth (h₂ : H2) {t : ℕ} (ht : 1 ≤ t) (ho : Odd t) (y : ℤ)
    (he : 512*(t:ℤ)^10 - 511*y^2 = 1) : t = 1 := by
  obtain ⟨b,hb⟩ := orientation he
  let α : QuadraticAlgebra ℤ (-128) 1 := ⟨1+255*b,b⟩
  have h : α.re-255*α.im = 1 := by simp [α]
  have hn : α.norm = (t:ℤ)^10 := by rw [hb,norm_def]; dsimp only [α];ring
  obtain ⟨η,hη⟩ := principal t ht ho α h hn
  have hi : η.im = 0 := by
    apply h₂ η.re
    have hF := trace_form η
    rw [hη,h] at hF
    exact hF.symm
  have hzero : b = 0 := by
    have hi' := congrArg QuadraticAlgebra.im hη
    simpa [α,pow_succ,hi] using hi'.symm
  rw [hzero] at hb
  norm_num at hb
  exact hb

end Quintic


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382608
/-- The companion quotient is integral: a polynomial difference has a factor r-1. -/
lemma companion (A : ℤ) (ha : 3 ≤ A) {n : ℕ} (hn : Odd n) :
    ∃ y : ℤ, (T ℤ (n:ℤ)).eval (A-1) + 1 - (A-2)*y^2 = 2 := by
  obtain ⟨i,hi⟩ := hn
  have hi' : (n:ℤ) = 2*(i:ℤ)+1 := by exact_mod_cast hi
  have h := (odd_trace_identities (A-1) i).2
  have h₁ := Polynomial.sub_dvd_eval_sub (A-1) 1 (T ℤ ((i:ℤ)+1))
  have h₂ := Polynomial.sub_dvd_eval_sub (A-1) 1 (T ℤ (i:ℤ))
  rw [T_eval_one] at h₁ h₂
  obtain ⟨y,hy⟩ := dvd_sub h₁ h₂
  rw [sub_sub_sub_cancel_right] at hy
  rw [hy,mul_pow] at h
  have he := mul_left_cancel₀ (show A-1-1 ≠ 0 by omega)
    (show (A-1-1)*((T ℤ (2*(i:ℤ)+1)).eval (A-1)-1) = (A-1-1)*((A-1-1)*y^2) by
      rw [h]; ring)
  refine ⟨y,?_⟩
  rw [hi']
  linarith only [he]



lemma norm_solution {n t e : ℕ} (he : e = 8 ∨ e = 10 ∨ e = 12) (hn : Odd n)
    (h : (T ℤ (n:ℤ)).eval ((2:ℤ)^e-1) + 1 = ((2*t:ℕ):ℤ)^e) :
    ∃ y : ℤ, 2^(e-1)*(t:ℤ)^e - (2^(e-1)-1)*y^2 = 1 := by
  have hA : (3:ℤ) ≤ 2^e := by rcases he with rfl|rfl|rfl <;> norm_num
  obtain ⟨y,hy⟩ := companion _ hA hn
  rw [h,Nat.cast_mul,Nat.cast_ofNat,mul_pow] at hy
  have hpow : (2:ℤ)^e=2^(e-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hpow] at hy
  exact ⟨y, by linarith only [hy]⟩

lemma quartic_case (h₁ : H1) {e t u : ℕ} (he : e = 8 ∨ e = 12)
    (ht : 1 < t) (hu : 1 < u) (x y : ℤ)
    (hx : 2^(e-1)*(t:ℤ)^e - (2^(e-1)-1)*x^2 = 1)
    (hy : 2^(e-1)*(u:ℤ)^e - (2^(e-1)-1)*y^2 = 1) : t = u := by
  have hc : (2:ℤ)^(e-1) = 128 ∨ (2:ℤ)^(e-1) = 2048 := by
    rcases he with rfl|rfl <;> norm_num
  obtain ⟨k,hk⟩ : 4 ∣ e := by omega
  have hk0 : k ≠ 0 := by omega
  have htk : 1 < (t:ℤ)^k := by exact_mod_cast ht.trans_le (Nat.le_self_pow hk0 _)
  have huk : 1 < (u:ℤ)^k := by exact_mod_cast hu.trans_le (Nat.le_self_pow hk0 _)
  have h := h₁ _ _ _ x y hc htk huk
    (by rw [← pow_mul,Nat.mul_comm k 4,← hk];exact hx)
    (by rw [← pow_mul,Nat.mul_comm k 4,← hk];exact hy)
  exact Nat.pow_left_injective hk0 (show t^k = u^k by exact_mod_cast h)

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H1_R2.H3 := by
  intro h₁ h₂ e p q t u he _ hop _ hoq ht hu hrough _ hpt hqu
  have htl : 1 < t := lt_of_le_of_lt (Nat.one_le_pow (p-1) 2 (by decide)) ht
  have hul : 1 < u := lt_of_le_of_lt (Nat.one_le_pow (q-1) 2 (by decide)) hu
  obtain ⟨x,hx⟩ := norm_solution he hop hpt
  obtain ⟨y,hy⟩ := norm_solution he hoq hqu
  have htu : t = u := by
    by_cases h : e = 10
    · subst e
      have htodd : Odd t := by
        apply Nat.not_even_iff_odd.mp
        intro hev
        have hr := (hrough 2 Nat.prime_two (even_iff_two_dvd.mp hev)).2.1
        exact hr (dvd_refl _)
      have heq := tenth h₂ htl.le htodd x (by norm_num at hx;exact hx)
      exact (htl.ne' heq).elim
    exact quartic_case h₁ (by omega : e = 8 ∨ e = 12) htl hul x y hx hy
  obtain ⟨V,hv⟩ := realize
  have hA : 3 ≤ (2:ℕ)^e := large_seed (by decide) (by omega)
  apply (mono_value V hv hA).injective
  have hh : (V (2^e) p:ℤ) = V (2^e) q := by
    rw [hv _ _ hA,hv _ _ hA,Nat.cast_pow,Nat.cast_ofNat,hpt,hqu,htu]
  exact_mod_cast hh

end OMA.R_arxiv_1801_04770_R2_H1_R2_H3_R1

import OMAReductions.R_arxiv_1801_04770_R2_H3_R1_H1_R2
import Mathlib

/-!
# Local certificates and fourteen septic norm forms

Three of the twelve parameter pairs are directly excluded by congruences.
For the others reduce the inverse of I=(a,2+uz), z²=-2d, to a small
lattice J=(c,b+z). The ramified ideal P=(2,z) has square (2).
If IJ=(η) and P J^p=(δ), then a choice of sign gives αδ=2η^p.

The first input concerns only finitely many lattices and residue tests.
The second consists of fourteen fixed binary forms, all of degree seven.
The ramified representative for d=265 is eliminated separately.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383779 (Gauss reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383195 (parent)

namespace OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2_H2_R1

open OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2
open Zsqrtd

/-- A local certificate or one of the explicitly listed generators.
When d=229, c=13, b=6 use the equivalent representative (38,6)
to avoid a factor 13 in the leading norm coefficient. -/
def H1 : Prop :=
  ∀ d p c b : ℕ,
    ((p=7 ∧ (d=67 ∨ d=139 ∨ d=187 ∨ d=227 ∨ d=247 ∨ d=251 ∨ d=253 ∨ d=265)) ∨
      (p=13 ∧ d=229)) →
    ((0<c ∧ c≤28 ∧ 2*b≤c ∧ c^2≤b^2+2*d ∧ c ∣ b^2+2*d ∧
        ¬(d=229 ∧ c=13 ∧ b=6)) ∨ (d=229 ∧ c=38 ∧ b=6)) →
    let D := -(2*(d:ℤ))
    let J : Ideal (Zsqrtd D) := Ideal.span {(c:Zsqrtd D),⟨(b:ℤ),1⟩}
    let P : Ideal (Zsqrtd D) := Ideal.span {2,⟨0,1⟩}
    J * Ideal.map (starRingEnd _) J = Ideal.span {(c:Zsqrtd D)} →
    (∃ δ, P*J^p = Ideal.span {δ}) →
    ∃ x y : ℤ,
      let δ : Zsqrtd D := ⟨x,y⟩
      P*J^p = Ideal.span {δ} ∧
      ((∃ q : ℕ, 1<q ∧ q≤169 ∧ ∀ r s : ℤ,
        (star δ * (⟨r,s⟩ : Zsqrtd D)^p).re % (q:ℤ) ≠ δ.norm % (q:ℤ)) ∨
       (p=7 ∧ ((d,c,b,x,y) = (265,2,0,16,0) ∨
         (d,c,b,x,y) ∈ ([
        (67,3,1,32,5),
        (67,5,1,-242,-27),
        (139,14,4,14320,-144),
        (139,18,8,-30544,1024),
        (187,13,4,10290,-229),
        (187,18,2,34640,256),
        (187,19,5,39492,781),
        (227,5,1,-282,13),
        (227,13,1,-6878,415),
        (251,11,2,2412,-257),
        (251,19,7,42280,17),
        (253,13,1,8640,-317),
        (265,18,8,26512,992),
        (265,22,8,-18576,-2960)] : List (ℕ × ℕ × ℕ × ℤ × ℤ)))))

/-- Fourteen fixed septic equations. Dividing both sides of each
excluded equality by the norm of δ gives right-hand side one. -/
def H2 : Prop :=
  ∀ (d c b : ℕ) (x y : ℤ), (d,c,b,x,y) ∈ ([
        (67,3,1,32,5),
        (67,5,1,-242,-27),
        (139,14,4,14320,-144),
        (139,18,8,-30544,1024),
        (187,13,4,10290,-229),
        (187,18,2,34640,256),
        (187,19,5,39492,781),
        (227,5,1,-282,13),
        (227,13,1,-6878,415),
        (251,11,2,2412,-257),
        (251,19,7,42280,17),
        (253,13,1,8640,-317),
        (265,18,8,26512,992),
        (265,22,8,-18576,-2960)] : List (ℕ × ℕ × ℕ × ℤ × ℤ)) →
    let D := -(2*(d:ℤ))
    let δ : Zsqrtd D := ⟨x,y⟩
    ∀ U V : ℤ,
      (star δ * (⟨(c:ℤ)*U+b*V,V⟩ : Zsqrtd D)^7).re ≠ δ.norm


section Cancel
variable {R : Type} [CommRing R] [IsDomain R]

lemma principal_cancel {I J : Ideal R} {x : R} (hx : x ≠ 0)
    (h : I*J = Ideal.span {x}) (hi : ∃ a, I = Ideal.span {a}) :
    ∃ b, J = Ideal.span {b} := by
  obtain ⟨a,rfl⟩ := hi
  have hm : x ∈ Ideal.span {a} * J := by rw [h]; exact Ideal.subset_span (by simp)
  obtain ⟨b,_,hb⟩ := Ideal.mem_span_singleton_mul.mp hm
  have ha : a ≠ 0 := fun e => hx (by rw [← hb,e,zero_mul])
  refine ⟨b,(Ideal.span_singleton_mul_right_inj ha).mp ?_⟩
  rw [h,Ideal.span_singleton_mul_span_singleton,hb]

end Cancel

set_option maxHeartbeats 3600000 in
lemma reduce_inverse {d a u e : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : 0 < d) (hu : d ≤ 300) (ha : Odd a)
    (he : 0 < e) (hs : d*u^2+2=a^e) :
    let D := -(2*(d:ℤ))
    let I : Ideal (Zsqrtd D) := Ideal.span {(a:Zsqrtd D),⟨2,(u:ℤ)⟩}
    ∃ (c : ℕ) (r : ℤ),
      let J : Ideal (Zsqrtd D) := Ideal.span {(c:Zsqrtd D),⟨r,1⟩}
      (((0<c ∧ c≤28 ∧ 2*r.natAbs≤c ∧ c^2≤r.natAbs^2+2*d ∧ c ∣ r.natAbs^2+2*d ∧
          ¬(d=229 ∧ c=13 ∧ r.natAbs=6)) ∨ (d=229 ∧ c=38 ∧ r.natAbs=6))) ∧
      (∃ w : Zsqrtd D, w ≠ 0 ∧ I * J = Ideal.span {w}) ∧
      J * Ideal.map (starRingEnd _) J = Ideal.span {(c:Zsqrtd D)} := by
  let lattice (d c : ℕ) (b : ℤ) : Ideal (Zsqrtd (-(2*(d:ℤ)))) :=
    Ideal.span {(c:(Zsqrtd (-(2*(d:ℤ))))),⟨b,1⟩}

  let conjugate {d : ℕ} (J : Ideal (Zsqrtd (-(2*(d:ℤ))))) : Ideal (Zsqrtd (-(2*(d:ℤ)))) :=
    Ideal.map (starRingEnd ((Zsqrtd (-(2*(d:ℤ)))))) J

  let represents {d : ℕ} (I : Ideal (Zsqrtd (-(2*(d:ℤ))))) (c : ℕ) (b : ℤ) : Prop :=
    (∃ w : (Zsqrtd (-(2*(d:ℤ)))), w ≠ 0 ∧ I * lattice d c b = Ideal.span {w}) ∧
    lattice d c b * conjugate (lattice d c b) = Ideal.span {(c:(Zsqrtd (-(2*(d:ℤ)))))}

  have conj_mul {d : ℕ} (I J : Ideal (Zsqrtd (-(2*(d:ℤ))))) :
      conjugate (I*J) = conjugate I * conjugate J := Ideal.map_mul _ _ _

  have conj_one {d : ℕ} (x : (Zsqrtd (-(2*(d:ℤ))))) :
      conjugate (Ideal.span {x}) = Ideal.span {star x} := by
    unfold conjugate
    rw [Ideal.map_span,Set.image_singleton,starRingEnd_apply]

  have conj_pair {d : ℕ} (c : ℕ) (x : (Zsqrtd (-(2*(d:ℤ))))) :
      conjugate (Ideal.span {(c:(Zsqrtd (-(2*(d:ℤ))))),x}) = Ideal.span {(c:(Zsqrtd (-(2*(d:ℤ))))),star x} := by
    unfold conjugate
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_natCast,starRingEnd_apply]

  have nonzero_scalar {d : ℕ} {a : ℕ} (ha : 0 < a) : (a:(Zsqrtd (-(2*(d:ℤ))))) ≠ 0 := by
    intro h
    have hh := congrArg Zsqrtd.re h
    simp at hh
    omega

  have nonzero_second (d : ℕ) (b : ℤ) : (⟨b,1⟩ : (Zsqrtd (-(2*(d:ℤ))))) ≠ 0 := by
    intro h
    have hh := congrArg Zsqrtd.im h
    norm_num at hh

  have norm_pair {d : ℕ} {c k : ℕ} {b : ℤ} (hn : b^2+2*(d:ℤ)=(c:ℤ)*k) :
      (⟨b,1⟩ : (Zsqrtd (-(2*(d:ℤ))))) * ⟨-b,1⟩ = -((k:(Zsqrtd (-(2*(d:ℤ)))))*c) := by
    ext <;> simp
    linarith

  have lattice_shift (d c : ℕ) (b t : ℤ) :
      lattice d c (b+c*t) = lattice d c b := by
    unfold lattice
    have h : (⟨b+(c:ℤ)*t,1⟩ : (Zsqrtd (-(2*(d:ℤ))))) = ⟨b,1⟩ + (c:(Zsqrtd (-(2*(d:ℤ)))))*(t:ℤ) := by
      ext <;> simp
    rw [h,Ideal.span_pair_add_left_mul]

  have lattice_step {d : ℕ} {c k : ℕ} {b : ℤ} (hn : b^2+2*(d:ℤ)=(c:ℤ)*k) :
      Ideal.span {(⟨b,1⟩ : (Zsqrtd (-(2*(d:ℤ)))))} * lattice d k (-b) =
        Ideal.span {(k:(Zsqrtd (-(2*(d:ℤ)))))} * lattice d c b := by
    unfold lattice
    rw [Ideal.span_insert,Ideal.span_insert,Ideal.mul_sup,Ideal.mul_sup]
    simp only [Ideal.span_singleton_mul_span_singleton,norm_pair hn,Ideal.span_singleton_neg]
    rw [mul_comm (⟨b,1⟩ : (Zsqrtd (-(2*(d:ℤ))))) (k:(Zsqrtd (-(2*(d:ℤ))))),sup_comm]

  have shift_rep {d : ℕ} {I : Ideal (Zsqrtd (-(2*(d:ℤ))))} {c : ℕ} {b : ℤ}
      (hi : represents I c b) (t : ℤ) : represents I c (b+c*t) := by
    unfold represents
    rw [lattice_shift]
    exact hi

  have swap_rep {I : Ideal (Zsqrtd (-(2*(d:ℤ))))} {c k : ℕ} {b : ℤ}
      (hi : represents I c b) (hk : 0 < k) (hn : b^2+2*(d:ℤ)=(c:ℤ)*k) :
      represents I k (-b) := by
    obtain ⟨⟨w,hw,hI⟩,hN⟩ := hi
    let q : (Zsqrtd (-(2*(d:ℤ)))) := ⟨b,1⟩
    have hq : q ≠ 0 := nonzero_second d b
    have h₁ : Ideal.span {q} * lattice d k (-b) =
        Ideal.span {(k:(Zsqrtd (-(2*(d:ℤ)))))} * lattice d c b := lattice_step hn
    have h₂ : Ideal.span {star q} * conjugate (lattice d k (-b)) =
        Ideal.span {(k:(Zsqrtd (-(2*(d:ℤ)))))} * conjugate (lattice d c b) := by
      have h := congrArg conjugate h₁
      rwa [conj_mul,conj_mul,conj_one,conj_one,star_natCast] at h
    have hh : Ideal.span {q} * (I*lattice d k (-b)) = Ideal.span {(k:(Zsqrtd (-(2*(d:ℤ)))))*w} := by
      rw [mul_left_comm _ I,h₁,mul_left_comm I,hI,Ideal.span_singleton_mul_span_singleton]
    have hnz : (k:(Zsqrtd (-(2*(d:ℤ)))))*w ≠ 0 := mul_ne_zero (nonzero_scalar hk) hw
    obtain ⟨u,hu⟩ := principal_cancel hnz hh ⟨q,rfl⟩
    have hu' : u ≠ 0 := by
      rw [hu,Ideal.span_singleton_mul_span_singleton] at hh
      intro e
      rw [e,mul_zero,Ideal.span_singleton_eq_bot.mpr rfl] at hh
      exact hnz (Ideal.span_singleton_eq_bot.mp hh.symm)
    refine ⟨⟨u,hu',hu⟩,?_⟩
    have hz : q*star q ≠ 0 := mul_ne_zero hq (star_ne_zero.mpr hq)
    apply (Ideal.span_singleton_mul_right_inj hz).mp
    rw [← Ideal.span_singleton_mul_span_singleton,mul_mul_mul_comm,h₁,h₂,mul_mul_mul_comm,hN]
    have hqq : q*star q = (k:(Zsqrtd (-(2*(d:ℤ)))))*c := by
      rw [← Zsqrtd.norm_eq_mul_conj]
      have H : q.norm=(k:ℤ)*c := by dsimp [q,Zsqrtd.norm_def];linarith
      rw [H];push_cast;rfl
    rw [Ideal.span_singleton_mul_span_singleton q (star q),hqq,
        ← Ideal.span_singleton_mul_span_singleton]
    ac_rfl

  have reduce_small {I : Ideal (Zsqrtd (-(2*(d:ℤ))))} (hd : 0 < d) (hu : d ≤ 300)
      {a : ℕ} {b : ℤ} (ha : 0 < a) (h : represents I a b)
      (hn : (a:ℤ) ∣ b^2+2*(d:ℤ)) :
      ∃ (c : ℕ) (r : ℤ), 0 < c ∧ c ≤ 28 ∧ 2*r.natAbs ≤ c ∧
        (c:ℤ)^2 ≤ r^2+2*(d:ℤ) ∧ (c:ℤ) ∣ r^2+2*(d:ℤ) ∧ represents I c r := by
    induction a using Nat.strong_induction_on generalizing b with
    | h a ih =>
      let r := b.bmod a
      have hr : r = b+(a:ℤ)*(-(b.bdiv a)) := by
        unfold r
        rw [Int.bmod_eq_self_sub_mul_bdiv]
        ring
      have hh : represents I a r := by rw [hr];exact shift_rep h _
      have h0 : 2*r.natAbs ≤ a := by
        have h1 := Int.le_bmod (x:=b) ha
        have h2 := Int.bmod_lt (x:=b) ha
        unfold r
        omega
      have hx : (a:ℤ) ∣ r^2 + 2*(d:ℤ) := by
        obtain ⟨q,hq⟩ := hn
        refine ⟨q-2*b*(b.bdiv a)+a*(b.bdiv a)^2,?_⟩
        rw [hr]
        linear_combination hq
      by_cases hl : (a:ℤ)^2 ≤ r^2+2*(d:ℤ)
      · have hk : (2*r)^2 ≤ (a:ℤ)^2 := by
          have h₁ : 0 ≤ (a:ℤ)-2*r := by omega
          have h₂ : 0 ≤ (a:ℤ)+2*r := by omega
          nlinarith only [mul_nonneg h₁ h₂]
        have hb : a ≤ 28 := by
          by_contra! hlarge
          have hg : (29:ℤ) ≤ a := by omega
          have hD : (d:ℤ) ≤ 300 := by omega
          nlinarith only [hl,hk,hD,hg]
        exact ⟨a,r,ha,hb,h0,hl,hx,hh⟩
      obtain ⟨q,hq⟩ := hx
      have hm : (0:ℤ) < a := by omega
      have hqpos : 0 < q := by
        by_contra! hq'
        have hD : (0:ℤ) < d := by omega
        nlinarith only [hq,sq_nonneg r,hD,mul_nonpos_of_nonneg_of_nonpos hm.le hq']
      have hqsmall : q < (a:ℤ) := by
        apply (mul_lt_mul_iff_right₀ hm).mp
        rw [← hq,← sq]
        exact lt_of_not_ge hl
      let k := q.toNat
      have hk : (k:ℤ) = q := by unfold k;omega
      have hstep : r^2+2*(d:ℤ)=(a:ℤ)*k := by rw [hk,hq]
      refine ih k (by omega) (by omega) (swap_rep hh (by omega : 0 < k) hstep) ?_
      exact ⟨a,by rw [neg_sq,hstep,mul_comm]⟩

  have initial_rep {a u e : ℕ} (ha : Odd a) (he : 0 < e) (hs : d*u^2+2=a^e) :
      represents (Ideal.span {(a:(Zsqrtd (-(2*(d:ℤ))))),⟨2,(u:ℤ)⟩}) a ((d:ℤ)*u) ∧
        (a:ℤ) ∣ ((d:ℤ)*u)^2+2*(d:ℤ) := by
    let α : (Zsqrtd (-(2*(d:ℤ)))) := ⟨2,u⟩
    let I : Ideal (Zsqrtd (-(2*(d:ℤ)))) := Ideal.span {(a:(Zsqrtd (-(2*(d:ℤ))))),α}
    let r : (Zsqrtd (-(2*(d:ℤ)))) := ⟨(d:ℤ)*u,1⟩
    have h : (d:ℤ)*u^2+2=(a:ℤ)^e := by exact_mod_cast hs
    have hco : IsCoprime (a:(Zsqrtd (-(2*(d:ℤ))))) 2 := by
      have hh := (ha.coprime_two_right.isCoprime).map (Int.castRingHom ((Zsqrtd (-(2*(d:ℤ))))))
      simpa using hh
    have ht : α + star α = 4 := by ext <;> norm_num [α]
    have hn : α * star α = 2*(a:(Zsqrtd (-(2*(d:ℤ)))))^e := by
      have hh : α.norm=2*(a:ℤ)^e := by dsimp [α,Zsqrtd.norm_def];linarith
      rw [← Zsqrtd.norm_eq_mul_conj,hh]
      push_cast
      rfl
    have hp : (a:(Zsqrtd (-(2*(d:ℤ))))) ∣ (a:(Zsqrtd (-(2*(d:ℤ)))))^e := dvd_pow_self _ he.ne'
    have hprod : I * conjugate I = Ideal.span {(a:(Zsqrtd (-(2*(d:ℤ)))))} := by
      change I * conjugate (Ideal.span {(a:(Zsqrtd (-(2*(d:ℤ))))),α}) = _
      rw [conj_pair]
      refine le_antisymm ?_ ?_
      · rw [Ideal.mul_le]
        intro x hx y hy
        obtain ⟨i,j,rfl⟩ := Ideal.mem_span_pair.mp hx
        obtain ⟨l,m,rfl⟩ := Ideal.mem_span_pair.mp hy
        apply Ideal.mem_span_singleton.mpr
        obtain ⟨v,hv⟩ := hp
        refine ⟨i*l*a+i*m*star α+j*l*α+2*j*m*v,?_⟩
        rw [hv] at hn
        linear_combination (j*m)*hn
      let J : Ideal (Zsqrtd (-(2*(d:ℤ)))) := Ideal.span {(a:(Zsqrtd (-(2*(d:ℤ))))),star α}
      apply (Ideal.span_singleton_le_iff_mem (I*J)).mpr
      have hm : α*a ∈ I*J := Ideal.mul_mem_mul (mem_second _ _) (mem_first _ _)
      have hu : star α*a ∈ I*J := by
        rw [mul_comm (star α) (a:(Zsqrtd (-(2*(d:ℤ)))))]
        exact Ideal.mul_mem_mul (mem_first _ _) (mem_second _ _)
      have hf := (I*J).add_mem hm hu
      rw [← add_mul,ht] at hf
      have h4 : IsCoprime (a:(Zsqrtd (-(2*(d:ℤ))))) 4 := by
        convert (show IsCoprime (a:(Zsqrtd (-(2*(d:ℤ))))) ((2:(Zsqrtd (-(2*(d:ℤ)))))^2) from hco.pow_right) using 1
        norm_num
      exact combine h4 (Ideal.mul_mem_mul (mem_first _ _) (mem_first _ _)) hf
    have heq : lattice d a ((d:ℤ)*u) = conjugate I := by
      change Ideal.span {(a:(Zsqrtd (-(2*(d:ℤ))))),r} = conjugate (Ideal.span {(a:(Zsqrtd (-(2*(d:ℤ))))),α})
      rw [conj_pair]
      refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro x (rfl|rfl)
        · exact mem_first _ _
        let J : Ideal (Zsqrtd (-(2*(d:ℤ)))) := Ideal.span {(a:(Zsqrtd (-(2*(d:ℤ))))),star α}
        have hu : 2*r ∈ J := by
          rw [show 2*r=(⟨0,1⟩ : (Zsqrtd (-(2*(d:ℤ)))))*star α by ext <;> simp [r,α];ring]
          exact J.mul_mem_left _ (mem_second _ _)
        exact combine hco (J.mul_mem_right r (mem_first _ _)) hu
      · rintro x (rfl|rfl)
        · exact mem_first _ _
        let J : Ideal (Zsqrtd (-(2*(d:ℤ)))) := Ideal.span {(a:(Zsqrtd (-(2*(d:ℤ))))),r}
        have hp' : (a:(Zsqrtd (-(2*(d:ℤ)))))^e ∈ J :=
          (Ideal.span_singleton_le_iff_mem J).mpr (mem_first _ _) (Ideal.mem_span_singleton.mpr hp)
        have hi : star α = (a:(Zsqrtd (-(2*(d:ℤ)))))^e - (u:(Zsqrtd (-(2*(d:ℤ)))))*r := by
          rw [show (a:(Zsqrtd (-(2*(d:ℤ)))))^e=(((a:ℤ)^e:ℤ):(Zsqrtd (-(2*(d:ℤ))))) by push_cast;rfl]
          ext
          · rw [re_sub,re_intCast]
            simp [α,r]
            linarith
          · rw [im_sub,im_intCast]
            simp [α,r]
        rw [hi]
        exact J.sub_mem hp' (J.mul_mem_left _ (mem_second _ _))
    constructor
    · unfold represents
      rw [heq]
      have heq' : conjugate (conjugate I) = I := by
        change conjugate (conjugate (Ideal.span {(a:(Zsqrtd (-(2*(d:ℤ))))),α})) = _
        rw [conj_pair,conj_pair,star_star]
      rw [heq',mul_comm (conjugate I) I]
      exact ⟨⟨_,nonzero_scalar ha.pos,hprod⟩,hprod⟩
    · have hh : (a:ℤ) ∣ (a:ℤ)^e := dvd_pow_self _ he.ne'
      rw [show ((d:ℤ)*u)^2+2*(d:ℤ)=(d:ℤ)*(a:ℤ)^e by rw [← h];ring]
      exact dvd_mul_of_dvd_right hh _

  obtain ⟨hI,h₀⟩ := initial_rep ha he hs
  obtain ⟨c,r,hc,hb,hr,hn,hm,hJ⟩ := reduce_small hd hu ha.pos hI h₀
  by_cases hx : d=229 ∧ c=13 ∧ r.natAbs=6
  · have hz : r^2=36 := by
      rcases (show r=6 ∨ r= -6 by omega) with h|h <;> rw [h] <;> norm_num
    have h' : r^2+2*(d:ℤ)=(c:ℤ)*(38:ℕ) := by rw [hz,hx.1,hx.2.1];norm_num
    exact ⟨38,-r,.inr ⟨hx.1,rfl,by simpa only [Int.natAbs_neg] using hx.2.2⟩,
      swap_rep hJ (by decide : 0 < 38) h'⟩
  have hz : (r.natAbs:ℤ)^2 = r^2 := by rw [Int.natCast_natAbs,sq_abs]
  have hn' : c^2 ≤ r.natAbs^2+2*d := by
    have h : (c:ℤ)^2 ≤ (r.natAbs:ℤ)^2+2*(d:ℤ) := by rw [hz];exact hn
    exact_mod_cast h
  have hm' : c ∣ r.natAbs^2+2*d := by
    have h : (c:ℤ) ∣ (r.natAbs:ℤ)^2+2*(d:ℤ) := by rw [hz];exact hm
    exact_mod_cast h
  exact ⟨c,r,.inl ⟨hc,hb,hr,hn',hm',hx⟩,hJ⟩

lemma conjugate_ramified (D : ℤ) :
    Ideal.map (starRingEnd (Zsqrtd D)) (Ideal.span {(2:Zsqrtd D),⟨0,1⟩}) =
      Ideal.span {(2:Zsqrtd D),⟨0,1⟩} := by
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_ofNat,
    starRingEnd_apply,show star (⟨0,1⟩ : Zsqrtd D) = -(⟨0,1⟩ : Zsqrtd D) by
      ext <;> simp,Ideal.span_pair_neg]

lemma orient {D : ℤ} {c p : ℕ} {r : ℤ} {I : Ideal (Zsqrtd D)} {α : Zsqrtd D}
    (hα : α.re=2)
    (hp : Ideal.span {(2:Zsqrtd D),⟨0,1⟩}*I^p = Ideal.span {α})
    (hr : ∃ w : Zsqrtd D, w ≠ 0 ∧ I * Ideal.span {(c:Zsqrtd D),⟨r,1⟩} = Ideal.span {w})
    (hn : Ideal.span {(c:Zsqrtd D),⟨r,1⟩} * Ideal.map (starRingEnd _)
      (Ideal.span {(c:Zsqrtd D),⟨r,1⟩}) = Ideal.span {(c:Zsqrtd D)}) :
    let J : Ideal (Zsqrtd D) := Ideal.span {(c:Zsqrtd D),⟨(r.natAbs:ℤ),1⟩}
    J * Ideal.map (starRingEnd _) J = Ideal.span {(c:Zsqrtd D)} ∧
    ∃ (I' : Ideal (Zsqrtd D)) (β w : Zsqrtd D), β.re=2 ∧ w ≠ 0 ∧
      Ideal.span {(2:Zsqrtd D),⟨0,1⟩}*I'^p = Ideal.span {β} ∧ I' * J = Ideal.span {w} := by
  obtain ⟨w,hw,h⟩ := hr
  rw [Int.natCast_natAbs]
  rcases le_or_gt 0 r with hx|hx
  · rw [abs_of_nonneg hx]
    exact ⟨hn,I,α,w,hα,hw,hp,h⟩
  rw [abs_of_neg hx]
  let f := starRingEnd (Zsqrtd D)
  have hf (t : ℤ) : Ideal.map f (Ideal.span {(c:Zsqrtd D),⟨t,1⟩}) =
      Ideal.span {(c:Zsqrtd D),⟨-t,1⟩} := by
    unfold f
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_natCast,
      starRingEnd_apply,show star (⟨t,1⟩ : Zsqrtd D) = -(⟨-t,1⟩ : Zsqrtd D) by
        ext <;> simp,Ideal.span_pair_neg]
  have h₁ := congrArg (Ideal.map f) hp
  have h₂ := congrArg (Ideal.map f) h
  have hrm : Ideal.map f (Ideal.span {(2:Zsqrtd D),⟨0,1⟩}) = Ideal.span {(2:Zsqrtd D),⟨0,1⟩} :=
    conjugate_ramified D
  rw [Ideal.map_mul,hrm,Ideal.map_pow,Ideal.map_span,Set.image_singleton] at h₁
  rw [Ideal.map_mul,hf,Ideal.map_span,Set.image_singleton] at h₂
  refine ⟨?_,Ideal.map f I,star α,star w,by rw [re_star,hα],star_ne_zero.mpr hw,h₁,h₂⟩
  rw [hf] at hn
  rw [hf,neg_neg,mul_comm (Ideal.span {(c:Zsqrtd D),⟨-r,1⟩})]
  exact hn

lemma product_identity {D : ℤ} {I J P : Ideal (Zsqrtd D)} {p : ℕ}
    {α w : Zsqrtd D} (hh : P^2 = Ideal.span {2})
    (ha : P*I^p = Ideal.span {α}) (hi : I*J = Ideal.span {w}) :
    Ideal.span {α} * (P*J^p) = Ideal.span {2*w^p} := by
  rw [← ha,mul_mul_mul_comm,← sq,← mul_pow,hh,hi,Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton]

lemma generator_trace {D : ℤ} [IsDomain (Zsqrtd D)] {p : ℕ} (hd : D ≤ -2)
    (he : Odd p) {J : Ideal (Zsqrtd D)} {α w δ : Zsqrtd D} (ht : α.re=2)
    (hw : w ∈ J) (hh : Ideal.span {α} * Ideal.span {δ} = Ideal.span {2*w^p}) :
    ∃ η ∈ J, (star δ * η^p).re = δ.norm := by
  rw [Ideal.span_singleton_mul_span_singleton] at hh
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hh.symm
  have hg : ∃ η ∈ J, 2*η^p = α*δ := by
    rcases sign_unit hd v with h|h
    · rw [h,mul_one] at hv
      exact ⟨w,hw,hv⟩
    · rw [h,mul_neg_one] at hv
      exact ⟨-w,J.neg_mem hw,by rw [he.neg_pow,mul_neg,hv]⟩
  obtain ⟨η,hmem,hη⟩ := hg
  have hh' : (2:Zsqrtd D)*(star δ*η^p) = α*(δ.norm:Zsqrtd D) := by
    rw [Zsqrtd.norm_eq_mul_conj,← mul_assoc α δ (star δ),← hη]
    ring
  have hh'' := congrArg Zsqrtd.re hh'
  refine ⟨η,hmem,?_⟩
  rw [re_mul,re_mul α,im_intCast,re_intCast,re_ofNat,im_ofNat,ht] at hh''
  norm_num only [Nat.cast_ofNat,mul_zero,zero_mul,add_zero] at hh''
  linarith only [hh'']

lemma coordinates {d c b : ℕ} (hc : c ∣ b^2+2*d)
    {η : Zsqrtd (-(2*(d:ℤ)))}
    (h : η ∈ Ideal.span {(c:Zsqrtd (-(2*(d:ℤ)))),⟨(b:ℤ),1⟩}) :
    ∃ U V : ℤ, η = ⟨(c:ℤ)*U+b*V,V⟩ := by
  obtain ⟨v,w,rfl⟩ := Ideal.mem_span_pair.mp h
  have hd : (c:ℤ) ∣ (b:ℤ)^2+2*(d:ℤ) := by exact_mod_cast hc
  obtain ⟨k,hk⟩ := hd
  refine ⟨v.re-b*v.im-k*w.im,(c:ℤ)*v.im+w.re+w.im*b,?_⟩
  ext <;> simp <;> first | ring1 | linear_combination -w.im*hk


lemma mod23 {a u d : ℕ} (hd : d=163 ∨ d=277) (hs : d*u^2+2=a^11) : False := by
  have h : (d:ZMod 23)*(u:ZMod 23)^2+2 = (a:ZMod 23)^11 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x:ZMod 23)) hs
  have tab : ∀ x y : ZMod 23,
      (163*y^2+2 ≠ x^11) ∧ (277*y^2+2 ≠ x^11) := by decide +kernel
  rcases hd with rfl|rfl
  · exact (tab a u).1 (by simpa only [Nat.cast_ofNat] using h)
  · exact (tab a u).2 (by simpa only [Nat.cast_ofNat] using h)

lemma mod157 {a u : ℕ} (hs : 157*u^2+2=a^13) : False := by
  have h : (a:ZMod 157)^13 = 2 := by
    have hz : (157:ZMod 157)=0 := by decide +kernel
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hz,zero_mul,
      zero_add] using congrArg (fun x : ℕ => (x:ZMod 157)) hs.symm
  exact (show ∀ x : ZMod 157, x^13 ≠ 2 by decide +kernel) a h

set_option maxHeartbeats 1200000 in
/-- The one reducible septic, with ramified generator 16. -/
lemma ramified_265 (η : Zsqrtd (-(2*((265:ℕ):ℤ)))) :
    (star (⟨16,0⟩ : Zsqrtd (-(2*((265:ℕ):ℤ)))) * η^7).re ≠
      (⟨16,0⟩ : Zsqrtd (-(2*((265:ℕ):ℤ)))).norm := by
  intro h
  have he : (η^7).re=16 := by
    rw [re_mul,star_mk,norm_def] at h
    dsimp only at h
    linarith only [h]
  let x := η.re
  let y := η.im
  let t := 21*x^4*y^2 - 35*530*x^2*y^4 + 7*530^2*y^6
  have hv : (η^7).re = x*(x^6-530*t) := by
    norm_num [pow_succ,re_mul,im_mul,t,x,y]
    ring
  rw [hv] at he
  have hx : x ∣ 16 := ⟨_,he.symm⟩
  have hh : (530:ℤ) ∣ x^7-16 := ⟨x*t,by linear_combination he⟩
  have h₁ : x ≤ 16 := Int.le_of_dvd (by decide) hx
  have h₂ : -x ≤ 16 := Int.le_of_dvd (by decide) (neg_dvd.mpr hx)
  have h₃ : -16 ≤ x := by omega
  interval_cases x <;> norm_num at hh


set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2.H2 := by
  intro localCases septics d p a u hcases _ ho ha _ hs
  have h : (p=7 ∧ (d=67 ∨ d=139 ∨ d=187 ∨ d=227 ∨ d=247 ∨ d=251 ∨ d=253 ∨ d=265)) ∨
      (p=13 ∧ d=229) := by
    rcases hcases with h|⟨rfl,h⟩|⟨rfl,h|h⟩
    · exact .inl h
    · exact (mod23 h hs).elim
    · subst d
      exact (mod157 hs).elim
    · exact .inr ⟨rfl,h⟩
  have hd : 0 < d := by omega
  have hp : Odd p := Nat.odd_iff.mpr (by omega)
  have hodd : Odd a := Nat.odd_iff.mpr (by omega)
  let D := -(2*(d:ℤ))
  have hD : D ≤ -2 := by unfold D;omega
  have : IsDomain (Zsqrtd D) := neg_domain (by omega)
  let α : Zsqrtd D := ⟨2,u⟩
  let I : Ideal (Zsqrtd D) := Ideal.span {(a:Zsqrtd D),α}
  let P : Ideal (Zsqrtd D) := Ideal.span {2,⟨0,1⟩}
  have hco : IsCoprime (a:Zsqrtd D) 2 := by
    have hh := (hodd.coprime_two_right.isCoprime).map (Int.castRingHom (Zsqrtd D))
    simpa using hh
  have hα : α.norm = 2*(a:ℤ)^p := by
    have h' : (d:ℤ)*u^2+2=(a:ℤ)^p := by exact_mod_cast hs
    dsimp only [α,Zsqrtd.norm_def,D]
    linarith only [h']
  have htr : α + star α = 4 := by ext <;> norm_num [α]
  have hn : α * star α = 2*(a:Zsqrtd D)^p := by
    rw [← Zsqrtd.norm_eq_mul_conj,hα]
    push_cast
    rfl
  have heq : Ideal.span {(2:Zsqrtd D),α} = P := by
    obtain ⟨v,hv⟩ := ho
    have hh : α = (⟨0,1⟩ : Zsqrtd D) + 2*⟨1,(v:ℤ)⟩ := by
      ext <;> norm_num [α,hv]
      ring
    rw [hh,Ideal.span_pair_add_left_mul]
  have hP : P^2 = Ideal.span {2} := heq ▸ above_two hco.pow_left htr hn
  have hpi : P*I^p = Ideal.span {α} := by
    unfold I
    rw [← heq,odd_part hco htr hn p hp.pos le_rfl]
    exact strand hco.pow_left hn
  obtain ⟨c,r,hc,hr,hN⟩ := reduce_inverse hd (by omega) hodd hp.pos hs
  let b := r.natAbs
  let J : Ideal (Zsqrtd D) := Ideal.span {(c:Zsqrtd D),⟨(b:ℤ),1⟩}
  obtain ⟨hj,I',β,w,hβ,hw,h₁,h₂⟩ := orient (show α.re=2 from rfl) hpi hr hN
  have he : Ideal.span {β} * (P*J^p) = Ideal.span {2*w^p} := product_identity hP h₁ h₂
  have hnz : (2:Zsqrtd D)*w^p ≠ 0 := mul_ne_zero (by simp) (pow_ne_zero _ hw)
  have hgen := principal_cancel hnz he ⟨β,rfl⟩
  obtain ⟨x,y,hxy,hchoice⟩ := localCases d p c b h hc hj hgen
  let δ : Zsqrtd D := ⟨x,y⟩
  have hx : w ∈ J := by
    apply (show I' * J ≤ J from Ideal.mul_le_right)
    rw [show I' * J = _ from h₂]
    exact Ideal.subset_span (by simp)
  rw [show P*J^p = Ideal.span {δ} from hxy] at he
  obtain ⟨η,hη,ht⟩ := generator_trace hD hp hβ hx he
  rcases hchoice with ⟨q,_,_,hl⟩ | ⟨rfl,hrow⟩
  · have hη' : (⟨η.re,η.im⟩ : Zsqrtd D) = η := rfl
    apply hl η.re η.im
    change (star δ * (⟨η.re,η.im⟩ : Zsqrtd D)^p).re % (q:ℤ) = δ.norm % (q:ℤ)
    rw [hη',ht]
  rcases hrow with hspecial|hrow
  · change (d,c,r.natAbs,x,y) = (265,2,0,16,0) at hspecial
    simp only [Prod.mk.injEq] at hspecial
    obtain ⟨rfl,_,_,rfl,rfl⟩ := hspecial
    exact ramified_265 η ht
  have hdiv : c ∣ b^2+2*d := by
    rcases hc with h'|⟨hD',hc',hr'⟩
    · exact h'.2.2.2.2.1
    · unfold b
      rw [hD',hc',hr']
      decide
  obtain ⟨U,V,hη'⟩ := coordinates hdiv hη
  rw [hη'] at ht
  exact septics d c b x y hrow U V ht


end OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2_H2_R1

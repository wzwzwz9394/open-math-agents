import OMAReductions.R_arxiv_1801_04770_R2_H2_R1
import Mathlib

/-!
# A reversible finite list of binary forms for each even twist

The ring with basis 1,w and w^2=w-K has discriminant -D, where
K=(D+1)/4. A trace-one element and its conjugate are coprime.
We bound the auxiliary coefficient by 2 floor(sqrt K)+3.
For each fixed D there are only finitely many possible residuals δ.
The equation in the two coordinates of η is homogeneous of degree p
with right side c^p. Divisibility of one coordinate suffices to
recover the original point from a solution of this equation.

The short vector construction is adapted from the two other branches
cited below. The integral converse is important in the unbounded cases.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382749
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382899
-- Parent: @lettucrisp, https://github.com/lefttosolve2/open-math-agents/pull/88216

namespace OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R1
open QuadraticAlgebra

/-- The small discriminant check. The unknown X has no upper cutoff. -/
def H1 : Prop :=
  ∀ D : ℕ, Squarefree D → D%8=7 → D ≤ 300 →
    ∀ p X : ℕ, (p=3 ∨ p=5) → 1 < X →
    let K := (D+1)/4
    (∃ c : ℤ, 1 ≤ c ∧ c ≤ 2*(Nat.sqrt K:ℤ)+3 ∧
        ∃ η δ : QuadraticAlgebra ℤ (-(K:ℤ)) 1,
          η.norm = c*(X:ℤ) ∧ δ.norm = 2^(p-3)*c^p ∧
          (let w := η^p*star δ
           2*w.re+w.im = c^p ∧ c^p ∣ w.re)) →
    (p=3 ∧ D=31 ∧ (X=2 ∨ X=50)) ∨
    (p=3 ∧ D=255 ∧ X=4) ∨ (p=5 ∧ D=23 ∧ X=3)

/-- At larger discriminants compare the cube-form candidates with
the same exponent on the base. Their auxiliary c need not agree. -/
def H2 : Prop :=
  ∀ D : ℕ, Squarefree D → D%8=7 → 300 < D →
    let K := (D+1)/4
    let P := fun X : ℕ => ∃ c : ℤ, 1 ≤ c ∧ c ≤ 2*(Nat.sqrt K:ℤ)+3 ∧
        ∃ η δ : QuadraticAlgebra ℤ (-(K:ℤ)) 1,
          η.norm = c*(X:ℤ) ∧ δ.norm = c^3 ∧
          (let w := η^3*star δ
           2*w.re+w.im = c^3 ∧ c^3 ∣ w.re)
    ∀ m : ℕ, (m=3 ∨ m=5) →
      ∀ A B : ℕ, 1 < A → 1 < B →
        P (2^(m-1)*A^m) → P (2^(m-1)*B^m) → A=B

/-- Quintic-form candidates at larger discriminants. -/
def H3 : Prop :=
  ∀ D : ℕ, Squarefree D → D%8=7 → 300 < D →
    let K := (D+1)/4
    let P := fun X : ℕ => ∃ c : ℤ, 1 ≤ c ∧ c ≤ 2*(Nat.sqrt K:ℤ)+3 ∧
        ∃ η δ : QuadraticAlgebra ℤ (-(K:ℤ)) 1,
          η.norm = c*(X:ℤ) ∧ δ.norm = 4*c^5 ∧
          (let w := η^5*star δ
           2*w.re+w.im = c^5 ∧ c^5 ∣ w.re)
    ∀ A B : ℕ, 1 < A → 1 < B → P (16*A^5) → P (16*B^5) → A=B

section Geometry

lemma rectangle (X s : ℕ) (hs : 0 < s) :
    X < (Nat.sqrt (s*X)+1)*(Nat.sqrt (X/s)+1) := by
  have h₁ : s*X < (Nat.sqrt (s*X)+1)^2 := Nat.lt_succ_sqrt' _
  have h₂ : X/s < (Nat.sqrt (X/s)+1)^2 := Nat.lt_succ_sqrt' _
  have h₃ := (Nat.div_lt_iff_lt_mul hs).mp h₂
  have hh := Nat.mul_lt_mul_of_lt_of_lt h₁ h₃
  by_contra! h
  have hpow := Nat.mul_le_mul_left s (Nat.pow_le_pow_left h 2)
  nlinarith only [hh,hpow]

lemma line_point (X s : ℕ) (hX : 0 < X) (hs : 0 < s) (a b : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧
      u^2 ≤ (s:ℤ)*X ∧ v^2*s ≤ (X:ℤ) ∧ (X:ℤ) ∣ v*a-b*u := by
  let : NeZero X := ⟨hX.ne'⟩
  let U := Nat.sqrt (s*X)
  let V := Nat.sqrt (X/s)
  let L := fun w : Fin (U+1) × Fin (V+1) =>
    (((w.2.val:ℤ)*a-b*(w.1.val:ℤ) : ℤ) : ZMod X)
  have hc : Fintype.card (ZMod X) < Fintype.card (Fin (U+1) × Fin (V+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact rectangle X s hs
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt L hc
  let u : ℤ := (i.1.val:ℤ)-j.1.val
  let v : ℤ := (i.2.val:ℤ)-j.2.val
  refine ⟨u,v,?_,?_,?_,?_⟩
  · dsimp only [u,v]
    by_contra! h
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have hu : u.natAbs ≤ U := by unfold u;omega
    have h := (Nat.pow_le_pow_left hu 2).trans (Nat.sqrt_le' (s*X))
    zify at h
    rw [sq_abs] at h
    exact h
  · have hv : v.natAbs ≤ V := by unfold v;omega
    have h := (Nat.pow_le_pow_left hv 2).trans (Nat.sqrt_le' (X/s))
    have h' := (Nat.le_div_iff_mul_le hs).mp h
    zify at h'
    rw [sq_abs] at h'
    exact h'
  · have hv := sub_eq_zero.mpr he
    dsimp only [L] at hv
    rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
    dsimp only [u,v]
    convert hv using 1
    ring


lemma norm_bounds (K : ℕ) (hK : 1 ≤ K)
    (X u v : ℤ) (hne : u ≠ 0 ∨ v ≠ 0)
    (hu : u^2 ≤ (Nat.sqrt K:ℤ)*X) (hv : v^2*Nat.sqrt K ≤ X) :
    0 < u^2+u*v+(K:ℤ)*v^2 ∧
      u^2+u*v+(K:ℤ)*v^2 ≤ (2*(Nat.sqrt K:ℤ)+3)*X := by
  let s : ℤ := Nat.sqrt K
  have hp : 0 < s := by
    have hh := Nat.sqrt_le_add K
    change 0 < (Nat.sqrt K:ℤ)
    by_contra! h
    rw [show Nat.sqrt K = 0 by omega] at hh
    omega
  have hs : (K:ℤ) ≤ s*s+s+s := by unfold s; exact_mod_cast Nat.sqrt_le_add K
  have hk : (1:ℤ) ≤ K := by exact_mod_cast hK
  change u^2 ≤ s*X at hu
  change v^2*s ≤ X at hv
  have huu : 0 < u^2 + v^2 := by
    rcases hne with h|h <;> positivity
  have huv : u*v ≤ X := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hu,mul_le_mul_of_nonneg_left hv hp.le,sq_nonneg (u-s*v)]
  constructor
  · nlinarith only [huu,sq_nonneg (u+v),mul_le_mul_of_nonneg_right hk (sq_nonneg v)]
  change u^2+u*v+(K:ℤ)*v^2 ≤ (2*s+3)*X
  nlinarith only [hu,hv,huv,mul_le_mul_of_nonneg_left hv hp.le,
    mul_le_mul_of_nonneg_right hs (sq_nonneg v)]

end Geometry

section Algebra

lemma clear_power {R : Type} [CommRing R] {p : ℕ} (hp : 0 < p)
    (a b x η : R) (hc : IsCoprime a b)
    (hn : x^p ∣ a*b) (he : x ∣ η*b) : x^p ∣ η^p*b := by
  have h₁ : x^p ∣ a*(η^p*b) := by
    rw [show a*(η^p*b) = η^p*(a*b) by ring]
    exact dvd_mul_of_dvd_right hn _
  have h₂ : x^p ∣ b^(p-1)*(η^p*b) := by
    have h := pow_dvd_pow_of_dvd he p
    rw [mul_pow] at h
    rw [show b^(p-1)*(η^p*b) = η^p*b^p by
      calc
        _ = η^p*(b^(p-1)*b) := by ring
        _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hp]]
    exact h
  obtain ⟨m,n,h⟩ := (show IsCoprime a (b^(p-1)) from hc.pow_right)
  rw [← one_mul (η^p*b),← h,add_mul,mul_assoc,mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)


lemma scalar_cancel {D n : ℤ} {β γ : QuadraticAlgebra ℤ D 1} (hn : n ≠ 0)
    (h : algebraMap ℤ _ n * β = algebraMap ℤ _ n * γ) : β = γ := by
  ext
  · apply mul_left_cancel₀ hn
    simpa only [re_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using
      congrArg QuadraticAlgebra.re h
  · apply mul_left_cancel₀ hn
    simpa only [im_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using
      congrArg QuadraticAlgebra.im h


variable {K : ℕ}

lemma trace_norm (α : QuadraticAlgebra ℤ (-(K:ℤ)) 1) :
    (2*α.re+α.im)^2+(4*(K:ℤ)-1)*α.im^2 = 4*α.norm := by
  rw [norm_def];ring

lemma conjugate_data (α : QuadraticAlgebra ℤ (-(K:ℤ)) 1)
    (ha : 2*α.re+α.im=1) : IsCoprime α (star α) := by
  refine ⟨1,1,?_⟩
  ext <;> simp <;> linarith

/-- Both coordinates of the product vanish modulo X as soon as
the second does, under the trace and norm assumptions. -/
lemma product_coords (α : QuadraticAlgebra ℤ (-(K:ℤ)) 1)
    (ha : 2*α.re+α.im=1) (X u v : ℤ) (hn : X ∣ α.norm)
    (hl : X ∣ v*α.re-α.im*u) :
    let η : QuadraticAlgebra ℤ (-(K:ℤ)) 1 := ⟨u,v⟩
    algebraMap ℤ _ X ∣ η*star α ∧ X ∣ η.norm := by
  let η : QuadraticAlgebra ℤ (-(K:ℤ)) 1 := ⟨u,v⟩
  have him : (η*star α).im = v*α.re-α.im*u := by
    simp only [η,im_mul,re_star,im_star];ring
  have hre : (η*star α).re = (2*u+v)*α.norm +
      (2*(K:ℤ)*α.im-α.re-α.im)*(v*α.re-α.im*u) := by
    simp only [η,re_mul,re_star,im_star,norm_def]
    linear_combination -(u*(α.re+α.im)+(K:ℤ)*v*α.im)*ha
  have hr : X ∣ (η*star α).re := by
    rw [hre]
    exact dvd_add (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_right hl _)
  have hi : X ∣ (η*star α).im := him.symm ▸ hl
  refine ⟨algebraMap_dvd_iff.mpr ⟨hr,hi⟩,?_⟩
  have hη : η.norm = (2*u+v)*(η*star α).re + (u+2*(K:ℤ)*v)*(η*star α).im := by
    simp only [η,norm_def,re_mul,im_mul,re_star,im_star]
    linear_combination -(u^2+u*v+(K:ℤ)*v^2)*ha
  change X ∣ η.norm
  rw [hη]
  exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right hi _)

lemma residual {X c M : ℤ} {p : ℕ}
    (hX : 0 < X) (hp : 0 < p) (hM : 0 < M)
    (α η : QuadraticAlgebra ℤ (-(K:ℤ)) 1) (ha : 2*α.re+α.im=1)
    (hn : α.norm=M*X^p) (hη : η.norm=c*X)
    (hl : algebraMap ℤ _ X ∣ η*star α) :
    ∃ δ : QuadraticAlgebra ℤ (-(K:ℤ)) 1, δ.norm=M*c^p ∧
      η^p*star δ = algebraMap ℤ _ (c^p)*α := by
  let C := algebraMap ℤ (QuadraticAlgebra ℤ (-(K:ℤ)) 1)
  have he : α*star α = C M * (C X)^p := by
    unfold C
    rw [← algebraMap_norm_eq_mul_star,hn,map_mul,map_pow]
  obtain ⟨δ,hδ⟩ := clear_power hp α (star α) (C X) η (conjugate_data α ha)
    (by rw [he];exact dvd_mul_left _ _) hl
  have hδ' : η^p*star α = algebraMap ℤ _ (X^p)*δ := by rw [map_pow]; exact hδ
  have hprod : α*δ = C M * η^p := by
    apply scalar_cancel (pow_ne_zero p hX.ne')
    rw [map_pow]
    change (C X)^p*(α*δ) = (C X)^p*(C M*η^p)
    linear_combination -(α)*hδ + η^p*he
  have h := congrArg QuadraticAlgebra.norm hδ'
  rw [map_mul,map_pow,QuadraticAlgebra.norm_star,hn,hη,mul_pow,map_mul,
    QuadraticAlgebra.norm_algebraMap] at h
  have hv : δ.norm=M*c^p := by
    apply mul_left_cancel₀ (show (X^p)^2 ≠ 0 by positivity)
    linarith only [h]
  refine ⟨δ,hv,?_⟩
  apply scalar_cancel hM.ne'
  unfold C at hprod
  rw [← mul_assoc,← hprod,mul_assoc,← algebraMap_norm_eq_mul_star,hv,map_mul,mul_comm α,mul_assoc]


lemma recover {X c M : ℤ} {p : ℕ} (hc : 1 ≤ c)
    (η δ : QuadraticAlgebra ℤ (-(K:ℤ)) 1)
    (hη : η.norm=c*X) (hδ : δ.norm=M*c^p)
    (h : let w := η^p*star δ
         2*w.re+w.im=c^p ∧ c^p ∣ w.re) :
    ∃ α : QuadraticAlgebra ℤ (-(K:ℤ)) 1,
      2*α.re+α.im=1 ∧ α.norm=M*X^p := by
  let w := η^p*star δ
  have ht : 2*w.re+w.im=c^p := h.1
  have hd : c^p ∣ w.re := h.2
  have hi : c^p ∣ w.im := by
    rw [show w.im=c^p-2*w.re by omega]
    exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right hd _)
  obtain ⟨α,hα⟩ := algebraMap_dvd_iff.mpr
    (show c^p ∣ w.re ∧ c^p ∣ w.im from ⟨hd,hi⟩)
  have hc' := pow_ne_zero p (show c ≠ 0 by omega)
  refine ⟨α,?_,?_⟩
  · rw [hα] at ht
    simp only [re_mul,im_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] at ht
    apply mul_left_cancel₀ hc'
    linarith only [ht]
  · have hh := congrArg QuadraticAlgebra.norm hα
    dsimp only [w] at hh
    rw [map_mul,map_pow,QuadraticAlgebra.norm_star,hη,hδ,mul_pow,map_mul,
      QuadraticAlgebra.norm_algebraMap] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 hc')
    linarith only [hh]

set_option maxHeartbeats 1600000 in
theorem form_iff (hK : 1 ≤ K) {X p : ℕ} {M : ℤ}
    (hX : 0 < X) (hp : 0 < p) (hM : 0 < M) :
    (∃ α : QuadraticAlgebra ℤ (-(K:ℤ)) 1,
      2*α.re+α.im=1 ∧ α.norm=M*(X:ℤ)^p) ↔
    (∃ c : ℤ, 1 ≤ c ∧ c ≤ 2*(Nat.sqrt K:ℤ)+3 ∧
      ∃ η δ : QuadraticAlgebra ℤ (-(K:ℤ)) 1,
        η.norm=c*X ∧ δ.norm=M*c^p ∧
        (let w := η^p*star δ
         2*w.re+w.im=c^p ∧ c^p ∣ w.re)) := by
  constructor
  · rintro ⟨α,ha,hn⟩
    have hs : 0 < K.sqrt := by
      have hh := Nat.sqrt_le_add K
      by_contra! h
      rw [show K.sqrt=0 by omega] at hh
      omega
    obtain ⟨u,v,hne,hu,hv,hl⟩ := line_point X K.sqrt hX hs α.re α.im
    let η : QuadraticAlgebra ℤ (-(K:ℤ)) 1 := ⟨u,v⟩
    have hn' : (X:ℤ) ∣ α.norm := by
      rw [hn]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ hp.ne') _
    obtain ⟨hprod,c,hc⟩ := product_coords α ha X u v hn' hl
    have hη : η.norm = c*X := hc.trans (mul_comm _ _)
    have hb := norm_bounds K hK X u v hne hu hv
    have hz : u^2+u*v+(K:ℤ)*v^2 = c*X := by
      rw [← hη]
      dsimp only [η,norm_def]
      ring
    rw [hz] at hb
    have hx : (0:ℤ) < X := by exact_mod_cast hX
    have hpos := pos_of_mul_pos_left hb.1 hx.le
    have hle := le_of_mul_le_mul_right hb.2 hx
    obtain ⟨δ,hδ,he⟩ := residual hx hp hM α η ha hn hη hprod
    refine ⟨c,by omega,hle,η,δ,hη,hδ,?_⟩
    rw [he]
    simp only [re_mul,im_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero]
    exact ⟨by linear_combination (c^p)*ha,dvd_mul_right _ _⟩
  · rintro ⟨c,hc,_,η,δ,hη,hδ,h⟩
    exact recover hc η δ hη hδ h

end Algebra


/-- Change variables between the integral form test and the point on
the twist, retaining the exact power of two. -/
theorem point_iff {D p X : ℕ} (hD : D%8=7) (hp : 3 ≤ p) (hX : 0 < X) :
    (∃ y : ℕ, y%2=1 ∧ D*y^2+1=2^(p-1)*X^p) ↔
    (let K := (D+1)/4
     ∃ c : ℤ, 1 ≤ c ∧ c ≤ 2*(Nat.sqrt K:ℤ)+3 ∧
       ∃ η δ : QuadraticAlgebra ℤ (-(K:ℤ)) 1,
         η.norm=c*X ∧ δ.norm=2^(p-3)*c^p ∧
         (let w := η^p*star δ
          2*w.re+w.im=c^p ∧ c^p ∣ w.re)) := by
  let K := (D+1)/4
  have hK : 1 ≤ K := by unfold K;omega
  have hKD : 4*(K:ℤ)-1=D := by unfold K;omega
  have hpow : (2:ℤ)^(p-1) = 4 * 2^(p-3) := by
    rw [show p-1=2+(p-3) by omega,pow_add]
    norm_num
  refine Iff.trans ?_ (form_iff hK hX (by omega : 0 < p)
    (show (0:ℤ) < 2^(p-3) by positivity))
  constructor
  · rintro ⟨y,hy,he⟩
    let α : QuadraticAlgebra ℤ (-(K:ℤ)) 1 := ⟨-((y/2:ℕ):ℤ),y⟩
    have ht : 2*α.re+α.im=1 := by dsimp only [α];omega
    refine ⟨α,ht,?_⟩
    have his := trace_norm α
    rw [ht,hKD] at his
    have he' : (D:ℤ)*(y:ℤ)^2+1=2^(p-1)*(X:ℤ)^p := by exact_mod_cast he
    rw [hpow] at he'
    change (D:ℤ)*α.im^2+1=4*2^(p-3)*(X:ℤ)^p at he'
    linarith only [his,he']
  · rintro ⟨α,ht,hn⟩
    have h := trace_norm α
    rw [ht,hKD,hn] at h
    refine ⟨α.im.natAbs,?_,?_⟩
    · omega
    · zify
      rw [sq_abs,hpow]
      linarith only [h]

/-- For e=p*m, the transformed base is half of (2*A)^m. -/
lemma base_change (A : ℕ) {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    2^(p*m-1)*A^(p*m) = 2^(p-1)*(2^(m-1)*A^m)^p := by
  have he : p*m-1 = (p-1)+(m-1)*p := by
    rw [Nat.sub_mul,one_mul,Nat.mul_comm m p]
    have := Nat.le_mul_of_pos_right p hm
    omega
  rw [he,pow_add,pow_mul 2,Nat.mul_comm p m,pow_mul A,mul_pow]
  ring

theorem normalized_iff {D p m A : ℕ} (hD : D%8=7) (hp : 3 ≤ p) (hm : 1 ≤ m)
    (ha : 0 < A) :
    (∃ y : ℕ, y%2=1 ∧ D*y^2+1=2^(p*m-1)*A^(p*m)) ↔
    (let K := (D+1)/4
     let X := 2^(m-1)*A^m
     ∃ c : ℤ, 1 ≤ c ∧ c ≤ 2*(Nat.sqrt K:ℤ)+3 ∧
       ∃ η δ : QuadraticAlgebra ℤ (-(K:ℤ)) 1,
         η.norm=c*(X:ℤ) ∧ δ.norm=2^(p-3)*c^p ∧
         (let w := η^p*star δ
          2*w.re+w.im=c^p ∧ c^p ∣ w.re)) := by
  rw [base_change A (by omega : 0 < p) hm]
  exact point_iff hD hp (by positivity)


/-- The same finite check works at all multiples of 3 or 5 above 6
in the small range, without requiring a second point. -/
theorem small_exclusion (h₁ : H1) {D p m A y : ℕ} (hs : Squarefree D)
    (hD : D%8=7) (hsmall : D ≤ 300) (hp : p=3 ∨ p=5)
    (hm : 6 < p*m) (ha : 1 < A) (hy : y%2=1)
    (he : D*y^2+1=2^(p*m-1)*A^(p*m)) : False := by
  have hm₀ : 2 ≤ m := by rcases hp with rfl|rfl <;> omega
  let X := 2^(m-1)*A^m
  have hx : 1 < X := ha.trans_le ((Nat.le_self_pow (by omega : m ≠ 0) A).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^(m-1))))
  have htest := (normalized_iff hD (by omega : 3 ≤ p) (by omega : 1 ≤ m)
    (by omega : 0 < A)).mp ⟨y,hy,he⟩
  have hc := h₁ D hs hD hsmall p X hp hx htest
  have h2 : 2 ∣ X := dvd_mul_of_dvd_left
    (dvd_pow_self 2 (show m-1 ≠ 0 by omega)) _
  rcases hp with rfl|rfl
  · have hm₃ : 3 ≤ m := by omega
    have h4 : 4 ∣ X := dvd_mul_of_dvd_left
      (show 4 ∣ (2:ℕ)^(m-1) from pow_dvd_pow 2 (by omega : 2 ≤ m-1)) _
    have hlow : 8 ≤ X := le_trans
      (show 8 ≤ A^m from (show 8 ≤ A^3 from Nat.pow_le_pow_left ha 3).trans
        (Nat.pow_le_pow_right (by omega) hm₃))
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^(m-1)))
    omega
  · omega

lemma compare_cubic (h₂ : H2) {D m A B u v : ℕ} (hs : Squarefree D)
    (hD : D%8=7) (hbig : 300 < D) (hm : m=3 ∨ m=5) (ha : 1 < A) (hb : 1 < B)
    (hu : u%2=1) (hv : v%2=1)
    (he : D*u^2+1=2^(3*m-1)*A^(3*m))
    (hf : D*v^2+1=2^(3*m-1)*B^(3*m)) : A=B := by
  have he₁ := (normalized_iff hD (le_refl 3) (by omega : 1 ≤ m)
    (by omega : 0 < A)).mp ⟨u,hu,he⟩
  have he₂ := (normalized_iff hD (le_refl 3) (by omega : 1 ≤ m)
    (by omega : 0 < B)).mp ⟨v,hv,hf⟩
  apply h₂ D hs hD hbig m hm A B ha hb
  · simpa only [show (3:ℕ)-3=0 by decide,pow_zero,one_mul] using he₁
  · simpa only [show (3:ℕ)-3=0 by decide,pow_zero,one_mul] using he₂

lemma compare_quintic (h₃ : H3) {D A B u v : ℕ} (hs : Squarefree D)
    (hD : D%8=7) (hbig : 300 < D) (ha : 1 < A) (hb : 1 < B)
    (hu : u%2=1) (hv : v%2=1)
    (he : D*u^2+1=2^24*A^25)
    (hf : D*v^2+1=2^24*B^25) : A=B := by
  have he₁ := (normalized_iff hD (by decide : 3 ≤ 5) (by decide : 1 ≤ 5)
    (by omega : 0 < A)).mp ⟨u,hu,he⟩
  have he₂ := (normalized_iff hD (by decide : 3 ≤ 5) (by decide : 1 ≤ 5)
    (by omega : 0 < B)).mp ⟨v,hv,hf⟩
  apply h₃ D hs hD hbig A B ha hb
  · simpa only [show (2:ℕ)^(5-1)=16 by decide,show (2:ℤ)^(5-3)=4 by decide] using he₁
  · simpa only [show (2:ℕ)^(5-1)=16 by decide,show (2:ℤ)^(5-3)=4 by decide] using he₂

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1801_04770_R2_H2_R1.H2 := by
  intro h₁ h₂ h₃ D e A B u v hs hD he ha hb hu hv _ _ hA hB
  rcases le_or_gt D 300 with h|h
  · exfalso
    rcases he with rfl|rfl|rfl
    · exact small_exclusion (p:=3) (m:=3) h₁ hs hD h (Or.inl rfl) (by decide) ha hu hA
    · exact small_exclusion (p:=3) (m:=5) h₁ hs hD h (Or.inl rfl) (by decide) ha hu hA
    · exact small_exclusion (p:=5) (m:=5) h₁ hs hD h (Or.inr rfl) (by decide) ha hu hA
  rcases he with rfl|rfl|rfl
  · exact compare_cubic (m:=3) h₂ hs hD h (Or.inl rfl) ha hb hu hv hA hB
  · exact compare_cubic (m:=5) h₂ hs hD h (Or.inr rfl) ha hb hu hv hA hB
  · exact compare_quintic h₃ hs hD h ha hb hu hv hA hB

end OMA.R_arxiv_1801_04770_R2_H2_R1_H2_R1


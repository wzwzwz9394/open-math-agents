import OMAReductions.R_arxiv_1801_04770_R2_H2_R1_H1_R1
import Mathlib

/-!
# Short representatives for the odd squarefree twists

Use the order with z^2 = -2d. Modulo X, pick a small element eta
on the line defined by 2 + y*z. Its norm is c*X with c at most
25 + 2d/25. Dividing eta^p times the conjugate by X^p leaves a
residual of norm 2*c^p. Taking real parts gives one of two finite
lists of binary forms. The variables of those forms are unbounded.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382749
-- The small vector method used there is adapted to non-square moduli
-- and a non-unit trace here. The split at 300 is by @walterreade.

namespace OMA.R_arxiv_1801_04770_R2_H2_R1_H1_R1_H1_R1

open QuadraticAlgebra

/-- Cubic forms for exponents nine and fifteen. -/
def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → Squarefree d → d % 2 = 1 →
    ∀ c A B u v : ℤ, 1 ≤ c → 25*c ≤ 625+2*(d:ℤ) →
      let K := 2*(d:ℤ)
      A^2+K*B^2 = 2*c^3 →
      A*(u^3-3*K*u*v^2)+K*B*(3*u^2*v-K*v^3) = 2*c^3 →
      ∀ a m : ℕ, 2 < a → (m=3 ∨ m=5) → u^2+K*v^2 ≠ c*(a:ℤ)^m

/-- Quintic forms for exponent twenty-five. -/
def H2 : Prop :=
  ∀ d : ℕ, d ≤ 300 → Squarefree d → d % 2 = 1 →
    ∀ c A B u v : ℤ, 1 ≤ c → 25*c ≤ 625+2*(d:ℤ) →
      let K := 2*(d:ℤ)
      A^2+K*B^2 = 2*c^5 →
      A*(u^5-10*K*u^3*v^2+5*K^2*u*v^4)+K*B*(5*u^4*v-10*K*u^2*v^3+K^2*v^5) =
        2*c^5 →
      ∀ a : ℕ, 2 < a → u^2+K*v^2 ≠ c*(a:ℤ)^5

lemma rectangle (X : ℕ) :
    X < (Nat.sqrt (25*X)+1) * (Nat.sqrt (X/25)+1) := by
  have h₁ : 25*X < (Nat.sqrt (25*X)+1)^2 := Nat.lt_succ_sqrt' (25*X)
  have h₂ : X/25 < (Nat.sqrt (X/25)+1)^2 := Nat.lt_succ_sqrt' (X/25)
  have h₃ : X < 25*(Nat.sqrt (X/25)+1)^2 := by omega
  have hh := Nat.mul_lt_mul_of_lt_of_lt h₁ h₃
  by_contra! h
  have hpow := Nat.pow_le_pow_left h 2
  nlinarith only [hh,hpow]

lemma line_point (X : ℕ) (hX : 0 < X) (y : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧
      u^2 ≤ 25*(X:ℤ) ∧ 25*v^2 ≤ (X:ℤ) ∧ (X:ℤ) ∣ 2*v-y*u := by
  let : NeZero X := ⟨hX.ne'⟩
  let U := Nat.sqrt (25*X)
  let V := Nat.sqrt (X/25)
  let L := fun w : Fin (U+1) × Fin (V+1) =>
    ((2*(w.2.val:ℤ)-y*(w.1.val:ℤ) : ℤ) : ZMod X)
  have hc : Fintype.card (ZMod X) < Fintype.card (Fin (U+1) × Fin (V+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact rectangle X
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt L hc
  let u : ℤ := (a.1.val:ℤ)-b.1.val
  let v : ℤ := (a.2.val:ℤ)-b.2.val
  refine ⟨u,v,?_,?_,?_,?_⟩
  · dsimp only [u,v]
    by_contra! h
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have hu : u.natAbs ≤ U := by unfold u;omega
    have hle := (Nat.pow_le_pow_left hu 2).trans (Nat.sqrt_le' (25*X))
    zify at hle
    rw [sq_abs] at hle
    exact hle
  · have hv : v.natAbs ≤ V := by unfold v;omega
    have hle := (Nat.pow_le_pow_left hv 2).trans (Nat.sqrt_le' (X/25))
    have hle' : 25*v.natAbs^2 ≤ X := by omega
    zify at hle'
    rw [sq_abs] at hle'
    exact hle'
  · have hv := sub_eq_zero.mpr he
    dsimp only [L] at hv
    rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
    dsimp only [u,v]
    convert hv using 1
    ring


lemma scalar_cancel {D n : ℤ} {β γ : QuadraticAlgebra ℤ D 0} (hn : n ≠ 0)
    (h : algebraMap ℤ _ n * β = algebraMap ℤ _ n * γ) : β = γ := by
  ext
  · apply mul_left_cancel₀ hn
    simpa only [re_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using
      congrArg QuadraticAlgebra.re h
  · apply mul_left_cancel₀ hn
    simpa only [im_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero] using
      congrArg QuadraticAlgebra.im h

set_option maxHeartbeats 1100000 in
/-- Clearing X^p. The modulus and 2 are coprime. No assumption on
the class number of a quadratic order enters the construction. -/
lemma clear_power {D X : ℤ} {p : ℕ} (hX : 0 < X) (ho : Odd X)
    (α η θ : QuadraticAlgebra ℤ D 0)
    (hn : α.norm = 2*X^p)
    (hl : α ∣ algebraMap ℤ _ 2 * η - algebraMap ℤ _ X * θ) :
    ∃ δ : QuadraticAlgebra ℤ D 0, η^p * star α = algebraMap ℤ _ (X^p) * δ ∧
      α*δ = algebraMap ℤ _ 2 * η^p := by
  let C := algebraMap ℤ (QuadraticAlgebra ℤ D 0)
  have hc : IsCoprime X 2 := by
    obtain ⟨m,hm⟩ := ho
    exact ⟨1,-m,by rw [hm];ring⟩
  have hcp : IsCoprime ((C X)^p) ((C 2)^p) := (hc.map C).pow
  have ha : α * star α = C 2 * (C X)^p := by
    unfold C
    rw [← algebraMap_norm_eq_mul_star,hn,map_mul,map_pow]
  obtain ⟨β,hβ⟩ := dvd_trans hl (sub_dvd_pow_sub_pow (C 2 * η) (C X * θ) p)
  rw [mul_pow,mul_pow] at hβ
  have hd : (C X)^p ∣ (C 2)^p * (η^p * star α) := by
    refine ⟨θ^p * star α + β * C 2,?_⟩
    linear_combination (star α)*hβ + β*ha
  obtain ⟨δ,hδ⟩ := hcp.dvd_of_dvd_mul_left hd
  have hδ' : η^p * star α = algebraMap ℤ _ (X^p)*δ := by rw [map_pow];exact hδ
  refine ⟨δ,hδ',?_⟩
  apply scalar_cancel (pow_ne_zero p hX.ne')
  rw [map_pow]
  change (C X)^p*(α*δ) = (C X)^p*(C 2*η^p)
  linear_combination -(α)*hδ + η^p*ha

lemma residual_data {D X c : ℤ} {p : ℕ} (hX : 0 < X)
    (α η δ : QuadraticAlgebra ℤ D 0)
    (hn : α.norm = 2*X^p) (hu : η.norm = c*X)
    (hδ : η^p * star α = algebraMap ℤ _ (X^p)*δ)
    (he : α*δ = algebraMap ℤ _ 2 * η^p) :
    δ.norm = 2*c^p ∧ η^p * star δ = algebraMap ℤ _ (c^p)*α := by
  have h := congrArg QuadraticAlgebra.norm hδ
  rw [map_mul,map_pow,QuadraticAlgebra.norm_star,hn,hu,mul_pow,map_mul,QuadraticAlgebra.norm_algebraMap] at h
  have hv : δ.norm = 2*c^p := by
    apply mul_left_cancel₀ (show (X^p)^2 ≠ 0 by positivity)
    linarith only [h]
  refine ⟨hv,?_⟩
  apply scalar_cancel (show (2:ℤ) ≠ 0 by decide)
  rw [← mul_assoc,← he,mul_assoc,← algebraMap_norm_eq_mul_star,hv,map_mul,mul_comm α,mul_assoc]


set_option maxHeartbeats 1500000 in
/-- A finite list of residuals, independent of the size of X. -/
theorem reduce_point {d X p : ℕ} (hd : 0 < d) (hX : 0 < X) (ho : Odd X)
    (hp : 0 < p) {y : ℤ} (hy : (d:ℤ)*y^2+2=(X:ℤ)^p) :
    ∃ c : ℤ, 1 ≤ c ∧ 25*c ≤ 625+2*(d:ℤ) ∧
      ∃ η δ : QuadraticAlgebra ℤ (-(2*(d:ℤ))) 0, η.norm = c*X ∧
        δ.norm = 2*c^p ∧ (η^p * star δ).re = 2*c^p := by
  let D := -(2*(d:ℤ))
  let C := algebraMap ℤ (QuadraticAlgebra ℤ D 0)
  let α : QuadraticAlgebra ℤ D 0 := ⟨2,y⟩
  have hX' : 0 < (X:ℤ) := by exact_mod_cast hX
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hn : α.norm = 2*(X:ℤ)^p := by
    dsimp only [α,norm_def,D]
    linarith only [hy]
  obtain ⟨u,v,hne,hu,hv,hdiv⟩ := line_point X hX y
  let η : QuadraticAlgebra ℤ D 0 := ⟨u,v⟩
  have hnorm : η.norm = u^2+2*(d:ℤ)*v^2 := by dsimp only [η,norm_def,D];ring
  have hpos : 0 < η.norm := by
    rw [hnorm]
    rcases hne with h|h <;> positivity
  have hodd : Odd (X:ℤ) := by exact_mod_cast ho
  have hco : IsCoprime (X:ℤ) 2 := by
    obtain ⟨m,hm⟩ := hodd
    exact ⟨1,-m,by rw [hm];ring⟩
  have hmul : (X:ℤ) ∣ η.norm := by
    apply hco.dvd_of_dvd_mul_left
    rw [hnorm,show 2*(u^2+2*(d:ℤ)*v^2) =
      u^2*(X:ℤ)^p+(d:ℤ)*(2*v-y*u)*(2*v+y*u) by rw [← hy];ring]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ hp.ne') _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv _) _)
  obtain ⟨c,hc⟩ := hmul
  have hc₀ : 0 < c := pos_of_mul_pos_right (hc ▸ hpos : 0 < (X:ℤ)*c) hX'.le
  have hb : 25*c ≤ 625+2*(d:ℤ) := by
    apply le_of_mul_le_mul_left _ hX'
    have hle := mul_le_mul_of_nonneg_left hv (show 0 ≤ (d:ℤ) by omega)
    rw [hnorm] at hc
    linarith only [hc,hle,hu]
  have hη : η.norm = c*(X:ℤ) := hc.trans (mul_comm _ _)
  obtain ⟨k,hk⟩ := hdiv
  let θ : QuadraticAlgebra ℤ D 0 := ⟨0,k⟩
  have hlin : α ∣ C 2 * η - C X * θ := by
    refine ⟨C u,?_⟩
    unfold C
    ext <;> simp only [α,η,θ,re_mul,im_mul,re_sub,im_sub,
      algebraMap_re,algebraMap_im] <;> linarith only [hk]
  obtain ⟨δ,hδ,he⟩ := clear_power hX' hodd α η θ hn hlin
  obtain ⟨he₁,he₂⟩ := residual_data hX' α η δ hn hη hδ he
  refine ⟨c,by omega,hb,η,δ,hη,he₁,?_⟩
  rw [he₂]
  simp only [α,re_mul,algebraMap_re,algebraMap_im,mul_zero,zero_mul,add_zero]
  ring


lemma coords {K : ℤ} (η : QuadraticAlgebra ℤ (-K) 0) :
    η.norm = η.re^2 + K*η.im^2 := by rw [norm_def];ring

lemma cube {K : ℤ} (η δ : QuadraticAlgebra ℤ (-K) 0) :
    let u := η.re
    let v := η.im
    (η^3 * star δ).re =
      δ.re*(u^3-3*K*u*v^2)+K*δ.im*(3*u^2*v-K*v^3) := by
  simp only [pow_succ,pow_zero,re_one,im_one,re_mul,im_mul,re_star,im_star]
  ring

set_option maxHeartbeats 800000 in
lemma fifth {K : ℤ} (η δ : QuadraticAlgebra ℤ (-K) 0) :
    let u := η.re
    let v := η.im
    (η^5 * star δ).re =
      δ.re*(u^5-10*K*u^3*v^2+5*K^2*u*v^4)+K*δ.im*(5*u^4*v-10*K*u^2*v^3+K^2*v^5) := by
  simp only [pow_succ,pow_zero,re_one,im_one,re_mul,im_mul,re_star,im_star]
  ring

lemma no_cubic (h : H1) {d a m y : ℕ} (hd : d ≤ 300)
    (hs : Squarefree d) (hod : d%2=1) (ha : 2 < a) (ho : Odd a) (hm : m=3 ∨ m=5)
    (hy : d*y^2+2=(a^m)^3) : False := by
  have hx : 0 < a^m := pow_pos (by omega : 0 < a) m
  have he : (d:ℤ)*(y:ℤ)^2+2=((a^m:ℕ):ℤ)^3 := by exact_mod_cast hy
  obtain ⟨c,hc,hb,η,δ,hη,hδ,hform⟩ := reduce_point (by omega : 0 < d) hx ho.pow
    (by decide : 0 < 3) he
  rw [coords,Nat.cast_pow] at hη
  rw [coords] at hδ
  rw [cube] at hform
  exact h d hd hs hod c δ.re δ.im η.re η.im hc hb hδ hform a m ha hm hη

lemma no_quintic (h : H2) {d a y : ℕ} (hd : d ≤ 300)
    (hs : Squarefree d) (hod : d%2=1) (ha : 2 < a) (ho : Odd a)
    (hy : d*y^2+2=(a^5)^5) : False := by
  have hx : 0 < a^5 := pow_pos (by omega : 0 < a) 5
  have he : (d:ℤ)*(y:ℤ)^2+2=((a^5:ℕ):ℤ)^5 := by exact_mod_cast hy
  obtain ⟨c,hc,hb,η,δ,hη,hδ,hform⟩ := reduce_point (by omega : 0 < d) hx ho.pow
    (by decide : 0 < 5) he
  rw [coords,Nat.cast_pow] at hη
  rw [coords] at hδ
  rw [fifth] at hform
  exact h d hd hs hod c δ.re δ.im η.re η.im hc hb hδ hform a ha hη

/-- Even one admissible base is impossible under the two tests. -/
theorem exclusion (h₁ : H1) (h₂ : H2) (d e a y : ℕ) (hd : d ≤ 300)
    (hs : Squarefree d) (he : e=9 ∨ e=15 ∨ e=25) (ha : 2 < a) (hod : d%2=1)
    (ho : Odd a) (hy : d*y^2+2=a^e) : False := by
  rcases he with rfl|rfl|rfl
  · exact no_cubic (m:=3) (y:=y) h₁ hd hs hod ha ho (Or.inl rfl)
      (by rw [← pow_mul];exact hy)
  · exact no_cubic (m:=5) (y:=y) h₁ hd hs hod ha ho (Or.inr rfl)
      (by rw [← pow_mul];exact hy)
  · exact no_quintic (y:=y) h₂ hd hs hod ha ho (by rw [← pow_mul];exact hy)

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ d e a b u v hd hs he ha _ hod hra _ _ _ hu _
  have ho : Odd a := Nat.odd_iff.mpr (by omega)
  exact (exclusion h₁ h₂ d e a u hd hs he ha hod ho hu).elim

end OMA.R_arxiv_1801_04770_R2_H2_R1_H1_R1_H1_R1

import OMAReductions.R_oeis_a265482_R2
import Mathlib

-- Reduction oeis-a265482.R2.H2.R1 of step oeis-a265482.R2.H2
-- Credit: @MonMothma1ABY

/-!
# Two congruences for the surviving composite exponents

Write k = 8j + 7, x = 4^k and p = x² - x - 1. Suppose p is prime.
The root s = 2x - 1 of 5 modulo p is a nonsquare by quadratic reciprocity.
In the quadratic algebra with i² = -1, Frobenius conjugates x + i.
Squaring x + i gives x(1 + 2i). Since x is a square, this implies
(1 + 2i)^((p+1)/2) = s. Thus the quarter power has zero real part
and the eighth power lies on one of the two diagonals.

The identity (p+1)/8 = 2^(4k-3) - 2^(2k-3) turns the two diagonal
tests into integer recurrences with 4k-3 squarings modulo p in total.
The kernel verifies that neither equality holds at any composite k
in this class below 1024. For larger k the original coprimality
assumptions at d = 4m give fixed periodic exclusions on j. The two
remaining congruences concern opposite diagonals on the surviving indices.
-/
open QuadraticAlgebra

namespace OMA.R_oeis_a265482_R2_H2_R1

private lemma shifted_product (k : ℕ) (hk : 0 < k) :
    (16^k - 4^k - 1) + 1 = 4^k * (4^k - 1) := by
  have hp : 4 ≤ 4^k := by simpa using Nat.pow_le_pow_right (by decide : 0<4) hk
  have he : 16^k = 4^k * 4^k := by rw [← mul_pow]; rfl
  rw [he,Nat.mul_sub,Nat.mul_one]
  have := Nat.mul_le_mul_left (4^k) hp
  omega

private lemma odd_four_power (k : ℕ) (hk : Odd k) : 4^k % 20 = 4 := by
  obtain ⟨m,rfl⟩ := hk
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+2 by omega,pow_add,Nat.mul_mod,ih]
    rfl

-- The distinguished square root s = 2·4^k - 1 of 5 is a nonsquare.
private lemma sign_five {s p : ℕ} (hs : s % 20 = 7) (hp : p % 4 = 3)
    (he : s*s = 4*p+5) : ¬IsSquare (s : ZMod p) := by
  have hodd : Odd s := Nat.odd_iff.mpr (by omega)
  have ht : jacobiSym (2^2) s = 1 := by
    refine jacobiSym.sq_one' ?_
    change Nat.gcd 2 s = 1
    rw [Nat.gcd_rec,show s % 2 = 1 by omega]
    rfl
  have hm : jacobiSym (2^2*(p:ℤ)) s = jacobiSym (-5) s := by
    apply jacobiSym.mod_left'
    have h : 2^2*(p:ℤ) = (-5) + (s:ℤ)*s := by
      have : (s:ℤ)*s = 4*p+5 := by exact_mod_cast he
      linarith
    rw [h,Int.add_mul_emod_self_right]
  rw [jacobiSym.mul_left,ht,one_mul,jacobiSym.mod_right (-5) hodd,
    show s % (4 * (-5:ℤ).natAbs) = 7 from hs] at hm
  have hr : jacobiSym (s:ℤ) p = -1 := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four (by omega : s % 4 = 3) hp,hm]
    norm_num
  simpa only [Int.cast_natCast] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hr

private lemma frobenius_pair {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (x : ZMod p) :
    (⟨x,1⟩ : QuadraticAlgebra (ZMod p) (-1) 0) ^ (p+1) =
      ⟨x*x+1,0⟩ := by
  let A := QuadraticAlgebra (ZMod p) (-1) 0
  let i : A := ⟨0,1⟩
  let f := algebraMap (ZMod p) A
  let _ : CharP A p := by
    constructor
    intro n
    rw [← map_natCast f,← map_zero f,QuadraticAlgebra.algebraMap_inj, ZMod.natCast_eq_zero_iff]
  have hi : i^2 = -1 := by
    ext <;> simp [i,sq,A]
  have hi4 : i^4 = 1 := by rw [show 4=2*2 by rfl,pow_mul,hi];ring
  have hip : i^p = -i := by
    have he : p = 4*(p/4)+3 := by omega
    refine (congrArg (fun n : ℕ => i^n) he).trans ?_
    rw [pow_add,pow_mul,hi4,one_pow,one_mul,pow_succ,hi]
    ring
  have hx : (⟨x,1⟩ : A) = f x + i := by
    ext <;> simp [i,f,A]
  rw [hx,pow_succ,add_pow_char,← map_pow,ZMod.pow_card,hip]
  ext <;> simp [i,f,A]

-- Squaring x+i gives x·(1+2i). For prime p the half-power of 1+2i
-- is exactly the distinguished nonsquare root of 5.
private lemma half_root {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (x : ZMod p) (hx : x*x = x+1) (hs : IsSquare x) :
    (⟨1,2⟩ : QuadraticAlgebra (ZMod p) (-1) 0) ^ ((p+1)/2) = ⟨2*x-1,0⟩ := by
  let A := QuadraticAlgebra (ZMod p) (-1) 0
  let f := algebraMap (ZMod p) A
  let z : A := ⟨1,2⟩
  let w : A := ⟨x,1⟩
  have hsq : w^2 = f x * z := by
    ext <;> simp [A,z,w,f,sq,hx]
    ring
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  have hv : x^((p+1)/2) = x := by
    rw [show (p+1)/2=p/2+1 by omega,pow_succ,(ZMod.euler_criterion p hn).mp hs,one_mul]
  have h : f x * (z^((p+1)/2)) = f (x*x+1) := by
    calc
      _ = (f x * z)^((p+1)/2) := by rw [mul_pow,← map_pow,hv]
      _ = w^(p+1) := by rw [← hsq,← pow_mul,show 2*((p+1)/2)=p+1 by omega]
      _ = _ := frobenius_pair hp x
  have hy : x*x+1 = x*(2*x-1) := by linear_combination -hx
  rw [hy,map_mul] at h
  have h' : f x⁻¹ * (f x * z^((p+1)/2)) = f x⁻¹ * (f x * f (2*x-1)) :=
    congrArg (f x⁻¹ * ·) h
  rw [← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul,one_mul] at h'
  exact h'

private lemma quarter_real {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (x : ZMod p) (hx : x*x = x+1) (hs : IsSquare x) (hn : ¬ IsSquare (2*x-1)) :
    ((⟨1,2⟩ : QuadraticAlgebra (ZMod p) (-1) 0) ^ ((p+1)/4)).re = 0 := by
  let u := (⟨1,2⟩ : QuadraticAlgebra (ZMod p) (-1) 0) ^ ((p+1)/4)
  have hu : u*u = ⟨2*x-1,0⟩ := by
    rw [← sq]
    unfold u
    rw [← pow_mul,show (p+1)/4*2=(p+1)/2 by omega,half_root hp x hx hs]
  have him := congrArg QuadraticAlgebra.im hu
  have hre := congrArg QuadraticAlgebra.re hu
  simp only [im_mul,zero_mul,add_zero,re_mul] at him hre
  have h2 : (2:ZMod p) ≠ 0 := by
    have hl : 2 < p := by omega
    exact_mod_cast (show ((2:ℕ):ZMod p) ≠ 0 from
      fun h => hl.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h)))
  have hi : u.im ≠ 0 := by
    intro h
    rw [h,mul_zero,add_zero] at hre
    exact hn ⟨u.re,hre.symm⟩
  have h : 2*u.re*u.im = 0 := by linear_combination him
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hi)).resolve_left h2

private lemma residue_conditions (k : ℕ) (hk : Odd k) :
    let x := 4^k
    let p := 16^k-4^k-1
    let s := 2*x-1
    p%4=3 ∧ s%20=7 ∧ s*s=4*p+5 ∧ p+x+1=x*x := by
  intro x p s
  have hm : x%20=4 := odd_four_power k hk
  have hx : 4 ≤ x := hm ▸ Nat.mod_le x 20
  have hp : p+x+1 = x*x := by
    change 16^k-4^k-1+x+1=x*x
    rw [show 16^k = x*x by unfold x; rw [← mul_pow];rfl]
    have := Nat.mul_le_mul_left x hx
    omega
  have hx' : x % 4 = 0 := by omega
  have hx2 : (x*x)%4=0 := by rw [Nat.mul_mod,hx']
  refine ⟨by omega,by unfold s;omega,?_,hp⟩
  have hs : s+1=2*x := by unfold s;omega
  nlinarith [congrArg (fun n : ℕ => n*n) hs]

private lemma quarter_test (k : ℕ) (hk : Odd k) (p : ℕ)
    (he : p = 16^k-4^k-1) (hp : p.Prime) :
    ((⟨1,2⟩ : QuadraticAlgebra (ZMod p) (-1) 0) ^ ((p+1)/4)).re = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let x := 4^k
  let s := 2*x-1
  obtain ⟨hp4,hs,hsp,hpx⟩ : p%4=3 ∧ s%20=7 ∧ s*s=4*p+5 ∧ p+x+1=x*x := by
    rw [he]
    exact residue_conditions k hk
  have hx : (x:ZMod p)*x=x+1 := by
    rw [← Nat.cast_mul,← hpx,Nat.cast_add,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]
  have hsq : IsSquare (x:ZMod p) := by
    refine ⟨(↑(2^k:ℕ):ZMod p),?_⟩
    rw [← Nat.cast_mul,← mul_pow]
    rfl
  have hnn : ¬ IsSquare ((2:ZMod p)*x-1) := by
    have h := sign_five hs hp4 hsp
    have hx0 : 1 ≤ 2*x := by have : x%20=4 := odd_four_power k hk;omega
    unfold s at h
    rw [Nat.cast_sub hx0,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
    exact h
  exact quarter_real hp4 _ hx hsq hnn

-- In the eighth-power test one of the two diagonals has to vanish.
private lemma eighth_test (k : ℕ) (hk : Odd k) (p : ℕ)
    (he : p = 16^k-4^k-1) (hp : p.Prime) (ht : 2 ≤ k) :
    let v := (⟨1,2⟩ : QuadraticAlgebra (ZMod p) (-1) 0) ^ ((p+1)/8)
    v.re = v.im ∨ v.re = -v.im := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro v
  have h8 : 8 ∣ p+1 := by
    rw [he,shifted_product k (by omega)]
    have hd := pow_dvd_pow (4:ℕ) ht
    exact dvd_mul_of_dvd_left ((by decide : 8 ∣ (4:ℕ)^2).trans hd) _
  have hz := quarter_test k hk p he hp
  have hsq : (p+1)/4=(p+1)/8+(p+1)/8 := by omega
  rw [hsq,pow_add] at hz
  change (v*v).re=0 at hz
  rw [re_mul] at hz
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination hz)

private lemma complex_shift (k p : ℕ) (hk : 2 ≤ k) (he : p = 16^k-4^k-1)
    (hp : p.Prime) (ho : Odd k) :
    let z : QuadraticAlgebra (ZMod p) (-1) 0 := ⟨1,2⟩
    let u := z^(2^(4*k-3))
    let v := z^(2^(2*k-3))
    let a := u.re*v.re+u.im*v.im
    let b := u.im*v.re-u.re*v.im
    a = b ∨ a = -b := by
  intro z u v a b
  let w := z^((p+1)/8)
  have hp8 : p+1+4^k=16^k := by
    have hpos : 1 ≤ 4^k := Nat.pow_pos (by decide : 0 < 4)
    have hle : 4^k ≤ 4^k * 4^k := by simpa using Nat.mul_le_mul_left (4^k) hpos
    rw [he,shifted_product k (by omega),Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel hle,← mul_pow]
    rfl
  have hbase (n : ℕ) (h : 3 ≤ n) : (2:ℕ)^n = 2^(n-3)*8 := by
    conv_lhs => rw [← Nat.sub_add_cancel h, pow_add]
    rfl
  rw [show (4:ℕ)^k = 2^(2*k) by rw [pow_mul];rfl,
    show (16:ℕ)^k = 2^(4*k) by rw [pow_mul];rfl,hbase (2*k) (by omega),
    hbase (4*k) (by omega)] at hp8
  have hu : u = w * v := by
    unfold u w v
    rw [← pow_add,show 2^(4*k-3)=(p+1)/8+2^(2*k-3) by omega]
  have hh : w.re = w.im ∨ w.re = -w.im := eighth_test k ho p he hp hk
  unfold a b
  rw [hu,re_mul,im_mul]
  rcases hh with h | h
  · left; rw [h]; ring
  · right; rw [h]; ring

-- Compute two successive blocks of complex squarings using residues only.
private lemma squaring (p : ℕ) (hp : 0 < p) (j : ℕ) :
    let step (z : ℕ × ℕ) :=
      ((z.1*z.1+p-z.2*z.2%p)%p,(2*z.1*z.2)%p)
    let w := step^[j] (1,2)
    (⟨w.1,w.2⟩ : QuadraticAlgebra (ZMod p) (-1) 0) =
      (⟨1,2⟩ : QuadraticAlgebra (ZMod p) (-1) 0) ^ (2^j) := by
  intro step
  induction j with
  | zero => simp
  | succ j ih =>
    let v := step^[j] (1,2)
    have hh : v.2*v.2%p ≤ v.1*v.1+p := by
      exact (Nat.mod_lt _ hp).le.trans (Nat.le_add_left _ _)
    change (⟨v.1,v.2⟩ : QuadraticAlgebra (ZMod p) (-1) 0) = _ at ih
    rw [pow_succ,pow_mul,← ih,Function.iterate_succ_apply']
    change (⟨(step v).1,(step v).2⟩ : QuadraticAlgebra (ZMod p) (-1) 0) = _
    ext <;> simp only [step,sq,mk_mul_mk,ZMod.natCast_mod,Nat.cast_sub hh,Nat.cast_add,
      ZMod.natCast_self,Nat.cast_mul,Nat.cast_ofNat] <;> ring

private lemma two_congruences (k : ℕ) (hk : 2 ≤ k) (ho : Odd k)
    (p : ℕ) (he : p = 16^k-4^k-1) (hp : p.Prime) :
    let step (z : ℕ × ℕ) :=
      ((z.1*z.1+p-z.2*z.2%p)%p,(2*z.1*z.2)%p)
    let v := step^[2*k-3] (1,2)
    let u := step^[2*k] v
    let D := u.1*v.1 + u.2*v.2
    (D + u.1*v.2)%p = (u.2*v.1)%p ∨ (D + u.2*v.1)%p = (u.1*v.2)%p := by
  intro step v u D
  have hv : (⟨v.1,v.2⟩ : QuadraticAlgebra (ZMod p) (-1) 0) = ⟨1,2⟩ ^ (2^(2*k-3)) :=
    squaring p hp.pos (2*k-3)
  have hu : (⟨u.1,u.2⟩ : QuadraticAlgebra (ZMod p) (-1) 0) = ⟨1,2⟩ ^ (2^(4*k-3)) := by
    have hf : u = step^[4*k-3] (1,2) := by
      rw [show 4*k-3 = 2*k+(2*k-3) by omega,Function.iterate_add_apply]
    rw [hf]
    exact squaring p hp.pos (4*k-3)
  have h := complex_shift k p hk he hp ho
  dsimp only at h
  rw [← hu,← hv] at h
  change (D + u.1*v.2) ≡ (u.2*v.1) [MOD p] ∨ (D + u.2*v.1) ≡ (u.1*v.2) [MOD p]
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff]
  simp only [D,Nat.cast_add,Nat.cast_mul]
  rcases h with h|h
  · exact Or.inl (eq_sub_iff_add_eq.mp h)
  · rw [neg_sub] at h
    exact Or.inr (eq_sub_iff_add_eq.mp h)

-- Only the exponent residue j mod m matters for the test at d=4m.
private lemma periodic_test (j m : ℕ) :
    let k := 8*j+7
    let r := 8*(j%m)+7
    let q := 4^(8*m)-1
    (16^r-4^r-1).Coprime q ↔ (16^k-4^k-1).Coprime q := by
  intro k r q
  have hk : k = r+8*m*(j/m) := by
    unfold k r
    have h := Nat.mod_add_div j m
    rw [mul_assoc,← Nat.add_right_comm (8*(j%m)),← Nat.left_distrib,h]
  have hq : 4^(8*m) ≡ 1 [MOD q] := Nat.modEq_sub (Nat.pow_pos (by decide : 0 < 4))
  have hr : 4^r ≡ 4^k [MOD q] := by
    rw [hk,pow_add 4 r (8*m*(j/m)),pow_mul 4 (8*m) (j/m)]
    simpa only [one_pow,mul_one] using ((hq.pow (j/m)).mul_left (4^r)).symm
  have hro : Odd r := Nat.odd_iff.mpr (by unfold r;omega)
  have hko : Odd k := Nat.odd_iff.mpr (by unfold k;omega)
  have he : 16^r-4^r-1 ≡ 16^k-4^k-1 [MOD q] := by
    apply hr.add_right_cancel
    apply Nat.ModEq.add_right_cancel' 1
    rw [(residue_conditions r hro).2.2.2,(residue_conditions k hko).2.2.2]
    exact hr.mul hr
  rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,he.gcd_eq]

private lemma passes_wheel (j : ℕ) (hj : 128 ≤ j)
    (hc : ∀ d : ℕ, 0 < d → d ≤ 2*(8*j+7)^2 →
      (16^(8*j+7)-4^(8*j+7)-1).Coprime (4^(2*d)-1)) :
    ∀ m : ℕ, 1 ≤ m → m ≤ 315 →
    let r := 8*(j%m)+7
    (16^r-4^r-1).Coprime (4^(8*m)-1) := by
  intro m hm hm' r
  apply (periodic_test j m).mpr
  rw [show 8*m = 2*(4*m) by omega]
  apply hc _ (by omega)
  have hx : 1031^2 ≤ (8*j+7)^2 := Nat.pow_le_pow_left (by omega) _
  omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
private lemma finite_diagonals :
    ∀ j ∈ List.range 128,
    let k : ℕ := 8*j+7
    k.Prime ∨
    let p := 16^k-4^k-1
    let step (z : ℕ × ℕ) :=
      ((z.1*z.1+p-z.2*z.2%p)%p,(2*z.1*z.2)%p)
    let v := step^[2*k-3] (1,2)
    let u := step^[2*k] v
    let D := u.1*v.1 + u.2*v.2
    (D + u.1*v.2)%p ≠ (u.2*v.1)%p ∧ (D + u.2*v.1)%p ≠ (u.1*v.2)%p := by
  decide +kernel

private lemma composite_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ (a*b).Prime := by
  intro hp
  have h : 1 < a := ha
  have h' : a < a*b := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
      (show 1 < b from hb) (show 0 < a by omega)
  rcases (Nat.dvd_prime hp).mp (dvd_mul_right a b) with he | he <;> omega

private lemma exponent_index (a b : ℕ) (hab : (a*b)%8=7) :
    ∃ j, a*b = 8*j+7 := ⟨a*b/8,by omega⟩

private lemma finite_transfer (j : ℕ) (h : j < 128) (hn : ¬ (8*j+7).Prime)
    (hp : (16^(8*j+7)-4^(8*j+7)-1).Prime) : False := by
  have ht := (finite_diagonals j (List.mem_range.mpr h)).resolve_left hn
  have ho : Odd (8*j+7) := Nat.odd_iff.mpr (by omega)
  rcases two_congruences (8*j+7) (by omega) ho _ rfl hp with he | he
  · exact ht.1 he
  · exact ht.2 he

/-- Exclude a return on the positive diagonal after the periodic exclusions. -/
def H1 : Prop :=
  ∀ j : ℕ, 128 ≤ j →
    let k := 8*j+7
    ¬ k.Prime →
    (∀ m : ℕ, 1 ≤ m → m ≤ 315 →
      let r := 8*(j%m)+7
      (16^r-4^r-1).Coprime (4^(8*m)-1)) →
    let p := 16^k-4^k-1
    let step (z : ℕ × ℕ) :=
      ((z.1*z.1+p-z.2*z.2%p)%p,(2*z.1*z.2)%p)
    let v := step^[2*k-3] (1,2)
    let u := step^[2*k] v
    let D := u.1*v.1 + u.2*v.2
    (D + u.1*v.2)%p ≠ (u.2*v.1)%p

/-- Exclude a return on the negative diagonal after the periodic exclusions. -/
def H2 : Prop :=
  ∀ j : ℕ, 128 ≤ j →
    let k := 8*j+7
    ¬ k.Prime →
    (∀ m : ℕ, 1 ≤ m → m ≤ 315 →
      let r := 8*(j%m)+7
      (16^r-4^r-1).Coprime (4^(8*m)-1)) →
    let p := 16^k-4^k-1
    let step (z : ℕ × ℕ) :=
      ((z.1*z.1+p-z.2*z.2%p)%p,(2*z.1*z.2)%p)
    let v := step^[2*k-3] (1,2)
    let u := step^[2*k] v
    let D := u.1*v.1 + u.2*v.2
    (D + u.2*v.1)%p ≠ (u.1*v.2)%p

theorem main : H1 → H2 → OMA.R_oeis_a265482_R2.H2 := by
  intro h1 h2 a b ha hb he hc hp
  obtain ⟨j,hj⟩ := exponent_index a b he
  have hn := composite_mul ha hb
  rw [hj] at hn hc hp
  rcases lt_or_ge j 128 with hsmall | hbig
  · exact finite_transfer j hsmall hn hp
  have hs := passes_wheel j hbig hc
  have ho : Odd (8*j+7) := Nat.odd_iff.mpr (by omega)
  exact (two_congruences (8*j+7) (by omega) ho _ rfl hp).elim
    (h1 j hbig hn hs) (h2 j hbig hn hs)

end OMA.R_oeis_a265482_R2_H2_R1

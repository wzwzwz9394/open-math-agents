import OMAReductions.R_oeis_a161942_R3

-- Reduction oeis-a161942.R3.H4.R1 of step oeis-a161942.R3.H4
-- Credit: @teamwong111

/-!
# Prime powers at new records of an odd orbit

Give each exact prime power p^e weight 3 p^e for even e, 2 p^e otherwise.
An injective orbit has arbitrarily high strict weight records. Above 363
a record q^f must collect factors from at least two different input primes.
The exception behind the cutoff is the square repunit 3^4 ↦ 11^2.

It suffices to bound two quantities at these collisions. Bound the prime-power orders
of q modulo the odd primes in its outgoing divisor sum, and, separately
for each fixed f, bound q. The first bound forces a bound on f by lifting
the exponent. Neither bound needs to hold at arbitrary terms of the orbit.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.S_oeis_a161942 (a)

namespace OMA.R_oeis_a161942_R3_H4_R1

/-- Bound the outgoing orders that are prime powers at records with two sources. -/
def H1 : Prop :=
  ∀ x : ℕ → ℕ, Function.Injective x →
    (∀ i, Odd (x i) ∧ 1 < x i ∧ x (i+1) = a (x i)) →
    (∀ i : ℕ, 0 < i → x 0 < x i) →
    ∃ D : ℕ, ∀ i q f : ℕ, q ∈ (x (i+1)).primeFactors → (x (i+1)).factorization q = f →
      2 ≤ f → 363 < (if Even f then 3 else 2) * q^f →
      (∀ j ≤ i, ∀ p ∈ (x j).primeFactors,
        (if Even ((x j).factorization p) then 3 else 2) * p ^ (x j).factorization p <
          (if Even f then 3 else 2) * q^f) →
      (∃ p ∈ (x i).primeFactors, ∃ s ∈ (x i).primeFactors, p ≠ s ∧
        q ∣ sigma 1 (p ^ (x i).factorization p) ∧ q ∣ sigma 1 (s ^ (x i).factorization s)) →
      ∀ r ∈ (x (i+2)).primeFactors, r ∣ sigma 1 (q^f) →
        IsPrimePow (orderOf (q : ZMod r)) → orderOf (q : ZMod r) ≤ D

/-- For each fixed multiplicity, bound the primes at records with two sources. -/
def H2 : Prop :=
  ∀ x : ℕ → ℕ, Function.Injective x →
    (∀ i, Odd (x i) ∧ 1 < x i ∧ x (i+1) = a (x i)) →
    (∀ i : ℕ, 0 < i → x 0 < x i) →
    ∀ f : ℕ, ∃ B : ℕ, ∀ i q : ℕ, q ∈ (x (i+1)).primeFactors → (x (i+1)).factorization q = f →
      2 ≤ f → 363 < (if Even f then 3 else 2) * q^f →
      (∀ j ≤ i, ∀ p ∈ (x j).primeFactors,
        (if Even ((x j).factorization p) then 3 else 2) * p ^ (x j).factorization p <
          (if Even f then 3 else 2) * q^f) →
      (∃ p ∈ (x i).primeFactors, ∃ s ∈ (x i).primeFactors, p ≠ s ∧
        q ∣ sigma 1 (p ^ (x i).factorization p) ∧ q ∣ sigma 1 (s ^ (x i).factorization s)) →
      q ≤ B

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-833507.R1.lean#L37-L352 (via LTS Wiki)
-- Credit: @kimihiro64. The next two theorems are the odd-length square repunit result.
set_option maxHeartbeats 9000000 in
theorem repunit {r h : ℕ} (hr : 2 ≤ r) (hh : 0 < h)
    (hs : IsSquare (∑ i ∈ Finset.range (2*h+1), r^i)) : r=3 ∧ h=2 := by
  let orbit (r : ℤ) (n : ℕ) : ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ)
    (1,1) (fun _ v => ((2*r-1)*v.1 + 2*(r-1)*v.2,2*r*v.1 + (2*r-1)*v.2)) n
  let px (r : ℤ) (n : ℕ) := (orbit r n).1
  let py (r : ℤ) (n : ℕ) := (orbit r n).2

  have nx (r : ℤ) (n : ℕ) :
      px r (n+1) = (2*r-1)*px r n + 2*(r-1)*py r n := by rfl

  have ny (r : ℤ) (n : ℕ) :
      py r (n+1) = 2*r*px r n + (2*r-1)*py r n := by rfl

  have startX (r : ℤ) : px r 0 = 1 := by rfl
  have startY (r : ℤ) : py r 0 = 1 := by rfl

  have pellNorm (r : ℤ) (n : ℕ) :
      r*(px r n)^2 - (r-1)*(py r n)^2 = 1 := by
    induction n with
    | zero => rw [startX,startY];ring
    | succ n ih =>
      rw [nx,ny]
      linear_combination ih

  have longStep (r : ℤ) (m t : ℕ) :
      let u := r*(px r t)^2 + (r-1)*(py r t)^2
      let v := 2*px r t*py r t
      px r (m+(2*t+1)) = u*px r m+(r-1)*v*py r m ∧
      py r (m+(2*t+1)) = r*v*px r m+u*py r m := by
    induction t generalizing m with
    | zero =>
      simp only [mul_zero,zero_add,startX,startY,nx,ny]
      constructor <;> ring
    | succ t ih =>
      obtain ⟨hx,hy⟩ := ih (m+2)
      rw [show m+(2*(t+1)+1) = (m+2)+(2*t+1) by omega,hx,hy]
      simp only [show m+2=m+1+1 by omega,nx,ny]
      constructor <;> ring

  have compose (r : ℤ) (t j : ℕ) :
      let R := r*(px r t)^2
      px r (t+(2*t+1)*j) = px r t * px R j ∧
      py r (t+(2*t+1)*j) = py r t * py R j := by
    induction j with
    | zero => simp [startX,startY]
    | succ j ih =>
      intro R
      obtain ⟨hx,hy⟩ := ih
      have hR : R-1=(r-1)*(py r t)^2 := by unfold R;linarith only [pellNorm r t]
      rw [Nat.mul_succ,← add_assoc,(longStep r _ t).1,(longStep r _ t).2,hx,hy,nx R,ny R,
        show 2*R-1 = R+(R-1) by ring,hR]
      unfold R
      constructor <;> ring

  have posXY {r : ℤ} (hr : 2 ≤ r) (n : ℕ) :
      1 ≤ px r n ∧ 1 ≤ py r n := by
    induction n with
    | zero => simp [startX,startY]
    | succ n ih =>
      rw [nx,ny]
      obtain ⟨h1,h2⟩ := ih
      constructor <;> nlinarith

  have beyond {r : ℤ} (hr : 2 ≤ r) {n : ℕ} (hn : 0 < n) :
      r < px r n := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨h1,h2⟩ := posXY hr a
    rw [nx]
    nlinarith

  have firstResidue {m : ℕ} {r : ℤ} (h : (r:ZMod m)=0) (n : ℕ) :
      (↑(px r n):ZMod m)=(-1)^n*(2*(n:ZMod m)+1) ∧ (↑(py r n):ZMod m)=(-1)^n := by
    induction n with
    | zero => simp [startX,startY]
    | succ n ih =>
      rw [nx,ny]
      push_cast
      rw [ih.1,ih.2,h,pow_succ]
      constructor <;> ring

  have secondResidue {m : ℕ} {r : ℤ} (h : (r:ZMod m)^2=0) (n : ℕ) :
      3*(↑(px r n):ZMod m)=(-1)^n*(2*(n:ZMod m)+1)*(3-2*r*n*(n+1)) ∧
      3*(↑(py r n):ZMod m)=(-1)^n*(3-6*r*n*(n+1)) := by
    induction n with
    | zero => simp [startX,startY]
    | succ n ih =>
      rw [nx,ny]
      push_cast
      rw [pow_succ]
      obtain ⟨hx,hy⟩ := ih
      constructor
      · linear_combination (2*(r:ZMod m)-1)*hx + 2*(r-1)*hy -
          4*(-1:ZMod m)^n*n*(n+1)*(2*n+4)*h
      · linear_combination 2*(r:ZMod m)*hx + (2*r-1)*hy -
          4*(-1:ZMod m)^n*n*(n+1)*(2*n+4)*h

  have lengthDvd {r : ℤ} {p n : ℕ} (h : (p:ℤ) ∣ r) (hd : (p:ℤ) ∣ px r n) :
      p ∣ 2*n+1 := by
    have hh := (firstResidue ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h) n).1
    have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [hu] at hh
    have h1 := congrArg (fun z => (-1:ZMod p)^n*z) hh
    have hz : (2:ZMod p)*n+1 = 0 := by
      rw [mul_zero,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at h1
      exact h1.symm
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;exact hz)

  have firstIndex {p n : ℕ} {r : ℤ} (_hp : p.Prime) (ho : Odd p)
      (h : (p:ℤ) ∣ r) (hd : (p:ℤ) ∣ px r n) :
      ∃ j : ℕ, n = p/2 + (2*(p/2)+1)*j := by
    obtain ⟨v,hv⟩ := lengthDvd h hd
    have hodd : Odd v := (Nat.odd_mul.mp (show Odd (p*v) by rw [← hv];exact ⟨n,by ring⟩)).2
    obtain ⟨j,hj⟩ := hodd
    refine ⟨j,?_⟩
    rw [Nat.odd_iff] at ho
    have h1 : 2*(p/2)+1=p := by omega
    rw [h1]
    rw [hj,mul_add,mul_one] at hv
    nlinarith

  have badSquare {p r : ℕ} (hpr : p ∣ r) (hp : p.Prime) (ho : Odd p)
      (hd : (p:ℤ)^2 ∣ px r (p/2)) : p=3 := by
    have h1 : (↑(px r (p/2)):ZMod (p^2))=0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
      exact hd
    have h2 : ((↑(r:ℤ):ZMod (p^2)))^2=0 := by
      rw [Int.cast_natCast,← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow_of_dvd hpr 2
    have h5 : (p:ZMod (p^2))*r=0 := by
      rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,pow_two]
      exact mul_dvd_mul_left _ hpr
    have hh := (secondResidue h2 (p/2)).1
    rw [h1,mul_zero,Int.cast_natCast] at hh
    rw [Nat.odd_iff] at ho
    have h3 : 2*(↑(p/2:ℕ):ZMod (p^2))+1=p := by
      have hh' := congrArg (fun n : ℕ => (n:ZMod (p^2))) (show 2*(p/2)+1=p by omega)
      push_cast at hh'
      exact hh'
    rw [h3] at hh
    have hz : (p:ZMod (p^2))*3=0 := by
      have h4 := congrArg (fun z => (-1:ZMod (p^2))^(p/2)*z) hh
      rw [mul_zero,← mul_assoc,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at h4
      linear_combination -h4 + 2*(↑(p/2:ℕ):ZMod (p^2))*(↑(p/2:ℕ)+1)*h5
    have hd' : p^2 ∣ p*3 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;exact hz)
    rw [pow_two] at hd'
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
      (Nat.dvd_of_mul_dvd_mul_left hp.pos hd')

  have largeFactor {p x : ℕ} (hp : p.Prime) (hx : p < x)
      (hall : ∀ q : ℕ, q.Prime → q ∣ x → q=p) : p^2 ∣ x := by
    have h₁ : 1 < x := hp.one_lt.trans hx
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd h₁.ne'
    obtain ⟨b,hb⟩ := (show p ∣ x by rw [← hall q hq hqd];exact hqd)
    have hb' : b ≠ 1 := by intro h;rw [h,mul_one] at hb;omega
    obtain ⟨w,hw,hwd⟩ := Nat.exists_prime_and_dvd hb'
    have he := hall w hw (hwd.trans (by rw [hb];exact dvd_mul_left b p))
    rw [hb,pow_two]
    exact mul_dvd_mul_left _ (he ▸ hwd)

  have firstLarge {p n h : ℕ} {r : ℤ} (hp : p.Prime) (ho : Odd p)
      (hr : (p:ℤ) ≤ r) (hx : px r (p/2) ∣ (n:ℤ)^h)
      (hn : (n:ℤ) ∣ r) : (p:ℤ)^2 ∣ px r (p/2) := by
    have h2 := hp.two_le
    have hlt := hr.trans_lt (beyond (r:=r) (by omega) (show 0 < p/2 by omega))
    let x := (px r (p/2)).toNat
    have he : (x:ℤ) = px r (p/2) := Int.toNat_of_nonneg (by omega)
    rw [← he] at hx hlt ⊢
    have hx' : x ∣ n^h := by exact_mod_cast hx
    suffices p^2 ∣ x by exact_mod_cast this
    apply largeFactor hp (by omega)
    intro q hq hqd
    have hqn := hq.dvd_of_dvd_pow (hqd.trans hx')
    have hqr := dvd_trans (show (q:ℤ) ∣ (n:ℤ) by exact_mod_cast hqn) hn
    have hqp := lengthDvd hqr (show (q:ℤ) ∣ px r (p/2) by rw [← he];exact_mod_cast hqd)
    rw [Nat.odd_iff] at ho
    rw [show 2*(p/2)+1=p by omega] at hqp
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp

  have forced {p n i h : ℕ} {r : ℤ} (hp : p.Prime)
      (hr : (p:ℤ) ≤ r) (hpr : (p:ℤ) ∣ r) (hpx : (p:ℤ) ∣ px r i)
      (hx : px r i ∣ (n:ℤ)^h) (hn : (n:ℤ) ∣ r) :
      Odd p ∧ (p:ℤ)^2 ∣ px r (p/2) ∧ ¬(p:ℤ)^2 ∣ r ∧
        ∃ j, i=p/2+(2*(p/2)+1)*j ∧ px (r*px r (p/2)^2) j ∣ (n:ℤ)^h := by
    obtain ⟨b,hb⟩ := lengthDvd hpr hpx
    have ho := (Nat.odd_mul.mp (show Odd (p*b) by rw [← hb];exact ⟨i,by ring⟩)).1
    obtain ⟨j,hj⟩ := firstIndex hp ho hpr hpx
    rw [hj,(compose r (p/2) j).1] at hx
    have hd := firstLarge hp ho hr (dvd_trans (dvd_mul_right _ _) hx) hn
    refine ⟨ho,hd,?_,j,hj,dvd_trans (dvd_mul_left _ _) hx⟩
    intro hd'
    rw [← Nat.cast_pow] at hd hd'
    have ht := lengthDvd hd' hd
    rw [Nat.odd_iff] at ho
    rw [show 2*(p/2)+1=p by omega] at ht
    have hl := Nat.le_of_dvd hp.pos ht
    nlinarith [hp.two_le]

  have pure {r i h : ℕ} (hr : 2 ≤ r) (hh : 0 < h) (he : px r i = (r:ℤ)^h) :
      r=3 ∧ h=2 := by
    have hpr : (r:ℤ) ∣ px r i := by rw [he];exact dvd_pow_self _ hh.ne'
    have hx : px r i ∣ (r:ℤ)^h := by rw [he]
    have hall : ∀ p : ℕ, p.Prime → p ∣ r → p=3 := by
      intro p hp hd
      have hd' : (p:ℤ) ∣ r := by exact_mod_cast hd
      have hl := Nat.le_of_dvd (by omega : 0 < r) hd
      obtain ⟨ho,h2,_⟩ := forced hp (by exact_mod_cast hl) hd' (hd'.trans hpr) hx (dvd_refl _)
      exact badSquare hd hp ho h2
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
    have hp3 := hall p hp hd
    subst p
    have hl := Nat.le_of_dvd (by omega : 0 < r) hd
    have hd' : ((3:ℕ):ℤ) ∣ r := by exact_mod_cast hd
    obtain ⟨_,_,hn,j,hj,hxj⟩ := forced hp (by exact_mod_cast hl) hd' (hd'.trans hpr) hx (dvd_refl _)
    have hr3 : r=3 := by
      by_contra hne
      exact hn (by exact_mod_cast largeFactor hp (show 3 < r by omega) hall)
    subst r
    have hj0 : j=0 := by
      by_contra hne
      let R : ℤ := ↑(3:ℕ)*px (↑(3:ℕ)) (3/2)^2
      have hR : R=(3:ℤ)*9^2 := by rfl
      have hlt := beyond (r:=R) (by rw [hR];norm_num) (Nat.pos_of_ne_zero hne)
      have hz : 1 < (px R j).toNat := by omega
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hz.ne'
      have he' : (q:ℤ) ∣ px R j := by
        rw [← Int.toNat_of_nonneg (show 0 ≤ px R j by omega)]
        exact_mod_cast hqd
      have hq' : q ∣ 3^h := by exact_mod_cast he'.trans hxj
      have hq3 := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq')
      subst q
      have hR3 : ((3:ℕ):ℤ) ∣ R := by rw [hR];norm_num
      have hn' := (forced hp (by rw [hR];norm_num) hR3 he' hxj hR3).2.2.1
      exact hn' (by rw [hR];norm_num)
    rw [hj0] at hj
    have hi : i=0+1 := by omega
    rw [hi,nx,startX,startY] at he
    have he' : (3:ℤ)^h=3^2 := by norm_num at he ⊢;exact he.symm
    exact ⟨rfl,(pow_right_strictMono₀ (by decide : (1:ℤ)<3)).injective he'⟩

  have prevPell {r x y : ℕ} (hr : 2 ≤ r) (hx : 1 < x)
      (he : r*x^2 = (r-1)*y^2+1) :
      ∃ a b : ℕ, 0 < a ∧ a < x ∧ r*a^2 = (r-1)*b^2+1 ∧
        x=(2*r-1)*a+2*(r-1)*b ∧ y=2*r*a+(2*r-1)*b := by
    have hr1 : 1 ≤ r := by omega
    have hxy : x < y := by
      by_contra! h
      have h1 := Nat.mul_le_mul_left (r-1) (Nat.pow_le_pow_left h 2)
      have h2 := congrArg (fun z => z*x^2) (Nat.sub_add_cancel hr1)
      nlinarith only [he,h1,h2,hx]
    have hh : (r-1)*(2*x+1)+1 ≤ x^2 := by
      have hd := Nat.mul_le_mul_left (r-1) (Nat.pow_le_pow_left (show x+1 ≤ y from hxy) 2)
      have h2 := congrArg (fun z => z*x^2) (Nat.sub_add_cancel hr1)
      nlinarith only [he,hd,h2]
    have hx2 : 2*(r-1) < x := by
      by_contra! h
      nlinarith only [Nat.mul_le_mul_right x h,hh,Nat.zero_le (r-1)]
    let a := (2*r-1)*x - 2*(r-1)*y
    let b := (2*r-1)*y - 2*r*x
    have ha : 2*(r-1)*y < (2*r-1)*x := by
      have hh' : (2*(r-1)*y)^2 < ((2*r-1)*x)^2 := by
        zify [hr1,show 1 ≤ 2*r by omega] at he hx ⊢
        have ht : 0 < (x:ℤ)^2+4*((r:ℤ)-1) := by
          have hr' : (2:ℤ) ≤ r := by exact_mod_cast hr
          nlinarith
        nlinarith only [ht,congrArg (fun z => (4:ℤ)*((r:ℤ)-1)*z) he]
      exact lt_of_not_ge fun h => hh'.not_ge (Nat.pow_le_pow_left h 2)
    have hb : 2*r*x < (2*r-1)*y := by
      have hh' : (2*r*x)^2 < ((2*r-1)*y)^2 := by
        have hy2 : 2*r ≤ y := by omega
        zify [hr1,show 1 ≤ 2*r by omega] at he hr hy2 ⊢
        nlinarith only [congrArg (fun z => (4:ℤ)*r*z) he,hr,hy2,
          mul_self_le_mul_self (by positivity) hy2,mul_le_mul_of_nonneg_right hr
            (show 0 ≤ (r:ℤ) by positivity)]
      exact lt_of_not_ge fun h => hh'.not_ge (Nat.pow_le_pow_left h 2)
    have hlt : a < x := by
      have hh' := Nat.mul_lt_mul_of_pos_left hxy (show 0 < 2*(r-1) by omega)
      have h1 : (2*r-1)*x = 2*(r-1)*x+x := by rw [show 2*r-1=2*(r-1)+1 by omega];ring
      unfold a
      omega
    refine ⟨a,b,Nat.sub_pos_of_lt ha,hlt,?_⟩
    unfold a b
    zify [hr1,show 1 ≤ 2*r by omega,ha.le,hb.le] at he ⊢
    refine ⟨?_,?_,?_⟩
    · linear_combination he
    · ring
    · ring

  have pellAll {r x y : ℕ} (hr : 2 ≤ r) (hx : 0 < x)
      (he : r*x^2 = (r-1)*y^2+1) : ∃ i : ℕ, px r i = x ∧ py r i = y := by
    induction x using Nat.strong_induction_on generalizing y with
    | h x ih =>
      by_cases h1 : x=1
      · subst x
        rw [one_pow,mul_one] at he
        have hh : (r-1)*y^2=(r-1)*1 := by omega
        have hy := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r-1) hh
        have hy' : y=1 := by nlinarith
        exact ⟨0,by simp [startX],by simp [hy',startY]⟩
      obtain ⟨a,b,ha,hax,hab,hx',hy'⟩ := prevPell hr (by omega : 1 < x) he
      obtain ⟨i,hi,hj⟩ := ih a hax ha hab
      zify [show 1 ≤ r by omega,show 1 ≤ 2*r by omega] at hx' hy'
      exact ⟨i+1,by rw [nx,hi,hj];exact hx'.symm,by rw [ny,hi,hj];exact hy'.symm⟩

  obtain ⟨y,hy⟩ := hs
  have he := geom_sum_mul_add (r-1) (2*h+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r),hy,← pow_two,pow_succ r (2*h),mul_comm 2 h,pow_mul] at he
  have hp : r*(r^h)^2 = (r-1)*y^2+1 := by nlinarith only [he]
  obtain ⟨i,hi,_⟩ := pellAll hr (pow_pos (by omega : 0 < r) _) hp
  rw [Nat.cast_pow] at hi
  exact pure hr hh hi

theorem squareRow {p h : ℕ} (hp : p.Prime) (hh : 0 < h)
    (hs : IsSquare (σ 1 (p^(2*h)))) : p=3 ∧ h=2 := by
  rw [sigma_one_apply_prime_pow hp] at hs
  exact repunit hp.two_le hh hs

/-- Upper bounds for the expansion factor, using either p ≥ 3 or p ≥ 5. -/
lemma row_bound {p : ℕ} (hp : p.Prime) (c : ℕ) (hc : c + 1 ≤ p) (j : ℕ) :
    c * sigma 1 (p ^ j) < (c + 1) * p ^ j := by
  rw [sigma_one_apply_prime_pow hp]
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (c + 1) * p^j ≤ p^(j + 1) := by
      rw [pow_succ, mul_comm (p^j)]
      exact Nat.mul_le_mul_right _ hc
    rw [Finset.sum_range_succ, mul_add, add_mul c 1, one_mul]
    omega

/-- For an odd exponent, a single odd output factor can account for at most
two thirds of the input. At p = 3 we use the extra factor of two in the row. -/
lemma odd_row {p e b : ℕ} (hp : p.Prime) (hop : Odd p) (he : ¬ Even e)
    (hb : Odd b) (hd : b ∣ sigma 1 (p^e)) : 3 * b ≤ 2 * p^e := by
  have pos : 0 < sigma 1 (p^e) := sigma_pos 1 _ (pow_pos hp.pos _).ne'
  have cop := Nat.coprime_two_left.mpr hb
  by_cases p3 : p = 3
  · subst p
    have h4 : 4 ∣ sigma 1 (3^e) := by
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
      have hg := geom_sum_mul_add (2 : ℕ) (e + 1)
      change (∑ i ∈ Finset.range (e+1), 3^i) * 2 + 1 = 3^(e+1) at hg
      rw [← sigma_one_apply_prime_pow hp] at hg
      have ho : Odd (3^(k+1)) := hop.pow
      have h8 := Nat.eight_dvd_sq_sub_one_of_odd ho
      rw [← pow_mul, show (k+1)*2 = e+1 by omega, ← hg] at h8
      omega
    have hd4 : 4 * b ∣ sigma 1 (3^e) :=
      (cop.pow_left 2).mul_dvd_of_dvd_of_dvd h4 hd
    have := Nat.le_of_dvd pos hd4
    have h := row_bound hp 2 (by decide) e
    omega
  · have h5 : 5 ≤ p := by
      have := hp.two_le
      have := Nat.odd_iff.mp hop
      omega
    have h2 : 2 ∣ sigma 1 (p^e) := by
      rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero,
        OMA.R_oeis_a161942_R3.oddGeomParity (Nat.odd_iff.mp hop)]
      rw [Nat.even_iff] at he
      omega
    have := Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd h2 hd)
    have h := row_bound hp 4 h5 e
    omega

/-- A prime power produced by a single row cannot set a new weight record
above the exceptional transition from 3^4 to 11^2. -/
lemma single_source {p e q f : ℕ} (hp : p.Prime) (hop : Odd p) (he : 0 < e)
    (hoq : Odd q) (hd : q^f ∣ sigma 1 (p^e)) :
    (if Even f then 3 else 2) * q^f ≤ max 363 ((if Even e then 3 else 2) * p^e) := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp hop
    omega
  have hbound := row_bound hp 2 h3 e
  have pos : 0 < sigma 1 (p^e) := sigma_pos 1 _ (pow_pos hp.pos _).ne'
  have hle := Nat.le_of_dvd pos hd
  by_cases hE : Even e
  · rw [if_pos hE]
    by_cases hF : Even f
    · rw [if_pos hF]
      by_cases heq : sigma 1 (p^e) = q^f
      · obtain ⟨a, ha⟩ := hE
        obtain ⟨b, hb⟩ := hF
        have hea : e = 2 * a := by omega
        have hs : IsSquare (sigma 1 (p^(2*a))) :=
          ⟨q^b, by rw [← hea, heq, hb, pow_add]⟩
        obtain ⟨rfl, rfl⟩ := squareRow hp (by omega : 0 < a) hs
        have hv : sigma 1 (3^4) = 121 := by
          rw [sigma_one_apply_prime_pow hp]
          norm_num [Finset.sum_range_succ]
        rw [show e = 4 by omega, hv] at hle
        omega
      · obtain ⟨k, hk⟩ := hd
        have htwo : 2 ≤ k := by
          by_contra! h
          interval_cases k
          · simp [hk] at pos
          · simp [hk] at heq
        have := Nat.mul_le_mul_left (q^f) htwo
        omega
    · rw [if_neg hF]
      omega
  · have h := odd_row hp hop hE (hoq.pow : Odd (q^f)) hd
    rw [if_neg hE]
    split <;> omega

lemma order_dvd {p q d : ℕ} (hp : 1 < p) :
    orderOf (p : ZMod q) ∣ d ↔ q ∣ p^d - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (one_le_pow₀ hp.le),
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, Nat.cast_pow, eq_comm]

lemma two_val {p g t : ℕ} (hp : 1 < p) (ho : Odd p) (hg : 0 < g) (ht : 0 < t)
    (he : 2 ∣ g*t → 2 ∣ g) :
    padicValNat 2 (p^(g*t)-1) ≤ padicValNat 2 (p^g-1) + padicValNat 2 t := by
  have hn : ¬ 2 ∣ p := by have := Nat.odd_iff.mp ho; omega
  by_cases h : 2 ∣ g*t
  · have h1 := padicValNat.pow_two_sub_one hp hn (Nat.mul_pos hg ht).ne' (even_iff_two_dvd.mpr h)
    have h2 := padicValNat.pow_two_sub_one hp hn hg.ne' (even_iff_two_dvd.mpr (he h))
    rw [padicValNat.mul hg.ne' ht.ne'] at h1
    omega
  · have aux (d : ℕ) (hodd : ¬2 ∣ d) : padicValNat 2 (p^d-1) = padicValNat 2 (p-1) := by
      have hsum := OMA.R_oeis_a161942_R3.oddGeomParity (Nat.odd_iff.mp ho) d
      have nd : ¬ 2 ∣ ∑ i ∈ Finset.range d, p^i := by omega
      rw [← geom_sum_mul_of_one_le hp.le, padicValNat.mul (by omega) (by omega),
        padicValNat.eq_zero_of_not_dvd nd, zero_add]
    rw [aux _ h, aux g (fun ht' => h (dvd_mul_of_dvd_left ht' _))]
    omega

/-- If all odd prime factors of the geometric sum see orders dividing an
even L, then the full length divides L. For g = gcd(length,L), every
prime of p^length-1 already divides p^g-1. Lifting the exponent bounds
the quotient by length/g, which is impossible unless the quotient is 1. -/
lemma exponent_constraint {p d L : ℕ} (hp : 1 < p) (ho : Odd p) (hd : 0 < d)
    (hL : 2 ∣ L)
    (h : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ ∑ i ∈ Finset.range d, p^i →
      orderOf (p : ZMod q) ∣ L) : d ∣ L := by
  let g := d.gcd L
  let t := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left L hd
  have eq : g*t = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ht : 0 < t := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at eq; omega)
  have big : 1 < p^g := Nat.one_lt_pow hg.ne' hp
  have big' : 1 < p^d := Nat.one_lt_pow hd.ne' hp
  have div : p^d - 1 ∣ (p^g-1)*t := by
    apply (Nat.factorization_le_iff_dvd (by omega) (Nat.mul_pos (by omega) ht).ne').mp
    intro q
    by_cases z : (p^d-1).factorization q = 0
    · rw [z]; exact Nat.zero_le _
    have nz := (Nat.factorization_eq_zero_iff _ _).not.mp z
    push Not at nz
    obtain ⟨hq, hqd, _⟩ := nz
    rw [Nat.factorization_mul (by omega) ht.ne', Finsupp.add_apply, Nat.factorization_def _ hq,
      Nat.factorization_def _ hq, Nat.factorization_def _ hq]
    by_cases h2 : q = 2
    · subst q
      rw [← eq]
      exact two_val hp ho hg ht (fun v => Nat.dvd_gcd (eq ▸ v) hL)
    have hqg : q ∣ p^g - 1 := by
      apply (order_dvd hp).mp
      apply Nat.dvd_gcd ((order_dvd hp).mpr hqd)
      rw [← geom_sum_mul_of_one_le hp.le] at hqd
      rcases hq.dvd_mul.mp hqd with v | v
      · exact h q hq h2 v
      · have hv : orderOf (p : ZMod q) ∣ 1 := (order_dvd hp).mpr (by simpa using v)
        exact hv.trans (one_dvd _)
    have hn : ¬ q ∣ p^g := by
      intro v
      have := (Nat.dvd_add_iff_right hqg).mpr (show q ∣ p^g-1+1 by rwa [Nat.sub_add_cancel big.le])
      exact hq.not_dvd_one this
    let _ : Fact q.Prime := ⟨hq⟩
    have lte := padicValNat.pow_sub_pow (hq.odd_of_ne_two h2) big hqg hn ht.ne'
    rw [one_pow, ← pow_mul, eq] at lte
    exact lte.le
  have le := Nat.le_of_dvd (Nat.mul_pos (show 0 < p^g - 1 by omega) ht) div
  by_cases h1 : t = 1
  · rw [h1, mul_one] at eq
    exact eq ▸ (show g ∣ L from Nat.gcd_dvd_right _ _)
  have small : t < ∑ i ∈ Finset.range t, (p^g)^i := by
    have hh : (∑ _i ∈ Finset.range t, (1:ℕ)) < ∑ i ∈ Finset.range t, (p^g)^i := by
      apply Finset.sum_lt_sum (fun i _ => one_le_pow₀ big.le)
      exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using big⟩
    simpa using hh
  have bad := Nat.mul_lt_mul_of_pos_right small (show 0 < p^g-1 by omega)
  rw [geom_sum_mul_of_one_le big.le, ← pow_mul, eq, mul_comm t] at bad
  exact False.elim (bad.not_ge le)

lemma sigma_rows {m : ℕ} (hm : 0 < m) :
    sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
  rw [sigma_one_apply, Nat.sum_divisors hm.ne']
  exact Finset.prod_congr rfl fun p hp =>
    (sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)).symm

/-- When no single component supplies the entire output prime power, the
output prime must come from at least two different input components. -/
lemma collision {m q : ℕ} (hm : 0 < m) (hq : q ∈ (a m).primeFactors)
    (hs : ∀ p ∈ m.primeFactors, ¬q ^ (a m).factorization q ∣ sigma 1 (p ^ m.factorization p)) :
    2 ≤ (a m).factorization q ∧
    ∃ p ∈ m.primeFactors, ∃ r ∈ m.primeFactors, p ≠ r ∧
      q ∣ sigma 1 (p ^ m.factorization p) ∧ q ∣ sigma 1 (r ^ m.factorization r) := by
  have ⟨pr, dv, nz⟩ := Nat.mem_primeFactors.mp hq
  have d : a m ∣ sigma 1 m := Nat.ordCompl_dvd (sigma 1 m) 2
  rw [sigma_rows hm] at d
  obtain ⟨p, hp, hpd⟩ := (pr.prime.dvd_finsetProd_iff _).mp (dv.trans d)
  have hpos := pr.factorization_pos_of_dvd nz dv
  constructor
  · by_contra! hf
    exact hs p hp (by rw [show (a m).factorization q = 1 by omega, pow_one]; exact hpd)
  have hpow := (Nat.ordProj_dvd (a m) q).trans d
  rw [← Finset.mul_prod_erase _ _ hp] at hpow
  have split : q ∣ ∏ r ∈ m.primeFactors.erase p, sigma 1 (r ^ m.factorization r) := by
    by_contra h
    exact hs p hp (pr.prime.pow_dvd_of_dvd_mul_right _ h hpow)
  obtain ⟨r, hr, hrd⟩ := (pr.prime.dvd_finsetProd_iff _).mp split
  exact ⟨p, hp, r, (Finset.mem_erase.mp hr).2, (Finset.mem_erase.mp hr).1.symm, hpd, hrd⟩

/-- It suffices to control prime-power orders. Apply the length argument
to each exact prime-power factor of the length. The corresponding shorter
geometric sum divides the original sum. -/
lemma exponent_bound {m p D : ℕ} (hm : Odd m) (hp : p ∈ m.primeFactors)
    (h : ∀ r ∈ (a m).primeFactors, r ∣ sigma 1 (p ^ m.factorization p) →
      IsPrimePow (orderOf (p : ZMod r)) → orderOf (p : ZMod r) ≤ D) :
    m.factorization p + 1 ≤ (D+2).factorial := by
  have ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hp
  let d := m.factorization p + 1
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) (Nat.factorial_pos _).ne').mp
  intro s
  change d.factorization s ≤ _
  by_cases z : d.factorization s = 0
  · rw [z]; exact Nat.zero_le _
  have ps := Nat.prime_of_mem_primeFactors (n := d) (p := s)
    (by simpa using Finsupp.mem_support_iff.mpr z)
  let k := s ^ d.factorization s
  have kd : k ∣ d := Nat.ordProj_dvd _ _
  have kp : IsPrimePow k := ps.isPrimePow.pow z
  apply (ps.pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne').mp
  apply exponent_constraint pr.one_lt (hm.of_dvd_nat dv) (pow_pos ps.pos _)
    (Nat.dvd_factorial (by decide) (by omega))
  intro r hr hne hd
  have hd' : orderOf (p : ZMod r) ∣ k := by
    apply (order_dvd pr.one_lt).mpr
    rw [← geom_sum_mul_of_one_le pr.one_lt.le]
    exact dvd_mul_of_dvd_left hd _
  by_cases ht : orderOf (p : ZMod r) = 1
  · rw [ht]; exact one_dvd _
  have hs : r ∣ sigma 1 (p ^ m.factorization p) := by
    rw [sigma_one_apply_prime_pow pr]
    apply hd.trans
    apply (mul_dvd_mul_iff_right (show p - 1 ≠ 0 by have := pr.one_lt; omega)).mp
    rw [geom_sum_mul_of_one_le pr.one_lt.le, geom_sum_mul_of_one_le pr.one_lt.le]
    exact Nat.pow_sub_one_dvd_pow_sub_one p kd
  have ds : r ∣ sigma 1 m := by
    rw [sigma_rows hm.pos]
    exact hs.trans (Finset.dvd_prod_of_mem _ hp)
  rw [OMA.R_oeis_a161942_R3.splitSigma m] at ds
  have da : r ∣ a m := (hr.dvd_mul.mp ds).resolve_left fun h2 =>
    hne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2))
  have mem := Nat.mem_primeFactors.mpr ⟨hr,da,(OMA.R_oeis_a161942_R3.oddNext hm.pos).pos.ne'⟩
  exact Nat.dvd_factorial (Nat.pos_of_dvd_of_pos hd' (pow_pos ps.pos _))
    ((h r mem hs (kp.dvd hd' ht)).trans (by omega))

lemma unbounded_components (x : ℕ → ℕ) (inj : Function.Injective x)
    (pos : ∀ i, 0 < x i) (B : ℕ) :
    ∃ i, ∃ q ∈ (x i).primeFactors, B < q ^ (x i).factorization q := by
  by_contra! small
  obtain ⟨i, hi⟩ := OMA.R_oeis_a161942_R3.escapes x inj (B.factorial)
  have div : x i ∣ B.factorial := by
    apply (Nat.factorization_le_iff_dvd (pos i).ne' (Nat.factorial_pos B).ne').mp
    intro q
    by_cases hq : q ∈ (x i).primeFactors
    · have hp := Nat.prime_of_mem_primeFactors hq
      have h := Nat.dvd_factorial (pow_pos hp.pos _) (small i q hq)
      exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_pos B).ne').mp h
    · have nz : (x i).factorization q = 0 := by
        by_contra h
        exact hq (by simpa using (Finsupp.mem_support_iff.mpr h))
      rw [nz]
      exact Nat.zero_le _
  exact (hi i le_rfl).not_ge (Nat.le_of_dvd (Nat.factorial_pos B) div)

/-- A first crossing above any sufficiently large threshold has at least
two sources, and exceeds every component at all earlier times. -/
theorem record_collision (x : ℕ → ℕ) (inj : Function.Injective x)
    (step : ∀ i, Odd (x i) ∧ 1 < x i ∧ x (i+1) = a (x i))
    (M : ℕ) (hM : 363 ≤ M) (initial : 3 * x 0 ≤ M) :
    ∃ i q : ℕ, q ∈ (x (i+1)).primeFactors ∧
      let f := (x (i+1)).factorization q
      2 ≤ f ∧ M < (if Even f then 3 else 2) * q^f ∧
      (∀ j ≤ i, ∀ p ∈ (x j).primeFactors,
        (if Even ((x j).factorization p) then 3 else 2) * p ^ (x j).factorization p <
          (if Even f then 3 else 2) * q^f) ∧
      (∃ p ∈ (x i).primeFactors, ∃ s ∈ (x i).primeFactors, p ≠ s ∧
        q ∣ sigma 1 (p ^ (x i).factorization p) ∧ q ∣ sigma 1 (s ^ (x i).factorization s)) := by
  classical
  let w (j p : ℕ) := (if Even ((x j).factorization p) then 3 else 2) *
    p ^ (x j).factorization p
  have pos (j : ℕ) := (step j).1.pos
  have ex : ∃ j, ∃ p ∈ (x j).primeFactors, M < w j p := by
    obtain ⟨j,p,hp,h⟩ := unbounded_components x inj pos M
    exact ⟨j,p,hp,by unfold w; split <;> omega⟩
  obtain ⟨q,hq,hbig⟩ := Nat.find_spec ex
  have first (j : ℕ) (hj : j < Nat.find ex) (p : ℕ) (hp : p ∈ (x j).primeFactors) :
      w j p ≤ M := le_of_not_gt fun h => Nat.find_min ex hj ⟨p,hp,h⟩
  generalize ei : Nat.find ex = k at hq hbig first
  cases k with
  | zero =>
    have := Nat.le_of_dvd (pos 0) (Nat.ordProj_dvd (x 0) q)
    unfold w at hbig
    split at hbig <;> omega
  | succ i =>
    have hs : ∀ p ∈ (x i).primeFactors,
        ¬q ^ (x (i+1)).factorization q ∣ sigma 1 (p ^ (x i).factorization p) := by
      intro p hp hd
      have ⟨pp,dp,np⟩ := Nat.mem_primeFactors.mp hp
      have dq := Nat.dvd_of_mem_primeFactors hq
      have bound : w (i+1) q ≤ max 363 (w i p) :=
        single_source pp ((step i).1.of_dvd_nat dp) (pp.factorization_pos_of_dvd np dp)
          ((step (i+1)).1.of_dvd_nat dq) hd
      exact hbig.not_ge (bound.trans (max_le hM (first i (by omega) p hp)))
    have both := collision (pos i) (q := q) (by rwa [← (step i).2.2])
      (by rwa [← (step i).2.2])
    rw [← (step i).2.2] at both
    exact ⟨i,q,hq,both.1,hbig,fun j hj p hp =>
      lt_of_le_of_lt (first j (by omega) p hp) hbig,both.2⟩

theorem main : H1 → H2 → OMA.R_oeis_a161942_R3.H4 := by
  intro hOrders hPrimes
  refine ⟨0, ?_⟩
  intro x _ inj step low _
  obtain ⟨D, hd⟩ := hOrders x inj step low
  choose B hb using hPrimes x inj step low
  let R := Finset.range ((D+2).factorial)
  let cap := R.sup (fun f => 3 * B f ^ f)
  let M := max (max 363 (3 * x 0)) cap
  have top : 363 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨i,q,hq,hf,hbig,hrec,src⟩ :=
    record_collision x inj step M top ((le_max_right _ _).trans (le_max_left _ _))
  let f := (x (i+1)).factorization q
  have high := lt_of_le_of_lt top hbig
  have db := hd i q f hq rfl hf high hrec src
  have qb := hb f i q hq rfl hf high hrec src
  have hsize : f + 1 ≤ (D+2).factorial := by
    apply exponent_bound (step (i+1)).1 hq
    rw [← (step (i+1)).2.2]
    exact db
  have hcap : 3 * B f ^ f ≤ cap := Finset.le_sup
    (f := fun j => 3 * B j ^ j) (show f ∈ R from Finset.mem_range.mpr hsize)
  have hle : (if Even f then 3 else 2) * q^f ≤ 3 * B f ^ f :=
    Nat.mul_le_mul (by split <;> decide) (Nat.pow_le_pow_left qb f)
  exact False.elim (hbig.not_ge (hle.trans (hcap.trans (le_max_right _ _))))

end OMA.R_oeis_a161942_R3_H4_R1

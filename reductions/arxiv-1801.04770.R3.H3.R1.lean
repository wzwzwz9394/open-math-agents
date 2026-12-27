import OMAReductions.R_arxiv_1801_04770_R3

/-!
# A gap between the bases and two integer tests for the convergent case

For odd n ≥ 7, Theorem odd_gap gives a bound for *every* solution
of (a^n-2)(b^n-2)=x², with no restriction on the convergents.
Take A = a+b+2√(ab) and B = a+b-2√(ab). They have integer sum
and product q = (b-a)². For odd n = 2m+1, the trace recurrence
approximates (A-B)^n by an integer with error of order q^m B
when B is small. But 4^n(x+2) has a much smaller error if a is
too large for the gap b-a. Two distinct integers cannot be this close.

For the assigned case, let d be the gcd of the shifted powers.
Split d into coprime factors supported on primes dividing the
difference and the remaining primes, respectively. The former
divides (b-a)n by lifting the exponent. For the latter, two
distinct roots of 2 give a power-residue restriction. If this
second factor is trivial we prove b < a² and a does not divide b.

Theorem exact_reduction recovers the continued fraction condition
from the two integer tests. Both square exclusions remain open.

Source: Şiar and Keskin, Conjecture 32, https://arxiv.org/abs/1801.04770
-/

-- Credit: @winsid96

namespace OMA.R_arxiv_1801_04770_R3_H3_R1

/-- The trace of each power is integral. -/
lemma trace_int {A B : ℝ} {s q : ℤ} (hs : A+B = s) (hq : A*B = q) (j : ℕ) :
    ∃ z : ℤ, A^j+B^j = z := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨2,by norm_num⟩
  | one => exact ⟨s,by simpa only [pow_one] using hs⟩
  | more j ih ih' =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨y,hy⟩ := ih'
    refine ⟨s*y-q*z,?_⟩
    push_cast
    rw [← hs,← hq,← hz,← hy]
    ring

/-- Multiplication by the difference acts by shifting the exponent up
or down. Track the sign of the linear term in B through the recurrence. -/
lemma trace_error {A B : ℝ} {s q : ℤ} (hs : A+B = s) (hq : A*B = q)
    (h1 : 1 ≤ (q:ℝ)) (hb : 0 < B) (hB : B ≤ 1)
    (k j m : ℕ) (h : j+k = 2*m+1) :
    ∃ z : ℤ, let y := (-1:ℝ)^m * ((z:ℝ) - (A-B)^k * A^j)
             let F := (q:ℝ)^m * B
             y ≤ 2^k*F ∧ -(2^k*B)*F ≤ y ∧
               (j ≤ k+1 → (1-2^k*B)*F ≤ y) := by
  have hq0 : 0 < (q:ℝ) := by linarith
  induction k generalizing j m with
  | zero =>
    obtain ⟨z,hz⟩ := trace_int hs hq j
    refine ⟨z,?_⟩
    dsimp only
    rw [pow_zero,one_mul,← hz,add_sub_cancel_left,pow_zero,one_mul,one_mul]
    by_cases hm : m = 0
    · subst m
      have : j=1 := by omega
      rw [this,pow_one,pow_zero,pow_zero,one_mul]
      exact ⟨le_rfl,by nlinarith,fun _ => by nlinarith⟩
    · have hj : 2 ≤ j := by omega
      have small : |(-1:ℝ)^m * B^j| ≤ B*((q:ℝ)^m*B) := by
        rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (pow_pos hb _)]
        exact (pow_le_pow_of_le_one hb.le hB hj).trans (by
          have := one_le_pow₀ h1 (n:=m)
          nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg B)])
      obtain ⟨l,r⟩ := abs_le.mp small
      rw [← neg_mul] at l
      exact ⟨r.trans (mul_le_of_le_one_left (by positivity) hB),l,fun e => by omega⟩
  | succ k ih =>
    cases j with
    | zero =>
      have hk : k=2*m := by omega
      obtain ⟨z,hz⟩ := ih 1 m (by omega)
      let t := (s^2-4*q)^m
      have ht : (t:ℝ) = (A-B)^k := by
        unfold t
        push_cast
        rw [hk,pow_mul,← hs,← hq,show (A+B)^2-4*(A*B) = (A-B)^2 by ring]
      refine ⟨2*z-s*t,?_⟩
      dsimp only at hz ⊢
      push_cast
      rw [ht,← hs,pow_succ (A-B),pow_zero,mul_one,pow_succ (2:ℝ)]
      rw [pow_one] at hz
      obtain ⟨up,lo,strong⟩ := hz
      have pos : 0 < (q:ℝ)^m*B := by positivity
      exact ⟨by linarith only [up],by linarith only [lo],fun _ =>
        by linarith only [strong (by omega),pos]⟩
    | succ j =>
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨z,hz⟩ := ih (j+2) (m+1) (by omega)
        obtain ⟨y,hy⟩ := ih j m (by omega)
        refine ⟨z-q*y,?_⟩
        dsimp only at hz hy ⊢
        obtain ⟨zu,zl,_⟩ := hz
        obtain ⟨yu,yl,ys⟩ := hy
        have step : (A-B)^(k+1)*A^(j+1) =
            (A-B)^k*A^(j+2) - (q:ℝ)*((A-B)^k*A^j) := by rw [← hq];ring
        push_cast
        rw [step,pow_succ (-1:ℝ),pow_succ (2:ℝ),pow_succ (q:ℝ)]
        rw [pow_succ (-1:ℝ),pow_succ (q:ℝ)] at zu zl
        exact ⟨by linarith only [zu,mul_le_mul_of_nonneg_left yu hq0.le],
          by linarith only [zl,mul_le_mul_of_nonneg_left yl hq0.le],fun e =>
          by linarith only [zl,mul_le_mul_of_nonneg_left (ys (by omega)) hq0.le]⟩

lemma power_change {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hle : b ≤ 2*a) (n : ℕ) :
    a*(b^n-a^n) ≤ (2^n-1)*(b-a)*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ b by linarith)
    have h' := mul_le_mul_of_nonneg_left hle (show 0 ≤ (2^n-1)*(b-a)*a^n from
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (sub_nonneg.mpr hab))
        (by positivity))
    linarith only [h,h']

lemma shift_error {a b X Y z : ℝ} (ha : 0 < a) (hab : a ≤ b) (hle : b ≤ 2*a)
    (n : ℕ) (hx : 4 ≤ a^n) (hz : 0 < z) (hz2 : z^2 = a*b)
    (hX : X^2 = (a^n-2)*(b^n-2)) (hY : Y=X+2) (hlo : a^n ≤ Y) :
    0 ≤ z^n-Y ∧ a^2*(4^n*(z^n-Y)) ≤ 2*16^n*(b-a)^2 := by
  let P := a^n
  let Q := b^n
  have p : 0 < P := by unfold P; positivity
  have sum : P+Q ≥ 2*Y := by
    unfold P Q
    have := pow_le_pow_left₀ ha.le hab n
    nlinarith [sq_nonneg (a^n+b^n-2*Y),sq_nonneg (b^n-a^n)]
  have e : (z^n)^2-Y^2 = 2*(P+Q-2*Y) := by
    rw [pow_right_comm,hz2,mul_pow,hY]
    unfold P Q
    nlinarith only [hX]
  have big : Y ≤ z^n := by nlinarith [show 0 < z^n by positivity]
  refine ⟨sub_nonneg.mpr big,?_⟩
  have q : P ≤ Q := pow_le_pow_left₀ ha.le hab _
  have eq : (P+Q-2*Y)*(P+Q+2*Y-8) = (Q-P)^2 := by
    unfold P Q
    rw [hY]
    nlinarith only [hX]
  have extra : P ≤ P+Q+2*Y-8 := by
    change 4 ≤ P at hx
    change P ≤ Y at hlo
    linarith
  have h1 : (z^n-Y)*P^2 ≤ 2*(Q-P)^2 := by
    have a1 := mul_le_mul_of_nonneg_left (show P ≤ z^n+Y by
      change P ≤ Y at hlo
      linarith) (sub_nonneg.mpr big)
    have a2 := mul_le_mul_of_nonneg_left extra (sub_nonneg.mpr sum)
    have a3 : (z^n-Y)*P ≤ 2*(P+Q-2*Y) := by linarith only [a1,e]
    linarith only [mul_le_mul_of_nonneg_right a3 p.le,a2,eq]
  have h2 : (a*(Q-P))^2 ≤ (2^n*(b-a)*P)^2 := by
    apply pow_le_pow_left₀ (mul_nonneg ha.le (sub_nonneg.mpr q))
    unfold P Q
    exact (power_change ha hab hle n).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (sub_nonneg.mpr hab)) p.le)
  have e2 : ((2:ℝ)^n) ^ 2 = 4^n := by rw [pow_right_comm];norm_num
  rw [mul_pow,mul_pow,mul_pow,e2] at h2
  have h3 : a^2*(z^n-Y) ≤ 2*4^n*(b-a)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < P^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg a),h2]
  have e4 : (16:ℝ)^n = 4^n*4^n := by rw [← mul_pow];norm_num
  rw [e4]
  linarith only [mul_le_mul_of_nonneg_left h3 (show 0 ≤ (4:ℝ)^n by positivity)]

lemma integer_clash {A B a : ℝ} {q s r : ℤ} {n m : ℕ}
    (hs : A+B = s) (hq : A*B = q) (h1 : 1 ≤ (q:ℝ))
    (ha : 0 < a) (hA : a ≤ A) (hA' : A ≤ 8*a) (hb : 0 < B)
    (hn : n = 2*m+1) (hf : 4*2^n*(q:ℝ)^(m+1) < a) (hg : 64*16^n < a)
    (hlo : 0 ≤ (A-B)^n - (r:ℝ))
    (hup : a^2*((A-B)^n - (r:ℝ)) ≤ 2*16^n*(q:ℝ)) : False := by
  let F := (q:ℝ)^m * B
  let E := (A-B)^n - (r:ℝ)
  have hq0 : 0 < (q:ℝ) := by linarith
  have he : A*F = (q:ℝ)^(m+1) := by unfold F;rw [pow_succ];rw [← hq];ring
  have hF : 0 < F := by unfold F; positivity
  have hB : B ≤ F := le_mul_of_one_le_left hb.le (one_le_pow₀ h1)
  have hF' : F ≤ 2^n*F := le_mul_of_one_le_left hF.le (one_le_pow₀ (by norm_num))
  have small : 4*(2^n*F) < 1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ A from (ha.trans_le hA).le)
    rw [← he] at hf
    linarith only [hf,hA]
  have err : 4*E < F := by
    have hq' : (q:ℝ) ≤ A*F := by rw [he,pow_succ];exact le_mul_of_one_le_left hq0.le (one_le_pow₀ h1)
    have hq'' : (q:ℝ) ≤ 8*a*F := hq'.trans (mul_le_mul_of_nonneg_right hA' hF.le)
    apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
    change a^2*E ≤ _ at hup
    linarith only [hup,mul_lt_mul_of_pos_right hg hq0,mul_le_mul_of_nonneg_left hq'' ha.le]
  obtain ⟨z,hz⟩ := trace_error hs hq h1 hb (by linarith) n 0 m (by omega)
  dsimp only at hz
  rw [pow_zero,mul_one] at hz
  have hmag : |(z:ℝ)-(A-B)^n| ≤ 2^n*F ∧
      F/2 < |(z:ℝ)-(A-B)^n| := by
    have hl := hz.2.2 (by omega)
    have ht : 2^n*B ≤ 2^n*F := mul_le_mul_of_nonneg_left hB (by positivity)
    have hhalf : F/2 < (-1:ℝ)^m * ((z:ℝ)-(A-B)^n) := by
      change (1-2^n*B)*F ≤ _ at hl
      linarith only [hl,mul_lt_mul_of_pos_right (show 2^n*B < 1/2 by linarith) hF]
    have habs := abs_of_pos (lt_trans (show 0 < F/2 by positivity) hhalf)
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at habs
    rw [habs]
    exact ⟨hz.1,hhalf⟩
  have mm := abs_le.mp hmag.1
  change 0 ≤ E at hlo
  have e : E = (A-B)^n-(r:ℝ) := rfl
  have l : (r:ℝ)-1 < (z:ℝ) := by linarith
  have u : (z:ℝ) < (r:ℝ)+1 := by linarith
  have ez : z = r := by
    have : r-1 < z := by exact_mod_cast l
    have : z < r+1 := by exact_mod_cast u
    omega
  rw [ez,abs_sub_comm,abs_of_nonneg (show 0 ≤ (A-B)^n-(r:ℝ) from hlo)] at hmag
  linarith only [hmag.2,err,e,hF]

/-- Uniform separation for odd exponents. This does not use the
continued fraction restriction, minimality or the square class of ab. -/
theorem odd_gap {a b n x : ℕ} (ha : 2 < a) (hab : a < b) (hn : 6 < n)
    (ho : Odd n) (hx : (a^n-2)*(b^n-2) = x^2) :
    a ≤ 64*16^n ∨ a ≤ 4*2^n*(b-a)^(n+1) := by
  by_contra! bad
  obtain ⟨big,near⟩ := bad
  obtain ⟨m,hm⟩ := ho
  have hn0 : n ≠ 0 := by omega
  have hp : 4 ≤ a^n := by
    calc
      _ ≤ 3^2 := by decide
      _ ≤ a^n := by gcongr <;> omega
  have hq : a^n ≤ b^n := Nat.pow_le_pow_left hab.le _
  have lx : a^n ≤ x+2 := by
    have ll : (a^n-2)^2 ≤ x^2 := by
      rw [← hx,sq]
      exact Nat.mul_le_mul_left _ (by omega)
    have := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ll
    omega
  have hb : b ≤ 2*a := by
    have t : 0 < 4*2^n := by positivity
    have := (Nat.le_self_pow (Nat.succ_ne_zero n) (b-a)).trans
      (Nat.le_mul_of_pos_left _ t)
    have : b-a < a := lt_of_le_of_lt this near
    omega
  let z := Real.sqrt ((a:ℝ)*b)
  have ar : 0 < (a:ℝ) := by positivity
  have br : (a:ℝ) < b := by exact_mod_cast hab
  have lb : (b:ℝ) ≤ 2*a := by exact_mod_cast hb
  have z0 : 0 < z := by unfold z;exact Real.sqrt_pos.mpr (mul_pos ar (ar.trans br))
  have eq : z^2 = (a:ℝ)*b := Real.sq_sqrt (by positivity)
  have hx' : (x:ℝ)^2 = ((a:ℝ)^n-2)*((b:ℝ)^n-2) := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) hx.symm
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at hh
    push_cast at hh
    exact hh
  obtain ⟨l,r⟩ := shift_error ar br.le lb n (by exact_mod_cast hp) z0 eq hx'
    (show ((x:ℝ)+2) = x+2 from rfl) (by exact_mod_cast lx)
  let A := (a:ℝ)+b+2*z
  let B := (a:ℝ)+b-2*z
  let q : ℤ := ((b:ℤ)-a)^2
  let s : ℤ := 2*((a:ℤ)+b)
  let y : ℤ := 4^n*((x:ℤ)+2)
  have tr : A+B = s := by unfold A B s;push_cast;ring
  have prod : A*B = q := by unfold A B q;push_cast;nlinarith only [eq]
  have qe : (q:ℝ) = ((b:ℝ)-a)^2 := by unfold q;push_cast;rfl
  have ql : 1 ≤ (q:ℝ) := by
    rw [qe]
    have e : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
    nlinarith
  have pos : a ≤ A := by unfold A;linarith
  have up : A ≤ 8*(a:ℝ) := by
    have hz : z ≤ b := by nlinarith
    unfold A
    linarith
  have pb : 0 < B := pos_of_mul_pos_right (by rw [prod];linarith) (ar.le.trans pos)
  have diff : (A-B)^n - (y:ℝ) = 4^n*(z^n-((x:ℝ)+2)) := by
    rw [show A-B=4*z by unfold A B;ring,mul_pow]
    unfold y
    push_cast
    ring
  apply integer_clash tr prod ql ar pos up pb hm _ (by exact_mod_cast big)
    (by rw [diff];exact mul_nonneg (by positivity) l) (by rw [diff,qe];exact r)
  rw [qe,← pow_mul,show 2*(m+1)=n+1 by omega]
  have h := (Nat.cast_lt (α:=ℝ)).mpr near
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hab.le] at h
  push_cast at h
  exact h

lemma base_unit {a n q : ℕ} (hn : n ≠ 0) (hp : Nat.Prime q) (ho : q ≠ 2)
    (ha : a^n ≡ 2 [MOD q]) : a.Coprime q := by
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
  intro e
  have eq : 2 ≡ 0 [MOD q] := ha.symm.trans (Nat.dvd_iff_mod_eq_zero.mp (dvd_pow e hn))
  have : q ∣ 2 := Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.ModEq] using eq)
  exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)

/-- If the two roots of 2 are distinct, their quotient has nontrivial
order. Every prime p dividing that order also gives a residue test on 2. -/
lemma distinct_roots {a b n q : ℕ} (hn : n ≠ 0) (hab : a < b)
    (hp : Nat.Prime q) (ho : q ≠ 2)
    (ha : a^n ≡ 2 [MOD q]) (hb : b^n ≡ 2 [MOD q]) (hne : ¬ q ∣ b-a) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ q-1 ∧ 2^((q-1)/p) ≡ 1 [MOD q] := by
  have : Fact q.Prime := ⟨hp⟩
  have ac := base_unit hn hp ho ha
  have bc := base_unit hn hp ho hb
  have af := Nat.ModEq.pow_card_sub_one_eq_one hp ac
  have bf := Nat.ModEq.pow_card_sub_one_eq_one hp bc
  have nz : (b : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp bc.symm
  have eq (t : ℕ) (h : a^t ≡ b^t [MOD q]) :
      ((a:ZMod q)/b)^t = 1 := by
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero t nz),← Nat.cast_pow,← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have g : n.gcd (q-1) ≠ 1 := by
    intro e
    have h := pow_gcd_eq_one.mpr ⟨eq n (ha.trans hb.symm),eq (q-1) (af.trans bf.symm)⟩
    rw [e,pow_one,div_eq_one_iff_eq nz,ZMod.natCast_eq_natCast_iff] at h
    exact hne ((Nat.modEq_iff_dvd' hab.le).mp h)
  obtain ⟨p,hp',d⟩ := Nat.exists_prime_and_dvd g
  have pn := d.trans (Nat.gcd_dvd_left _ _)
  have pq := d.trans (Nat.gcd_dvd_right _ _)
  refine ⟨p,hp',pn,pq,?_⟩
  obtain ⟨j,hj⟩ := pn
  apply (ha.symm.pow ((q-1)/p)).trans
  rw [← pow_mul,hj,show p*j*((q-1)/p)=(q-1)*j by
    rw [mul_right_comm,Nat.mul_div_cancel' pq],pow_mul]
  simpa only [one_pow] using af.pow j

/-- Prime powers supported on b-a go into the first factor. The
second factor consists solely of primes at which 2 has distinct roots. -/
theorem split_modulus {a b n d : ℕ} (hn : 6 < n) (hab : a < b)
    (hd : 0 < d) (ha : 2 ≤ a^n) (ha' : d ∣ a^n-2) (hb' : d ∣ b^n-2) :
    ∃ l t : ℕ, d = l*t ∧ l.Coprime t ∧ l ∣ (b-a)*n ∧
      ∀ q : ℕ, q.Prime → q ∣ t → ¬ q ∣ b-a ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ q-1 ∧ 2^((q-1)/p) ≡ 1 [MOD q] := by
  have hn' : n ≠ 0 := by omega
  have ab := Nat.pow_le_pow_left hab.le n
  induction d using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow q k hq =>
    by_cases hk : k=0
    · exact ⟨1,1,by simp [hk],by simp,one_dvd _,fun r hr dr => False.elim (hr.not_dvd_one dr)⟩
    have dv : q ∣ q^k := dvd_pow (dvd_refl _) hk
    have qa := ((Nat.modEq_iff_dvd' ha).mpr (dv.trans ha')).symm
    have qb := ((Nat.modEq_iff_dvd' (ha.trans ab)).mpr (dv.trans hb')).symm
    have even (h : q=2) : q^k ∣ b-a := by
      subst q
      have ea : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (n:=n)
        (Nat.dvd_iff_mod_eq_zero.mpr (qa.trans (Nat.ModEq.refl 2)))
      have eb : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow (n:=n)
        (Nat.dvd_iff_mod_eq_zero.mpr (qb.trans (Nat.ModEq.refl 2)))
      have e1 : k=1 := by
        by_contra e
        have e4 : 4 ∣ a^n := (pow_dvd_pow 2 (by omega : 2 ≤ n)).trans
          (pow_dvd_pow_of_dvd ea n)
        have e4' : 4 ∣ a^n-2 := (pow_dvd_pow 2 (by omega : 2 ≤ k)).trans ha'
        omega
      rw [e1,pow_one]
      omega
    by_cases e : q ∣ b-a
    · refine ⟨q^k,1,by simp,by simp,?_,fun r hr dr => False.elim (hr.not_dvd_one dr)⟩
      by_cases h2 : q=2
      · exact dvd_mul_of_dvd_left (even h2) _
      have both : q^k ∣ b^n-a^n := by
        apply (Nat.modEq_iff_dvd' ab).mp
        exact ((Nat.modEq_iff_dvd' ha).mpr ha').symm.trans
          ((Nat.modEq_iff_dvd' (ha.trans ab)).mpr hb')
      rw [pow_dvd_iff_le_emultiplicity,emultiplicity_mul hq.prime]
      rw [pow_dvd_iff_le_emultiplicity,Nat.emultiplicity_pow_sub_pow hq (hq.odd_of_ne_two h2)
        e (hq.coprime_iff_not_dvd.mp (base_unit hn' hq h2 qb).symm)] at both
      exact both
    · have h2 : q ≠ 2 := fun h => e (dv.trans (even h))
      refine ⟨1,q^k,by simp,by simp,one_dvd _,?_⟩
      intro r hr dr
      have er := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow dr)
      subst r
      exact ⟨e,distinct_roots hn' hab hq h2 qa qb e⟩
  | coprime x y hx hy hc ih jh =>
    obtain ⟨l,t,e,c,dv,f⟩ := ih (by omega) ((dvd_mul_right x y).trans ha')
      ((dvd_mul_right x y).trans hb')
    obtain ⟨L,T,E,C,D,F⟩ := jh (by omega) ((dvd_mul_left y x).trans ha')
      ((dvd_mul_left y x).trans hb')
    subst x y
    refine ⟨l*L,t*T,by ac_rfl,?_,?_,?_⟩
    · rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
      exact ⟨⟨c,hc.of_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)⟩,
        hc.symm.of_dvd (dvd_mul_right _ _) (dvd_mul_left _ _),C⟩
    · exact (hc.of_dvd (dvd_mul_right _ _) (dvd_mul_right _ _)).mul_dvd_of_dvd_of_dvd dv D
    · intro r hr dr
      exact (hr.dvd_mul.mp dr).elim (f r hr) (F r hr)

lemma growth {a b c n : ℕ} (hn : 6 < n) (h : 2*a ≤ b)
    (base : (c*7)^2*a^7 ≤ 4*b^7) : (c*n)^2*a^n ≤ 4*b^n := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    have h2 : (c*(n+1))^2 ≤ 2*(c*n)^2 := by
      have : (n+1)^2 ≤ 2*n^2 := by nlinarith
      nlinarith only [Nat.mul_le_mul_left (c^2) this]
    rw [pow_succ a,pow_succ b]
    calc
      _ ≤ 2*(c*n)^2*(a^n*a) := Nat.mul_le_mul_right _ h2
      _ = (c*n)^2*a^n*(2*a) := by ring
      _ ≤ 4*b^n*b := Nat.mul_le_mul ih h
      _ = _ := by ring

lemma remove_base {a n d c : ℕ} (hn : 0 < n) (ha : 2 ≤ a^n)
    (hd : d ∣ a^n-2) (div : d ∣ a*c) : d ∣ 2*c := by
  have e : d ∣ a^n*c := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ,mul_assoc]
    exact dvd_mul_of_dvd_right div _
  have e' := Nat.dvd_sub e (dvd_mul_of_dvd_left hd c)
  rwa [← Nat.sub_mul,Nat.sub_sub_self ha] at e'

lemma small_modulus {a b n d : ℕ} (ha : 2 < a) (hab : a < b) (hn : 6 < n)
    (hd : d ∣ a^n-2) (div : d ∣ (b-a)*n) (high : 4*b^n < d^2*a^n) :
    b < a^2 ∧ ¬ a ∣ b := by
  have ha0 : 0 < a := by omega
  constructor
  · by_contra! h
    have ds := Nat.le_of_dvd (show 0 < (b-a)*n by exact Nat.mul_pos (by omega) (by omega)) div
    have base : ((b-a)*7)^2*a^7 ≤ 4*b^7 := by
      have f : 49 ≤ 4*a^3 := by nlinarith [Nat.pow_le_pow_left (show 3 ≤ a by omega) 3]
      calc
        _ ≤ (b*7)^2*a^7 := by gcongr;omega
        _ = 49*(b^2*a^7) := by ring
        _ ≤ 4*a^3*(b^2*a^7) := Nat.mul_le_mul_right _ f
        _ = 4*b^2*(a^2)^5 := by ring
        _ ≤ 4*b^2*b^5 := by gcongr
        _ = _ := by ring
    exact high.not_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ds 2)).trans
      (growth hn (by nlinarith) base))
  · rintro ⟨r,hr⟩
    have h2 : 2 ≤ r := by nlinarith
    have w : b-a = a*(r-1) := by rw [hr,Nat.mul_sub,mul_one]
    rw [w,mul_assoc] at div
    have pa := ha.trans_le (Nat.le_self_pow (show n ≠ 0 by omega) a)
    have e := remove_base (by omega : 0 < n) pa.le hd div
    rw [← mul_assoc] at e
    have ds := Nat.le_of_dvd (show 0 < 2*(r-1)*n by
      have : 0 < r-1 := by omega
      positivity) e
    have base : (2*(r-1)*7)^2*a^7 ≤ 4*b^7 := by
      rw [hr,mul_pow a r]
      have s : ((r-1)*7)^2 ≤ r^7 := by
        by_cases h : r=2
        · subst r;decide
        calc
          _ ≤ (r*7)^2 := by gcongr;omega
          _ = r^2*49 := by ring
          _ ≤ r^2*r^5 := Nat.mul_le_mul_left _ (le_trans (by decide : 49 ≤ 3^5)
            (Nat.pow_le_pow_left (by omega : 3 ≤ r) 5))
          _ = _ := by ring
      nlinarith only [Nat.mul_le_mul_left (4*a^7) s]
    exact high.not_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ds 2)).trans
      (growth hn (by nlinarith) base))

lemma size_bounds {A B d u v : ℕ} (hu : 0 < u) (hv : u < v)
    (ha : A = d*u^2+2) (hb : B = d*v^2+2) (hl : 2*v ≤ d*u) :
    4*B < d^2*A ∧ B < A^3 := by
  have d2 : 2 < d := by
    by_contra! hh
    have := Nat.mul_le_mul_right u hh
    omega
  have h : 4*B < d^2*A := by
    rw [ha,hb]
    nlinarith only [Nat.mul_le_mul_left d (Nat.pow_le_pow_left hl 2),
      Nat.pow_lt_pow_left d2 (by decide : 2 ≠ 0)]
  have dA : d ≤ A := by
    rw [ha]
    exact (Nat.le_mul_of_pos_right _ (pow_pos hu 2)).trans (by omega)
  refine ⟨h,?_⟩
  rw [pow_succ A 2]
  exact lt_of_lt_of_le (show B < d^2*A by omega)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left dA _))

lemma gcd_square {d u v : ℕ} (hc : u.Coprime v) :
    (d*u^2).gcd (d*v^2) = d := by
  rw [Nat.gcd_mul_left,(hc.pow_left 2 |>.pow_right 2).gcd_eq_one,mul_one]

lemma decode {A B u v : ℕ} (ha : 2 < A) (hab : A < B) (hu : 0 < u)
    (hd : u^2 ∣ A-2) (hs : 2*v*u ≤ A-2)
    (he : (A-2)*v^2 = (B-2)*u^2) :
    ∃ d : ℕ, 0 < d ∧ u < v ∧ A = d*u^2+2 ∧ B = d*v^2+2 ∧ 2*v ≤ d*u := by
  obtain ⟨d,h⟩ := hd
  rw [mul_comm] at h
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at h;omega)
  have h' : d*v^2 = B-2 := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hu 2)
    rw [← he,h]
    ring
  have e : u^2 < v^2 := Nat.lt_of_mul_lt_mul_left (show d*u^2 < d*v^2 by omega)
  refine ⟨d,hd0,(Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp e,by omega,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ hu
  rwa [h,sq,← mul_assoc] at hs

/-- Common divisors supported on primes dividing the difference.
Here the search for b ends strictly before the square of a. -/
def H1 : Prop :=
  ∀ a b n d : ℕ, 2 < a → a < b → 6 < n →
    (∀ m : ℕ, m ∣ n → 6 < m → m = n) → Odd n → ¬ IsSquare (a*b) →
    (a ≤ 64*16^n ∨ a ≤ 4*2^n*(b-a)^(n+1)) → b < a^2 → ¬ a ∣ b →
    d = (a^n-2).gcd (b^n-2) → d ∣ (b-a)*n →
    4*b^n < d^2*a^n → 4*(b^n-2) ≤ d^2*(a^n-2) →
    IsSquare ((a^n-2)/d) → ¬ IsSquare ((b^n-2)/d)

/-- A nontrivial factor t on which the two roots of 2 are distinct
at every prime. Only primes satisfying the displayed residue test occur. -/
def H2 : Prop :=
  ∀ a b n d l t : ℕ, 2 < a → a < b → 6 < n →
    (∀ m : ℕ, m ∣ n → 6 < m → m = n) → Odd n → ¬ IsSquare (a*b) →
    (a ≤ 64*16^n ∨ a ≤ 4*2^n*(b-a)^(n+1)) → b < a^3 →
    d = (a^n-2).gcd (b^n-2) → ¬ d ∣ (b-a)*n →
    d = l*t → l.Coprime t → l ∣ (b-a)*n → 1 < t →
    (∀ q : ℕ, q.Prime → q ∣ t → ¬ q ∣ b-a ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ q-1 ∧ 2^((q-1)/p) ≡ 1 [MOD q]) →
    4*b^n < d^2*a^n → 4*(b^n-2) ≤ d^2*(a^n-2) →
    IsSquare ((a^n-2)/d) → ¬ IsSquare ((b^n-2)/d)

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R3.H3 := by
  intro h1 h2 a b n k ha hab hn hmin ho hns
  let c := (Real.sqrt (((b^n:ℕ):ℝ)/(a^n:ℕ))).convergent k
  let u := c.den
  let v := c.num.natAbs
  change u^2 ∣ a^n-2 → 2*v*u ≤ a^n-2 → (a^n-2)*v^2 ≠ (b^n-2)*u^2
  intro hd hl he
  have hn' : n ≠ 0 := by omega
  have pa := ha.trans_le (Nat.le_self_pow hn' a)
  have ab := Nat.pow_lt_pow_left hab hn'
  have hu : 0 < u := c.den_pos
  obtain ⟨d,dp,hv,A,B,le⟩ := decode pa ab hu hd hl he
  have aa : a^n-2 = d*u^2 := by omega
  have bb : b^n-2 = d*v^2 := by omega
  have gd : d = (a^n-2).gcd (b^n-2) := by
    rw [aa,bb,gcd_square (show u.Coprime v from c.reduced.symm)]
  have da : d ∣ a^n-2 := by rw [gd];exact Nat.gcd_dvd_left _ _
  have db : d ∣ b^n-2 := by rw [gd];exact Nat.gcd_dvd_right _ _
  have gap := odd_gap (x:=d*u*v) ha hab hn ho (by rw [aa,bb];ring)
  obtain ⟨high,cub⟩ := size_bounds hu hv A B le
  have low : 4*(b^n-2) ≤ d^2*(a^n-2) := by
    rw [aa,bb]
    nlinarith only [Nat.mul_le_mul_left d (Nat.pow_le_pow_left le 2)]
  have su : IsSquare ((a^n-2)/d) := ⟨u,by rw [aa,Nat.mul_div_cancel_left _ dp,sq]⟩
  have sv : IsSquare ((b^n-2)/d) := ⟨v,by rw [bb,Nat.mul_div_cancel_left _ dp,sq]⟩
  by_cases small : d ∣ (b-a)*n
  · obtain ⟨up,nd⟩ := small_modulus ha hab hn da small high
    exact h1 a b n d ha hab hn hmin ho hns gap up nd gd small high low su sv
  · obtain ⟨l,t,e,cop,dl,pr⟩ := split_modulus hn hab dp pa.le da db
    have t1 : 1 < t := by
      by_contra! h
      rcases (show t=0 ∨ t=1 by omega) with rfl | rfl
      · simp [e] at dp
      · simp only [mul_one] at e
        exact small (e.symm ▸ dl)
    rw [pow_right_comm a n 3] at cub
    exact h2 a b n d l t ha hab hn hmin ho hns gap
      ((Nat.pow_lt_pow_iff_left hn').mp cub) gd small e cop dl t1 pr high low su sv

lemma recover (test : OMA.R_arxiv_1801_04770_R3.H3)
    {a b n d : ℕ} (ha : 2 < a) (hab : a < b) (hn : 6 < n)
    (hmin : ∀ m : ℕ, m ∣ n → 6 < m → m = n) (ho : Odd n) (hns : ¬ IsSquare (a*b))
    (gd : d = (a^n-2).gcd (b^n-2)) (low : 4*(b^n-2) ≤ d^2*(a^n-2))
    (su : IsSquare ((a^n-2)/d)) (sv : IsSquare ((b^n-2)/d)) : False := by
  have hn' : n ≠ 0 := by omega
  have pa := ha.trans_le (Nat.le_self_pow hn' a)
  have ab := Nat.pow_lt_pow_left hab hn'
  have dp : 0 < d := by rw [gd];exact Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨u,hu⟩ := su
  obtain ⟨v,hv⟩ := sv
  rw [← sq] at hu hv
  have A : a^n-2 = d*u^2 := by
    rw [← hu,Nat.mul_div_cancel' (by rw [gd];exact Nat.gcd_dvd_left _ _)]
  have B : b^n-2 = d*v^2 := by
    rw [← hv,Nat.mul_div_cancel' (by rw [gd];exact Nat.gcd_dvd_right _ _)]
  have up : 0 < u := by
    by_contra! e
    rw [show u=0 by omega] at A
    simp at A
    omega
  have lt : u < v := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (Nat.lt_of_mul_lt_mul_left (show d*u^2 < d*v^2 by omega))
  have cop : u.Coprime v := by
    have hc : ((a^n-2)/d).Coprime ((b^n-2)/d) := by
      rw [gd]
      exact Nat.coprime_div_gcd_div_gcd (gd ▸ dp)
    rw [hu,hv,Nat.coprime_pow_left_iff (by decide : 0 < 2),
      Nat.coprime_pow_right_iff (by decide : 0 < 2)] at hc
    exact hc
  have le : 2*v ≤ d*u := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [A,B] at low
    nlinarith only [low]
  obtain ⟨k,hk⟩ := OMA.R_arxiv_1801_04770_R3.convergent (A:=a^n) (B:=b^n)
    dp up lt cop (by omega) (by omega) le
  have dn : ((v:ℚ)/u).den = u := by
    simpa using Rat.den_div_eq_of_coprime (a:=(v:ℤ)) (b:=(u:ℤ))
      (by exact_mod_cast up) (by simpa using cop.symm)
  have nm : ((v:ℚ)/u).num.natAbs = v := by
    simpa using congrArg Int.natAbs (Rat.num_div_eq_of_coprime (a:=(v:ℤ)) (b:=(u:ℤ))
      (by exact_mod_cast up) (by simpa using cop.symm))
  have hh := test a b n k ha hab hn hmin ho hns
  dsimp only at hh
  rw [← hk,nm,dn,A,B] at hh
  apply hh (Nat.dvd_mul_left _ _) _ (by ring)
  rw [sq,← mul_assoc]
  exact Nat.mul_le_mul_right _ le

theorem exact_reduction : OMA.R_arxiv_1801_04770_R3.H3 ↔ H1 ∧ H2 := by
  refine ⟨fun test => ⟨?_,?_⟩, fun h => main h.1 h.2⟩
  · intro a b n d ha hab hn hmin ho ns _ _ _ gd _ _ low
    exact recover test ha hab hn hmin ho ns gd low
  · intro a b n d l t ha hab hn hmin ho ns _ _ gd _ _ _ _ _ _ _ low
    exact recover test ha hab hn hmin ho ns gd low

end OMA.R_arxiv_1801_04770_R3_H3_R1

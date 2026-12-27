import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1

-- Reduction oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H2.R1 of step oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Finset
open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1
  (double_fermat order_divisibility gcd_complement factors_one power_dvd_exponent)

-- Use the merged parent lemmas from PR #383062. The signed square-root
-- estimates and order projection adapt our arguments in PR #382734.
-- Combining local powers uses the same principle as in PR #383251,
-- but here the exponents for different primes need not agree.

-- The obstruction visible in a prime field. The order of the projected
-- cofactor is now known, and 3 can occur here only for odd multiplicity.
def H1 : Prop :=
  ∀ p q e t Y l : ℕ, p.Prime → 4423 ≤ p → q.Prime → 139912 ≤ q →
    2 ≤ e → t.Prime → t ≠ q → 2*p+1 ≤ Y → 2*p ∣ Y-1 → ¬q ∣ Y →
    let M := 2^p-1
    let Q := q^e
    let G := (t-1).gcd (2^p-2)/2
    let X := 2^((p-1)/2)
    M=t*(Q*Y) → (p-1)^(2^p-2) ≡ 1 [MOD M] → (p-1)^(q-1) ≡ 1 [MOD Q] →
    l.Prime → Odd l → l ≠ p → l ∣ G → p*l^3 < M →
    (l ∣ X-1 ∧ 3*G*l^2 < M ∨ l ∣ X+1 ∧ G*l^2 < M) →
    (l=3 ∧ Odd e ∨ 3 < l ∧ (∃ f : ℕ, 1 < f ∧ f ∣ (p-1)/2 ∧ 2*f ∣ l-1)) →
    1 ≡ Q*Y [MOD l] → ¬orderOf (q:ZMod l) ∣ e →
    1 < orderOf (Q:ZMod l) → orderOf (Q:ZMod l) ∣ l-1 →
    orderOf (Q:ZMod l)=orderOf (Y:ZMod l) →
    (∃ z : ℕ, z.Prime ∧ z ∣ p-1 ∧ l ∣ orderOf (z:ZMod t)) →
    ¬ l ∣ orderOf ((p-1:ℕ):ZMod t)

-- At higher precision both cofactor digits are nonzero, with opposite
-- signs, and both elements have order exactly l. The ordinary case has
-- a shorter exponent, the exceptional one requires a square lift.
def H2 : Prop :=
  ∀ p q e t Y l : ℕ, p.Prime → 4423 ≤ p → q.Prime → 139912 ≤ q →
    2 ≤ e → t.Prime → t ≠ q → 2*p+1 ≤ Y → 2*p ∣ Y-1 → ¬q ∣ Y →
    let M := 2^p-1
    let Q := q^e
    let h := padicValNat l (Q-1)
    let L := l^(h+1)
    let G := (t-1).gcd (2^p-2)/2
    let X := 2^((p-1)/2)
    M=t*(Q*Y) → (p-1)^(2^p-2) ≡ 1 [MOD M] → (p-1)^(q-1) ≡ 1 [MOD Q] →
    l.Prime → Odd l → 0 < h → L ∣ G → (l ≠ p → p*L^3 < M) →
    (L ∣ X-1 ∧ 3*G*L^2 < M ∨ L ∣ X+1 ∧ G*L^2 < M) →
    (∃ v w, Q=1+l^h*v ∧ Y=1+l^h*w ∧ ¬l ∣ v ∧ ¬l ∣ w ∧ l ∣ v+w) →
    orderOf (Q:ZMod L)=l → orderOf (Y:ZMod L)=l →
    (l ∣ q-1 → l^h ∣ (q-1)*e ∧ ¬ L ∣ (q-1)*e) →
    ((∃ a u b, p-1=2^a*u ∧ Odd u ∧ q=2*b*p+1 ∧ l^h ∣ u ∧ l^h ∣ (2*b+1)^e-1 ∧
      (∃ k, p-1=l^h*k ∧ l ∣ 2^k-1) ∧ (u.Prime → 5 ≤ a)) ∨
    (l^2 ∣ 2^(l-1)-1 ∧ (l=1093 ∨ l=3511 ∨ 8195 ≤ l))) →
    (∃ z : ℕ, z.Prime ∧ z ∣ p-1 ∧ L ∣ orderOf (z:ZMod t)) →
    ¬ L ∣ orderOf ((p-1:ℕ):ZMod t)

-- Comparing the square with the product gives a congruence for a+c.
-- If h were too large, equality would follow on the plus-one side,
-- contradicting parity. The other side costs a factor of three.
lemma balanced_slope {X h a c w n : ℕ}
    (hx : Even X) (ha : 0 < a) (hc : 0 < c)
    (eq : X^2 = 1 + h*(a+c) + 2*h^2*(a*c))
    (hw : (X=h*w+1 ∧ n=3) ∨ (X+1=h*w ∧ n=1)) : n*h ≤ 3*(a+c) := by
  by_contra! hh
  have h2 : 2 ≤ h := by rcases hw with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  have hle : X < h*(a+c) := by
    have r : h*(a+c)+1 < h^2*(a^2+c^2) := by
      have i : a+c ≤ a^2+c^2 := by nlinarith
      have l : h+2 ≤ h^2 := by nlinarith
      have j := Nat.mul_le_mul l i
      nlinarith
    by_contra! h'
    have t := Nat.pow_le_pow_left h' 2
    nlinarith
  have wl : w ≤ a+c := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < h)
    omega
  rcases hw with ⟨e,rfl⟩|⟨e,rfl⟩
  · have d : a+c+h*(2*(a*c))=2*w+h*w^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < h)
      rw [e] at eq
      nlinarith
    have z : a+c ≡ 2*w [MOD h] := by
      change (a+c)%h=2*w%h
      simpa only [Nat.add_mul_mod_self_left] using congrArg (· % h) d
    have y : a+c=2*w := by
      rcases lt_trichotomy (a+c) (2*w) with lt|e|gt
      · have := Nat.le_of_dvd (by omega : 0 < 2*w-(a+c)) ((Nat.modEq_iff_dvd' lt.le).mp z)
        omega
      · exact e
      have := Nat.le_of_dvd (by omega : 0 < a+c-2*w) ((Nat.modEq_iff_dvd' gt.le).mp z.symm)
      omega
    rw [y] at eq
    have even2 : 2 ∣ X^2 := dvd_pow (even_iff_two_dvd.mp hx) (by decide)
    rw [show h*(2*w)=2*(h*w) by ring,show 2*h^2*(a*c)=2*(h^2*(a*c)) by ring] at eq
    omega
  · have d : a+c+2*w+h*(2*(a*c))=h*w^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < h)
      have s := congrArg (fun z : ℕ => z^2) e
      nlinarith
    have y : (a+c+2*w)%h = 0 := by
      simpa only [Nat.add_mul_mod_self_left,Nat.mul_mod_right] using congrArg (· % h) d
    have bound : a+c+2*w < h := by omega
    rw [Nat.mod_eq_of_lt bound] at y
    omega

lemma amplified_cube {X H P a c n : ℕ}
    (hx : Even X) (xp : 0 < X) (pp : 0 < P)
    (ha : 0 < a) (hc : 0 < c) (mult : 3 ≤ a*c)
    (eq : 2*X^2=(1+2*(P*H)*a)*(1+2*(P*H)*c)+1)
    (sign : (H ∣ X-1 ∧ n=3) ∨ (H ∣ X+1 ∧ n=1)) :
    n*P*H^3 < (1+2*(P*H)*a)*(1+2*(P*H)*c) := by
  have s : X^2 = 1+H*(P*a+P*c)+2*H^2*(P*a*(P*c)) := by nlinarith
  have h : n*H ≤ 3*(P*a+P*c) := by
    rcases sign with ⟨⟨w,e⟩,rfl⟩|⟨⟨w,e⟩,rfl⟩
    · exact balanced_slope (w:=w) hx (by positivity) (by positivity) s (.inl ⟨by omega,rfl⟩)
    exact balanced_slope (w:=w) hx (by positivity) (by positivity) s (.inr ⟨by omega,rfl⟩)
  have v : 3*(a+c) ≤ 4*(a*c) := by nlinarith
  have b : n*H ≤ 4*P*(a*c) := h.trans (by nlinarith [Nat.mul_le_mul_left P v])
  nlinarith [Nat.mul_le_mul_left (P*H^2) b]

lemma two_residues {k q : ℕ} (hk : Odd k) (hq : q.Prime) (hd : q ∣ 2^k-1) :
    q%8 = 1 ∨ q%8 = 7 := by
  have gt := Nat.one_le_pow k 2 (by decide)
  have hk0 : k ≠ 0 := by have := Nat.odd_iff.mp hk; omega
  have hq2 : q ≠ 2 := by rintro rfl; have := dvd_pow_self 2 hk0; omega
  let _ : Fact q.Prime := ⟨hq⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_sub gt,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at h
  apply (ZMod.exists_sq_eq_two_iff hq2).mp
  obtain ⟨s,rfl⟩ := hk
  refine ⟨2^(s+1), ?_⟩
  rw [← pow_two,← pow_mul,show (s+1)*2 = 2*s+1+1 by omega,pow_succ,h,one_mul]

lemma sign_of_prime_power {p e X : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (xp : 1 ≤ X) (hd : p^e ∣ 2*(X^2-1)) : p^e ∣ X-1 ∨ p^e ∣ X+1 := by
  have cp := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  have d := (cp.pow_left e).dvd_of_dvd_mul_left hd
  rw [show X^2-1=(X+1)*(X-1) by simpa using Nat.sq_sub_sq X 1] at d
  by_cases h : p ∣ X-1
  · have no : ¬p ∣ X+1 := by
      intro y
      have u := Nat.dvd_sub y h
      rw [show X+1-(X-1) = 2 by omega] at u
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp u).resolve_left hp.ne_one)
    exact .inl (((hp.coprime_iff_not_dvd.mpr no).pow_left e).dvd_of_dvd_mul_left d)
  exact .inr (((hp.coprime_iff_not_dvd.mpr h).pow_left e).dvd_of_dvd_mul_right d)

-- Keep the multiplier P in the cubic estimate. One complementary
-- factor is 1 modulo 8, so one of the quotients is a multiple of four.
lemma scaled_limit {j k q r h P n : ℕ} (hj : 0 < j) (hk : k=2*j+1)
    (hq : q.Prime) (hr : 1 < r) (hm : 2^k-1=q*r)
    (ho : Odd (P*h)) (pp : 0 < P) (hd : P*h ∣ (q-1).gcd (r-1))
    (hw : (h ∣ 2^j-1 ∧ n=3) ∨ (h ∣ 2^j+1 ∧ n=1)) :
    n*P*h^3 < 2^k-1 := by
  have kp : 3 ≤ k := by omega
  have h8 : 8 ∣ 2^k := pow_dvd_pow 2 kp
  have h8' : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) kp
  have qd : q ∣ 2^k-1 := ⟨r,hm⟩
  have qr8 : q%8=1 ∧ r%8=7 ∨ q%8=7 ∧ r%8=1 := by
    have u : (q*r)%8=7 := by omega
    rw [Nat.mul_mod] at u
    rcases two_residues ⟨j,hk⟩ hq qd with e|e <;> rw [e] at u <;> omega
  have cp := Nat.coprime_two_left.mpr ho
  obtain ⟨a,ha⟩ := cp.mul_dvd_of_dvd_of_dvd (show 2 ∣ q-1 by omega)
    (hd.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨c,hc⟩ := cp.mul_dvd_of_dvd_of_dvd (show 2 ∣ r-1 by omega)
    (hd.trans (Nat.gcd_dvd_right _ _))
  have ql := hq.one_lt
  have ap : 0 < a := Nat.pos_of_mul_pos_left (by omega : 0 < 2*(P*h)*a)
  have cp' : 0 < c := Nat.pos_of_mul_pos_left (by omega : 0 < 2*(P*h)*c)
  have mult : 3 ≤ a*c := by
    rw [mul_assoc] at ha hc
    rcases qr8 with u|u
    · have x : 4 ∣ a := (cp.pow_left 2).dvd_of_dvd_mul_left (show 4 ∣ P*h*a by omega)
      exact le_trans (by omega : 3 ≤ a) (Nat.le_mul_of_pos_right a cp')
    · have x : 4 ∣ c := (cp.pow_left 2).dvd_of_dvd_mul_left (show 4 ∣ P*h*c by omega)
      exact le_trans (by omega : 3 ≤ c) (Nat.le_mul_of_pos_left c ap)
  have eq : 2*(2^j)^2=2^k := by rw [← pow_mul,mul_comm j, hk,pow_succ',mul_comm]
  have ht : 2^k-1=(1+2*(P*h)*a)*(1+2*(P*h)*c) := by
    rw [hm,show 1+2*(P*h)*a=q by omega,show 1+2*(P*h)*c=r by omega]
  rw [ht]
  exact amplified_cube (even_iff_two_dvd.mpr (dvd_pow_self 2 hj.ne')) (by positivity)
    pp ap cp' mult (by omega) hw

lemma signed_cap {k j t R G L n : ℕ} (jp : 0 < j) (pe : k=2*j+1)
    (ht : t.Prime) (rp : 1 < R) (hm : 2^k-1=t*R)
    (go : Odd G) (gp : 0 < G) (gd : G ∣ (t-1).gcd (R-1)) (lg : L ∣ G)
    (sign : L ∣ 2^j-1 ∧ n=3 ∨ L ∣ 2^j+1 ∧ n=1) :
    n*G*L^2 < 2^k-1 := by
  obtain ⟨P,eq⟩ := lg
  have pp := Nat.pos_of_mul_pos_left (by omega : 0 < L*P)
  rw [mul_comm] at eq
  have v := scaled_limit jp pe ht rp hm (by rwa [←eq] : Odd (P*L)) pp
    (by rwa [←eq]) sign
  rwa [eq,show n*(P*L)*L^2=n*P*L^3 by ring]

-- Use the entire odd part G of the local gcd, even when l=p.
-- If l differs from p we can keep a separate factor p as well.
lemma weighted_bound {p t R l j : ℕ} (hp : p.Prime) (po : Odd p) (pl : 4423 ≤ p)
    (ht : t.Prime) (rp : 1 < R) (hm : 2^p-1=t*R)
    (hl : l.Prime) (ol : Odd l) (lt : l^j ∣ t-1) (lm : l^j ∣ 2^(p-1)-1) :
    let G := (t-1).gcd (2^p-2)/2
    let L := l^j
    let X := 2^((p-1)/2)
    p ∣ G ∧ L ∣ G ∧ Odd G ∧
    (L ∣ X-1 ∧ 3*G*L^2 < 2^p-1 ∨ L ∣ X+1 ∧ G*L^2 < 2^p-1) ∧
    (l ≠ p → p*L^3 < 2^p-1) := by
  intro G L X
  have a := Nat.dvd_gcd (order_divisibility hp po ht (show t ∣ 2^p-1 from ⟨R,hm⟩)).1
    (double_fermat hp po)
  have two : 2 ∣ (t-1).gcd (2^p-2) := (dvd_mul_right 2 p).trans a
  have ge : 2*G=(t-1).gcd (2^p-2) := Nat.mul_div_cancel' two
  have pd : p ∣ G := (Nat.dvd_div_iff_mul_dvd two).mpr a
  have gp : 0 < G := Nat.div_pos (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by
    have := ht.one_lt;omega)) two) (by decide)
  have large : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have ev : 4 ∣ 2^p := pow_dvd_pow 2 hp.two_le
  have gg : 2*G ∣ 2^p-2 := by rw [ge]; exact Nat.gcd_dvd_right _ _
  have go : Odd G := by
    have no : ¬2 ∣ G := by
      intro d
      have v : 4 ∣ 2^p-2 := (Nat.mul_dvd_mul (dvd_refl 2) d).trans gg
      omega
    exact Nat.odd_iff.mpr (by omega)
  have full : G ∣ (t-1).gcd (R-1) := by
    have d : G ∣ (t-1).gcd (2^p-2) := ⟨2,by rw [mul_comm,ge]⟩
    rw [show 2^p-2=2^p-1-1 by omega,
      gcd_complement ht rp (by rwa [pow_one] : 2^p-1=t^1*R)] at d
    exact d
  have dv : 2^p-2=2*(2^(p-1)-1) := by
    rw [Nat.mul_sub,←pow_succ',Nat.sub_add_cancel hp.pos,mul_one]
  have ld : L ∣ G := by
    have d : L ∣ 2*G := by
      rw [ge]
      apply Nat.dvd_gcd lt
      rw [dv]
      exact lm.mul_left 2
    exact ((Nat.coprime_two_right.mpr ol).pow_left j).dvd_of_dvd_mul_left d
  have pe : p=2*((p-1)/2)+1 := by have := Nat.odd_iff.mp po;omega
  have jp : 0 < (p-1)/2 := by omega
  have f : X^2=2^(p-1) := by
    unfold X
    rw [←pow_mul,show (p-1)/2*2=p-1 by omega]
  have alt : L ∣ X-1 ∨ L ∣ X+1 := sign_of_prime_power hl
    (by have := Nat.odd_iff.mp ol;omega) (Nat.one_le_pow _ _ (by decide)) (by rw [f];exact lm.mul_left 2)
  have bound := fun n sign => signed_cap (n:=n) jp pe ht rp hm go gp full ld sign
  have both : (L ∣ X-1 ∧ 3*G*L^2 < 2^p-1 ∨ L ∣ X+1 ∧ G*L^2 < 2^p-1) := by
    rcases alt with m|m
    · exact .inl ⟨m,bound 3 (.inl ⟨m,rfl⟩)⟩
    exact .inr ⟨m,by simpa using bound 1 (.inr ⟨m,rfl⟩)⟩
  refine ⟨pd,ld,go,both,?_⟩
  intro ne
  have lp : p*L ∣ G := (((Nat.coprime_primes hp hl).mpr ne.symm).pow_right j).mul_dvd_of_dvd_of_dvd pd ld
  have b := Nat.mul_le_mul_right (L^2) (Nat.le_of_dvd gp lp)
  rw [show p*L*L^2=p*L^3 by ring] at b
  apply b.trans_lt
  rcases both with ⟨_,small⟩|⟨_,small⟩
  · rw [mul_assoc] at small;omega
  exact small

lemma nondivisor {l z : ℕ} (hl : l.Prime) (zp : 1 < z) (one : l ∣ z-1) :
    ¬ l ∣ z := by
  intro d
  have f := Nat.dvd_sub d one
  rw [show z-(z-1)=1 by omega] at f
  exact hl.not_dvd_one f

lemma first_loss {l j Q : ℕ} (bad : ¬l^j ∣ Q-1) :
    ∃ h, h < j ∧ l^h ∣ Q-1 ∧ ¬ l^(h+1) ∣ Q-1 := by
  induction j with
  | zero => simp at bad
  | succ j ih =>
    by_cases a : l^j ∣ Q-1
    · exact ⟨j,by omega,a,bad⟩
    obtain ⟨h,hl,x,y⟩ := ih a
    exact ⟨h,by omega,x,y⟩

-- Compute the valuation after raising to the common exponent
-- (l-1)*(p-1). The power of two in p-1 contributes nothing.
lemma lift_budget {l j p a u : ℕ} (hl : l.Prime) (ol : Odd l)
    (pl : 1 < p) (pe : p-1=2^a*u) (lm : l^j ∣ 2^(p-1)-1) :
    l^j ∣ (2^(l-1)-1)*u := by
  let _ : Fact l.Prime := ⟨hl⟩
  have ll := hl.one_lt
  have lp := Nat.ModEq.pow_card_sub_one_eq_one hl (Nat.coprime_two_left.mpr ol)
  have big := Nat.one_lt_pow (show l-1 ≠ 0 by omega) (by decide : 1 < 2)
  have div := (Nat.modEq_iff_dvd' big.le).mp lp.symm
  have hi := Nat.one_lt_pow (show p-1 ≠ 0 by omega) big
  have g := padicValNat.pow_sub_pow ol big div (nondivisor hl big div)
    (show p-1 ≠ 0 by omega)
  rw [one_pow] at g
  have x : l^j ∣ (2^(l-1))^(p-1)-1 := by
    rw [←pow_mul,mul_comm,pow_mul]
    apply lm.trans
    have a' := Nat.pow_sub_one_dvd_pow_sub_one (2^(p-1)) (one_dvd (l-1))
    rwa [pow_one] at a'
  have b : l^j ∣ (2^(l-1)-1)*(p-1) := by
    rw [padicValNat_dvd_iff_le (by omega : (2^(l-1))^(p-1)-1 ≠ 0),g] at x
    have nz : 2^(l-1)-1 ≠ 0 := by omega
    have np : p-1 ≠ 0 := by omega
    rwa [padicValNat_dvd_iff_le (mul_ne_zero nz np),padicValNat.mul nz np]
  rw [pe,mul_left_comm] at b
  exact (((Nat.coprime_two_right.mpr ol).pow_left j).pow_right a).dvd_of_dvd_mul_left b

lemma budget_alternative {l h u : ℕ} (hl : l.Prime)
    (budget : l^(h+1) ∣ (2^(l-1)-1)*u) :
    l^h ∣ u ∨ l^2 ∣ 2^(l-1)-1 := by
  by_cases high : l^2 ∣ 2^(l-1)-1
  · exact .inr high
  left
  by_cases a : l ∣ 2^(l-1)-1
  · obtain ⟨v,hv⟩ := a
    rw [sq,hv] at high
    rw [pow_succ',hv,mul_assoc] at budget
    have nv : ¬ l ∣ v := fun h => high (Nat.mul_dvd_mul_left l h)
    exact ((hl.coprime_iff_not_dvd.mpr nv).pow_left h).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left hl.pos budget)
  exact ((hl.coprime_iff_not_dvd.mpr a).pow_left h).dvd_of_dvd_mul_left
    ((pow_dvd_pow l (Nat.le_succ h)).trans budget)

lemma lift_q {l h q e : ℕ} (hl : l.Prime) (ol : Odd l) (qp : 1 < q)
    (ep : 0 < e) (one : l ∣ q-1)
    (low : l^h ∣ q^e-1) (high : ¬l^(h+1) ∣ q^e-1) :
    l^h ∣ (q-1)*e ∧ ¬l^(h+1) ∣ (q-1)*e := by
  let _ : Fact l.Prime := ⟨hl⟩
  have g := padicValNat.pow_sub_pow ol qp one (nondivisor hl qp one) ep.ne'
  rw [one_pow] at g
  have qe := Nat.one_lt_pow ep.ne' qp
  have z : q-1 ≠ 0 := by omega
  have eq (j : ℕ) : l^j ∣ (q-1)*e ↔ l^j ∣ q^e-1 := by
    rw [padicValNat_dvd_iff_le (mul_ne_zero z ep.ne'),padicValNat.mul z ep.ne',
      padicValNat_dvd_iff_le (show q^e-1 ≠ 0 by omega),g]
  exact ⟨(eq _).mpr low, fun h => high ((eq _).mp h)⟩

-- Modulo the first missing power, Q and Y are inverse to one another.
-- The first nonzero digits are opposites once the lower digits agree.
lemma reflected {l h Q Y : ℕ} (hl : l.Prime) (qp : 1 < Q) (yp : 1 < Y)
    (low : l^h ∣ Q-1) (high : ¬l^(h+1) ∣ Q-1)
    (eq : 1 ≡ Q*Y [MOD l^(h+1)]) :
    ∃ v w : ℕ, Q=1+l^h*v ∧ Y=1+l^h*w ∧ ¬l ∣ v ∧ ¬l ∣ w ∧
      l ∣ v+w+l^h*(v*w) ∧ (0 < h → l ∣ v+w) := by
  have yl : l^h ∣ Y-1 := by
    have q := (Nat.modEq_iff_dvd' qp.le).mpr low
    have f := q.mul_right Y
    rw [one_mul] at f
    exact (Nat.modEq_iff_dvd' yp.le).mp
      ((eq.of_dvd (pow_dvd_pow l (Nat.le_succ h))).trans f.symm)
  have yh : ¬l^(h+1) ∣ Y-1 := by
    intro d
    have f := ((Nat.modEq_iff_dvd' yp.le).mpr d).mul_left Q
    rw [mul_one] at f
    exact high ((Nat.modEq_iff_dvd' qp.le).mp (eq.trans f.symm))
  obtain ⟨v,hv⟩ := low
  obtain ⟨w,hw⟩ := yl
  have a : Q=1+l^h*v := by omega
  have b : Y=1+l^h*w := by omega
  have m : 1 ≤ Q*Y := show 0 < Q*Y by positivity
  have d := (Nat.modEq_iff_dvd' m).mp eq
  have fac : Q*Y-1=l^h*(v+w+l^h*(v*w)) := by
    rw [Nat.sub_eq_iff_eq_add m,a,b]
    ring
  rw [fac,pow_succ] at d
  have c := Nat.dvd_of_mul_dvd_mul_left (pow_pos hl.pos h) d
  refine ⟨v,w,a,b,?_,?_,c,?_⟩
  · rw [pow_succ,hv] at high
    exact fun z => high (Nat.mul_dvd_mul_left _ z)
  · rw [pow_succ,hw] at yh
    exact fun z => yh (Nat.mul_dvd_mul_left _ z)
  intro hp
  exact (Nat.dvd_add_left ((dvd_pow_self l hp.ne').mul_right (v*w))).mp c

lemma exact_order {Q l h : ℕ} (hl : l.Prime) (ol : Odd l) (qp : 1 < Q)
    (hp : 0 < h) (low : l^h ∣ Q-1) (high : ¬ l^(h+1) ∣ Q-1) :
    orderOf (Q:ZMod (l^(h+1)))=l := by
  let _ : Fact l.Prime := ⟨hl⟩
  have one := (dvd_pow_self l hp.ne').trans low
  have z : l^(h+1) ∣ Q^l-1 := by
    have big := Nat.one_lt_pow hl.ne_zero qp
    have eq := padicValNat.pow_sub_pow ol qp one (nondivisor hl qp one) hl.ne_zero
    rw [one_pow] at eq
    rw [padicValNat_dvd_iff_le (by omega : Q-1 ≠ 0)] at low
    rw [padicValNat_dvd_iff_le (by omega : Q^l-1 ≠ 0),eq,padicValNat.self hl.one_lt]
    omega
  apply orderOf_eq_prime
  · rw [←Nat.cast_pow,←Nat.cast_one (R:=ZMod (l^(h+1))),ZMod.natCast_eq_natCast_iff]
    exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (show 0 < Q by omega))).mpr z).symm
  rw [ne_eq,←Nat.cast_one (R:=ZMod (l^(h+1))),ZMod.natCast_eq_natCast_iff]
  exact fun e => high ((Nat.modEq_iff_dvd' qp.le).mp e.symm)

lemma projected_pair {Q Y L : ℕ} (_qp : 1 < Q) (_yp : 1 < Y)
    (eq : 1 ≡ Q*Y [MOD L]) :
    (∀ n : ℕ, Q^n ≡ 1 [MOD L] ↔ Y^n ≡ 1 [MOD L]) ∧
      orderOf (Q:ZMod L)=orderOf (Y:ZMod L) := by
  have f (n : ℕ) : Q^n ≡ 1 [MOD L] ↔ Y^n ≡ 1 [MOD L] := by
    have a := eq.pow n
    rw [one_pow,mul_pow] at a
    constructor
    · intro h
      have b := a.trans (h.mul_right (Y^n))
      rw [one_mul] at b
      exact b.symm
    intro h
    have b := a.trans (h.mul_left (Q^n))
    rw [mul_one] at b
    exact b.symm
  have g (n : ℕ) : orderOf (Q:ZMod L) ∣ n ↔ orderOf (Y:ZMod L) ∣ n := by
    rw [orderOf_dvd_iff_pow_eq_one,orderOf_dvd_iff_pow_eq_one,←Nat.cast_pow,
      ←Nat.cast_pow,←Nat.cast_one (R:=ZMod L),ZMod.natCast_eq_natCast_iff,
      ZMod.natCast_eq_natCast_iff]
    exact f n
  exact ⟨f,Nat.dvd_antisymm ((g _).mpr (dvd_refl _)) ((g _).mp (dvd_refl _))⟩

lemma base_loss {q e l : ℕ} (hl : l.Prime) (ep : 0 < e) (qp : 1 < q)
    (bad : ¬ l ∣ q^e-1) {y : ℕ} (yp : 1 < y) (eq : 1 ≡ q^e*y [MOD l]) :
    1 < orderOf ((q^e:ℕ):ZMod l) ∧ orderOf ((q^e:ℕ):ZMod l) ∣ l-1 ∧
      orderOf ((q^e:ℕ):ZMod l)=orderOf (y:ZMod l) ∧ ¬ orderOf (q:ZMod l) ∣ e ∧
      (l=3 → Odd e) := by
  let _ : Fact l.Prime := ⟨hl⟩
  have hx := Nat.one_lt_pow ep.ne' qp
  have u : ((q^e:ℕ):ZMod l)*(y:ZMod l)=1 := by
    rw [←Nat.cast_mul,←Nat.cast_one (R:=ZMod l),ZMod.natCast_eq_natCast_iff]
    exact eq.symm
  have nz := left_ne_zero_of_mul_eq_one u
  have ne : ((q^e:ℕ):ZMod l) ≠ 1 := by
    rw [ne_eq,←Nat.cast_one (R:=ZMod l),ZMod.natCast_eq_natCast_iff]
    exact fun h => bad ((Nat.modEq_iff_dvd' hx.le).mp h.symm)
  have d := ZMod.orderOf_dvd_card_sub_one nz
  have pos := Nat.pos_of_dvd_of_pos d (by have := hl.one_lt; omega)
  have nt : ¬ orderOf (q:ZMod l) ∣ e := by
    rw [orderOf_dvd_iff_pow_eq_one,←Nat.cast_pow]
    exact ne
  refine ⟨?_,d,(projected_pair hx yp eq).2,nt,?_⟩
  · have no := mt orderOf_eq_one_iff.mp ne
    omega
  intro le
  have nn : (q:ZMod l) ≠ 0 := by
    intro h
    rw [Nat.cast_pow,h,zero_pow ep.ne'] at nz
    exact nz rfl
  have b := ZMod.orderOf_dvd_card_sub_one nn
  have t : ¬2 ∣ e := fun k => nt (b.trans (by rwa [le]))
  exact Nat.odd_iff.mpr (by omega)

lemma prime_lcm {l j a b : ℕ} (hl : l.Prime)
    (h : l^j ∣ a.lcm b) : l^j ∣ a ∨ l^j ∣ b := by
  by_cases p : a=0
  · simp [p]
  by_cases q : b=0
  · simp [q]
  rw [hl.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero p q),Nat.factorization_lcm p q,
    Finsupp.sup_apply] at h
  rw [hl.pow_dvd_iff_le_factorization p,hl.pow_dvd_iff_le_factorization q]
  exact le_max_iff.mp h

-- Some prime divisor of the odd part already supplies the entire
-- prime power, since the order of a product divides the lcm.
lemma supported {l j u t : ℕ} (hl : l.Prime) (jp : 0 < j)
    (up : 0 < u) (ord : l^j ∣ orderOf (u:ZMod t)) :
    ∃ z : ℕ, z.Prime ∧ z ∣ u ∧ l^j ∣ orderOf (z:ZMod t) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    have ne : u ≠ 1 := by
      intro one
      rw [one, Nat.cast_one, orderOf_one] at ord
      exact hl.not_dvd_one ((dvd_pow_self l jp.ne').trans ord)
    obtain ⟨x,hx,dx⟩ := Nat.exists_prime_and_dvd ne
    obtain ⟨y,eq⟩ := dx
    have yp := Nat.pos_of_mul_pos_left (by omega : 0 < x*y)
    have sm : y < u := by nlinarith [hx.one_lt]
    rw [eq,Nat.cast_mul] at ord
    have comm : Commute (x:ZMod t) (y:ZMod t) := mul_comm _ _
    rcases prime_lcm hl (ord.trans comm.orderOf_mul_dvd_lcm) with a|b
    · exact ⟨x,hx,⟨y,eq⟩,a⟩
    obtain ⟨z,hz,dy,o⟩ := ih y sm yp b
    exact ⟨z,hz,dy.trans ⟨x,eq.trans (mul_comm _ _)⟩,o⟩

-- Cancel every indicated copy of l from the exponent of 2 modulo l.
lemma small_index {l h p k : ℕ} (hl : l.Prime) (ol : Odd l)
    (eq : p-1=l^h*k) (lm : l ∣ 2^(p-1)-1) : l ∣ 2^k-1 := by
  let _ : Fact l.Prime := ⟨hl⟩
  have two : (2:ZMod l) ≠ 0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using z)
    have le := Nat.le_of_dvd (by decide) d
    have := Nat.odd_iff.mp ol
    have := hl.two_le
    omega
  have od := ZMod.orderOf_dvd_card_sub_one two
  have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr lm
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)),Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at h1
  have om := orderOf_dvd_iff_pow_eq_one.mpr h1
  rw [eq] at om
  have co : (l-1).Coprime l := (hl.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (show 0<l-1 by have := hl.one_lt; omega) h
    have := hl.one_lt
    omega)).symm
  have cp := (co.of_dvd_left od).pow_right h
  have ok := cp.dvd_of_dvd_mul_left om
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)),
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_eq_zero]
  exact orderOf_dvd_iff_pow_eq_one.mp ok

lemma odd_part {p q b a u e l h : ℕ} (pl : 4423 ≤ p) (pe : p-1=2^a*u)
    (qb : q=2*b*p+1) (hl : l.Prime) (ol : Odd l) (hp : 0 < h)
    (lm : l ∣ 2^(p-1)-1) (low : l^h ∣ q^e-1) (qp : 1 < q)
    (du : l^h ∣ u) :
    l^h ∣ (2*b+1)^e-1 ∧ (∃ k, p-1=l^h*k ∧ l ∣ 2^k-1) ∧
    (u.Prime → 5 ≤ a) := by
  have pd : l^h ∣ p-1 := by rw [pe];exact du.mul_left _
  have v := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr pd
  have z := ((v.mul_left (2*b)).add_right 1).pow e
  rw [mul_one,←qb] at z
  have m : l^h ∣ (2*b+1)^e-1 := by
    refine (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < 2*b+1))).mp ?_
    exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < q))).mpr low).trans z.symm
  obtain ⟨k,eq⟩ := pd
  refine ⟨m,⟨k,eq,small_index hl ol eq lm⟩,?_⟩
  intro prime
  have lu := (Nat.prime_dvd_prime_iff_eq hl prime).mp ((dvd_pow_self l hp.ne').trans du)
  have div := small_index (h:=1) (p:=p) (k:=2^a) hl ol (by rw [pow_one,lu,pe,mul_comm]) lm
  rw [lu] at div
  by_contra! sm
  by_cases four : a=4
  · rw [four] at div pe
    change u ∣ 255*257 at div
    have bound : u ≤ 257 := by
      rcases prime.dvd_mul.mp div with y|y
      · exact (Nat.le_of_dvd (by decide) y).trans (by decide)
      exact Nat.le_of_dvd (by decide) y
    norm_num at pe
    omega
  have n : 2^a ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a ≤ 3)
  have bnd : 2^(2^a) ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) n
  have big := Nat.one_lt_pow (by positivity : 2^a ≠ 0) (by decide : 1 < 2)
  have x := Nat.le_of_dvd (by omega : 0 < 2^(2^a)-1) div
  have y := Nat.mul_le_mul n (by omega : u ≤ 255)
  omega

set_option maxRecDepth 4096 in
lemma lift_screen : ∀ i j : Fin 64,
    let l := 3+2*(i.val+64*j.val)
    l^2 ∣ 2^(l-1)-1 → l=1093 ∨ l=3511 := by
  decide +kernel

lemma exceptional_prime {l : ℕ} (hl : l.Prime) (ol : Odd l) (high : l^2 ∣ 2^(l-1)-1) :
    l=1093 ∨ l=3511 ∨ 8195 ≤ l := by
  by_cases big : 8195 ≤ l
  · exact .inr (.inr big)
  have := hl.two_le
  have := Nat.odd_iff.mp ol
  let k := (l-3)/2
  have n : k < 4096 := by unfold k;omega
  have z := lift_screen ⟨k%64,by omega⟩ ⟨k/64,by omega⟩
  have e : 3+2*(k%64+64*(k/64))=l := by unfold k;omega
  simp only [e] at z
  exact (z high).imp_right Or.inl

lemma lift_conditions {p q b a u e l h : ℕ} (pl : 4423 ≤ p) (pe : p-1=2^a*u)
    (qb : q=2*b*p+1) (hl : l.Prime) (ol : Odd l) (hp : 0 < h)
    (lm : l^(h+1) ∣ 2^(p-1)-1) (low : l^h ∣ q^e-1) (qp : 1 < q) :
    (l^h ∣ u ∧ l^h ∣ (2*b+1)^e-1 ∧ (∃ k, p-1=l^h*k ∧ l ∣ 2^k-1) ∧
      (u.Prime → 5 ≤ a)) ∨
    (l^2 ∣ 2^(l-1)-1 ∧ (l=1093 ∨ l=3511 ∨ 8195 ≤ l)) := by
  have budget := lift_budget hl ol (by omega : 1 < p) pe lm
  rcases budget_alternative (h:=h) hl budget with du|high
  · have lm' := (dvd_pow_self l (by omega : h+1 ≠ 0)).trans lm
    exact .inl ⟨du,odd_part pl pe qb hl ol hp lm' low qp du⟩
  exact .inr ⟨high,exceptional_prime hl ol high⟩

lemma projected_order {j l : ℕ} (jp : 0 < j) (pl : l.Prime) (ll : 3 < l)
    (dvd : l ∣ 4^j-1) : ∃ f : ℕ, 1 < f ∧ f ∣ j ∧ 2*f ∣ l-1 := by
  let _ : Fact l.Prime := ⟨pl⟩
  let f := orderOf (4:ZMod l)
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 4)), Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at eq
  have fd : f ∣ j := orderOf_dvd_iff_pow_eq_one.mpr eq
  have fl : 1 < f := by
    have fp := Nat.pos_of_dvd_of_pos fd jp
    by_contra! e
    have o := orderOf_eq_one_iff.mp (show orderOf (4:ZMod l)=1 by change f=1; omega)
    have s : l ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination o)
    exact ll.not_ge (Nat.le_of_dvd (by decide) s)
  have kn : (2:ZMod l) ≠ 0 := by
    intro c
    have t := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using c)
    have := Nat.le_of_dvd (by decide) t
    omega
  obtain ⟨a,ha⟩ := pl.odd_of_ne_two (by omega)
  have e := ZMod.orderOf_dvd_card_sub_one kn
  rw [show l-1=2*a by omega,orderOf_dvd_iff_pow_eq_one,pow_mul] at e
  have fa : f ∣ a := orderOf_dvd_iff_pow_eq_one.mpr (by norm_num at e; exact e)
  refine ⟨f,fl,fd,?_⟩
  rw [show l-1=2*a by omega]
  exact Nat.mul_dvd_mul_left 2 fa

lemma small_data {p q e l : ℕ} (hp : p.Prime) (po : Odd p) (hl : l.Prime) (ol : Odd l)
    (hq : q.Prime) (ep : 0 < e) (qd : q^e ∣ 2^p-1) (lm : l ∣ 2^(p-1)-1)
    (bad : ¬l ∣ q^e-1) (odd : l=3 → Odd e) :
    l ≠ p ∧ (l=3 ∧ Odd e ∨ 3 < l ∧ (∃ f : ℕ, 1 < f ∧ f ∣ (p-1)/2 ∧ 2*f ∣ l-1)) := by
  have qp := (order_divisibility hp po hq ((dvd_pow_self q ep.ne').trans qd)).1
  have d := Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd e)
  rw [pow_one] at d
  have pd := (dvd_mul_left p 2).trans (qp.trans d)
  refine ⟨fun e => bad (e.symm ▸ pd),?_⟩
  by_cases sm : l=3
  · exact .inl ⟨sm,odd sm⟩
  have ll : 3 < l := by have := hl.two_le;have := Nat.odd_iff.mp ol;omega
  have hn := Nat.odd_iff.mp po
  have pl := hp.two_le
  refine .inr ⟨ll,projected_order (by omega : 0 < (p-1)/2) hl ll ?_⟩
  rwa [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*((p-1)/2)=p-1 by omega]

lemma raised_one {p m u h N : ℕ} (mM : m ∣ 2^p-1)
    (hu : ∃ i < p, (u:ZMod m)^h=2^i ∨ (u:ZMod m)^h= -(2^i))
    (hd : 2*p*h ∣ N) : u^N ≡ 1 [MOD m] := by
  have t := (ZMod.natCast_eq_zero_iff _ _).mpr mM
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)),Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at t
  obtain ⟨i,_,z⟩ := hu
  obtain ⟨k,rfl⟩ := hd
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,
      show 2*p*h=h*2*p by ring,pow_mul,pow_mul,pow_mul]
  have hh : ((u:ZMod m)^h)^2=(2^i)^2 := by rcases z with z|z <;> rw [z]; ring
  rw [hh,←pow_mul (2:ZMod m) i 2,←pow_mul (2:ZMod m) (i*2) p,show i*2*p=p*(i*2) by ring,pow_mul,t,one_pow,one_pow]

lemma collected {p u m t f : ℕ}
    (hp : p.Prime) (po : Odd p) (up : 0 < u)
    (ht : t.Prime) (fp : 0 < f) (h : m=t^f) (md : m ∣ 2^p-1)
    (hu : let g := (t-1).gcd (2^p-2)
          ∃ i < p, (u:ZMod m)^(g/(2*p))=2^i ∨ (u:ZMod m)^(g/(2*p))= -(2^i)) :
    m ∣ u^(2^p-2)-1 := by
  have tm := (dvd_pow_self t fp.ne').trans (h ▸ md : t^f ∣ 2^p-1)
  have fg := Nat.dvd_gcd (order_divisibility hp po ht tm).1 (double_fermat hp po)
  have z := raised_one md hu (N:=2^p-2)
    (by rw [Nat.mul_div_cancel' fg];exact Nat.gcd_dvd_right _ _)
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ up)).mp z.symm

-- Raise each local signed residue to a common exponent, then join
-- the full prime powers of the complementary factor.
lemma combine_powers {p u q e r : ℕ}
    (hp : p.Prime) (po : Odd p) (hq : q.Prime) (up : 0 < u)
    (ep : 0 < e) (hm : 2^p-1=q^e*r) (nd : ¬ q ∣ r)
    (hu : let g := (q-1).gcd (2^p-2)
          ∃ i < p, (u:ZMod (q^e))^(g/(2*p))=2^i ∨ (u:ZMod (q^e))^(g/(2*p))= -(2^i))
    (hr : ∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ r →
      let d := (t-1).gcd (2^p-2)/(2*p)
      ∃ i < p, (u:ZMod (t^f))^d=2^i ∨ (u:ZMod (t^f))^d= -(2^i)) :
    u^(2^p-2) ≡ 1 [MOD 2^p-1] := by
  have a := collected hp po up hq ep rfl (show q^e ∣ 2^p-1 from ⟨r,hm⟩) hu
  have b : r ∣ u^(2^p-2)-1 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro t f ht tf
    by_cases z : f=0
    · simp [z]
    have rm : r ∣ 2^p-1 := ⟨q^e,hm.trans (mul_comm _ _)⟩
    exact collected hp po up ht (by omega : 0 < f) rfl (tf.trans rm) (hr t f ht (by omega) tf)
  exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ up)).mpr (by
    rw [hm]
    exact ((hq.coprime_iff_not_dvd.mpr nd).pow_left e).mul_dvd_of_dvd_of_dvd a b)).symm

-- Restoring the power of two introduces an order dividing p.
-- This cannot supply the missing power, because p divides q^e-1.
lemma exchange_base {p t q a u e l j : ℕ}
    (hp : p.Prime) (po : Odd p)
    (hq : q.Prime) (ep : 0 < e) (qd : q^e ∣ 2^p-1) (td : t ∣ 2^p-1)
    (pe : p-1=2^a*u) (hl : l.Prime)
    (ord : l^j ∣ orderOf (u:ZMod t)) (bad : ¬ l^j ∣ q^e-1)
    (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1]) :
    (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1] ∧ (p-1)^(q-1) ≡ 1 [MOD q^e] ∧
    l^j ∣ orderOf ((p-1:ℕ):ZMod t) := by
  have two : 2^p ≡ 1 [MOD 2^p-1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr (dvd_refl _)).symm
  have pd : p ∣ 2^p-2 := (dvd_mul_left p 2).trans (double_fermat hp po)
  have qp : p ∣ q-1 := (dvd_mul_left p 2).trans
    (order_divisibility hp po hq ((dvd_pow_self q ep.ne').trans qd)).1
  have dq : p ∣ q^e-1 := by
    have x := Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd e)
    rw [pow_one] at x
    exact qp.trans x
  have z : (2^a)^(2^p-2) ≡ 1 [MOD 2^p-1] := by
    obtain ⟨k,eq⟩ := pd
    rw [eq,pow_mul,←pow_mul _ a p,mul_comm a,pow_mul _ p a]
    simpa only [one_pow] using (two.pow a).pow k
  have all : (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1] := by
    rw [pe,mul_pow]
    simpa only [mul_one] using z.mul hu
  have big : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have lift := power_dvd_exponent hq (by omega : 1 < 2^p-1) ep qd
    (x:=p-1) (by rwa [show 2^p-1-1=2^p-2 by omega])
  have sub : (p-1)^(q-1) ≡ 1 [MOD q^e] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
    exact orderOf_dvd_iff_pow_eq_one.mp (lift.trans (Nat.gcd_dvd_left _ _))
  refine ⟨all,sub,?_⟩
  let D := orderOf ((p-1:ℕ):ZMod t)
  let n := p.lcm D
  have a1 : ((p-1:ℕ):ZMod t)^n=1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
  have a2 := two.of_dvd td
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at a2
  have b : ((2:ZMod t)^a)^n=1 := by
    obtain ⟨k,hk⟩ := (Nat.dvd_lcm_left p D)
    unfold n
    rw [hk,pow_mul,←pow_mul _ a p,mul_comm a,pow_mul _ p a,a2,one_pow,one_pow]
  rw [pe,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,b,one_mul] at a1
  exact (prime_lcm hl (ord.trans (orderOf_dvd_iff_pow_eq_one.mpr a1))).resolve_left
    (fun h => bad (h.trans dq))

-- Remove t just once. The different prime s guarantees that Y>1.
lemma complement_data {p q e r t s : ℕ}
    (hp : p.Prime) (po : Odd p) (rp : 1 < r) (hm : 2^p-1=q^e*r) (nd : ¬ q ∣ r)
    (mt : t ∈ r.primeFactors) (ms : s ∈ r.primeFactors) (st : s ≠ t) :
    ∃ Y : ℕ, 2*p+1 ≤ Y ∧ 2*p ∣ Y-1 ∧ ¬ q ∣ Y ∧ 2^p-1=t*(q^e*Y) := by
  have ht := Nat.prime_of_mem_primeFactors mt
  have hs := Nat.prime_of_mem_primeFactors ms
  obtain ⟨Y,eq⟩ := Nat.dvd_of_mem_primeFactors mt
  have sy := Nat.dvd_of_mem_primeFactors ms
  rw [eq] at sy nd
  have dy := (hs.dvd_mul.mp sy).resolve_left (fun x => st ((Nat.prime_dvd_prime_iff_eq hs ht).mp x))
  have yp := Nat.pos_of_mul_pos_left (by omega : 0 < t*Y)
  have rep : 2^p-1=t*(q^e*Y) := by rw [hm,eq];ring
  have yd : Y ∣ 2^p-1 := by rw [rep];exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have all (x : ℕ) (hx : x.Prime) (xd : x ∣ Y) : x ≡ 1 [MOD 2*p] :=
    ((Nat.modEq_iff_dvd' hx.pos).mpr (order_divisibility hp po hx (xd.trans yd)).1).symm
  have py := (Nat.modEq_iff_dvd' yp).mp (factors_one yp all).symm
  have yl := hs.one_lt.trans_le (Nat.le_of_dvd yp dy)
  have le := Nat.le_of_dvd (by omega : 0 < Y-1) py
  exact ⟨Y,by omega,py,fun d => nd (dvd_mul_of_dvd_right d t),rep⟩

lemma inverse_data {p t Q Y L : ℕ} (pp : 1 < p) (tp : 1 < t)
    (hm : 2^p-1=t*(Q*Y)) (lt : L ∣ t-1) (lm : L ∣ 2^(p-1)-1) :
    1 ≡ Q*Y [MOD L] := by
  have large : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) pp
  have d : L ∣ 2^p-1-1 := by
    rw [show 2^p-1-1=2*(2^(p-1)-1) by
      rw [Nat.mul_sub,←pow_succ',Nat.sub_add_cancel pp.le,mul_one];omega]
    exact lm.mul_left _
  have x := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2^p-1)).mpr d
  have y := ((Nat.modEq_iff_dvd' tp.le).mpr lt).mul_right (Q*Y)
  rw [one_mul,←hm] at y
  exact x.trans y.symm

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro simple lifted p q a u b e r hp pl hq ql _ap uo ul pe _bp qb _res el hm nd rl g _c _eq _ne hu _bound hr missing
  obtain ⟨t,mt,l,j,s,hl,ol,_jp,ord,lt,lm,bad,ms,_ls,st,tq,_sq⟩ := missing
  have po := hp.odd_of_ne_two (by omega)
  have ep : 0 < e := by omega
  have up : 0 < u := by omega
  have ht := Nat.prime_of_mem_primeFactors mt
  obtain ⟨Y,yl,py,ny,fact⟩ := complement_data hp po (by omega : 1 < r) hm nd mt ms st
  have yp : 1 < Y := by omega
  have qp := Nat.one_lt_pow ep.ne' hq.one_lt
  have rp : 1 < q^e*Y := qp.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have qd : q^e ∣ 2^p-1 := ⟨r,hm⟩
  have td : t ∣ 2^p-1 := ⟨_,fact⟩
  have common := combine_powers hp po hq up ep hm nd hu hr
  obtain ⟨h,hj,low,high⟩ := first_loss bad
  have dvd := pow_dvd_pow l (show h+1 ≤ j by omega)
  have left := dvd.trans lt
  have right := dvd.trans lm
  have part := supported hl (by omega : 0 < h+1) up (dvd.trans ord)
  obtain ⟨global,localQ,obstruction⟩ := exchange_base hp po hq ep qd td pe hl
    (dvd.trans ord) high common
  have inv := inverse_data hp.one_lt ht.one_lt fact left right
  obtain ⟨_,lg,_,signed,cube⟩ := weighted_bound hp po pl ht rp fact hl ol left right
  by_cases small : h=0
  · subst h
    simp only [zero_add,pow_one] at high right inv lg signed cube obstruction part
    obtain ⟨big,div,equal,no,odd⟩ := base_loss hl ep hq.one_lt high yp inv
    obtain ⟨ne,projection⟩ := small_data hp po hl ol hq ep qd right high odd
    obtain ⟨z,hz,dz,support⟩ := part
    have zp : z ∣ p-1 := by rw [pe];exact dz.mul_left _
    exact simple p q e t Y l hp pl hq ql el ht tq yl py ny fact global localQ hl ol ne lg
      (cube ne) signed projection inv no big div equal ⟨z,hz,zp,support⟩ obstruction
  have hs : 0 < h := by omega
  obtain ⟨v,w,rv,rw,nv,nw,_,sum⟩ := reflected hl qp yp low high inv
  have xo := exact_order hl ol qp hs low high
  have yo := (projected_pair qp yp inv).2.symm.trans xo
  have val := fun one => lift_q hl ol hq.one_lt ep one low high
  have cases' := lift_conditions pl pe qb hl ol hs right low hq.one_lt
  let _ : Fact l.Prime := ⟨hl⟩
  have hv : padicValNat l (q^e-1)=h := by
    have nz : q^e-1 ≠ 0 := by omega
    rw [padicValNat_dvd_iff_le nz] at low high
    omega
  obtain ⟨z,hz,dz,support⟩ := part
  have zp : z ∣ p-1 := by rw [pe]; exact dz.mul_left _
  have final := lifted p q e t Y l hp pl hq ql el ht tq yl py ny fact global localQ hl ol
  rw [hv] at final
  exact final hs lg cube signed ⟨v,w,rv,rw,nv,nw,sum hs⟩ xo yo val
    (cases'.imp_left (fun f => ⟨a,u,b,pe,uo,qb,f⟩)) ⟨z,hz,zp,support⟩ obstruction

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H2_R1

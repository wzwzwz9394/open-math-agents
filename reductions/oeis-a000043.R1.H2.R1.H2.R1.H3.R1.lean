import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1

-- Reduction oeis-a000043.R1.H2.R1.H2.R1.H3.R1 of step oeis-a000043.R1.H2.R1.H2.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1

open Finset

-- The orbit, projection and signed collision lemmas adapt our previous work
-- in open-math-agents PRs #382596, #382734 and #382905. The proofs are included here.

-- After removing the entire q-part there is a common exponent 2*p*d
-- for the remaining factors. The shorter signed powers and the lower
-- bounds on the number of distinct primes are part of the obstruction.
def H1 : Prop :=
  ∀ p q a u b e r : ℕ, p.Prime → 4423 ≤ p → q.Prime → 139912 ≤ q →
    1 ≤ a → Odd u → 3 ≤ u → p-1=2^a*u → 0 < b → q=2*b*p+1 →
    (q%8=1 ∨ q%8=7) → 2 ≤ e → 2^p-1=q^e*r → ¬ q ∣ r → 350*p+1 < r →
    let g := (q-1).gcd (2^p-2)
    let c := 2*b+1
    (c^g ≡ b^g+q*g*c^(g-1) [MOD q^2]) → ¬ c^g ≡ b^g [MOD q^2] →
    (∃ i < p, (u:ZMod (q^e))^(g/(2*p))=2^i ∨ (u:ZMod (q^e))^(g/(2*p))= -(2^i)) →
    (∀ s : ℕ, q^e < 2^(p/(s+1)+1)*u^(g/(2*p)*s)) →
    ∀ d : ℕ, 0 < d → 2*p*d ∣ q^e-1 → 2*p*d ∣ r-1 →
    (∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ r →
      ∃ i < p, (u:ZMod (t^f))^d=2^i ∨ (u:ZMod (t^f))^d= -(2^i)) →
    (∀ s : ℕ, r ≤ (2^(p/(s+1)+1)*u^(d*s))^r.primeFactors.card) →
    (e=2 → ∀ k l : ℕ, l.Prime → (k=2 ∨ k=4 ∨ k=6) → p=k*l+1 → k*b < 4*l →
      d ≤ 2^k-1 ∧ (k=2 → 6 ≤ r.primeFactors.card) ∧
      (k=4 → 3 ≤ r.primeFactors.card) ∧ 2 ≤ r.primeFactors.card) → False

-- If the orders do not all divide q^e-1 there must be two further
-- distinct primes. An odd prime power separates their predecessors.
def H2 : Prop :=
  ∀ p q a u b e r : ℕ, p.Prime → 4423 ≤ p → q.Prime → 139912 ≤ q →
    1 ≤ a → Odd u → 3 ≤ u → p-1=2^a*u → 0 < b → q=2*b*p+1 →
    (q%8=1 ∨ q%8=7) → 2 ≤ e → 2^p-1=q^e*r → ¬ q ∣ r → 350*p+1 < r →
    let g := (q-1).gcd (2^p-2)
    let c := 2*b+1
    (c^g ≡ b^g+q*g*c^(g-1) [MOD q^2]) → ¬ c^g ≡ b^g [MOD q^2] →
    (∃ i < p, (u:ZMod (q^e))^(g/(2*p))=2^i ∨ (u:ZMod (q^e))^(g/(2*p))= -(2^i)) →
    (∀ s : ℕ, q^e < 2^(p/(s+1)+1)*u^(g/(2*p)*s)) →
    (∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ r →
      let d := (t-1).gcd (2^p-2)/(2*p)
      ∃ i < p, (u:ZMod (t^f))^d=2^i ∨ (u:ZMod (t^f))^d= -(2^i)) →
    (∃ t ∈ r.primeFactors, ∃ l j s : ℕ, l.Prime ∧ Odd l ∧ 0 < j ∧
      l^j ∣ orderOf (u:ZMod t) ∧ l^j ∣ t-1 ∧ l^j ∣ 2^(p-1)-1 ∧
      ¬l^j ∣ q^e-1 ∧ s ∈ r.primeFactors ∧ ¬l^j ∣ s-1 ∧ s ≠ t ∧ t ≠ q ∧ s ≠ q) → False

-- The order modulo the full prime power divides M-1, hence is coprime
-- to q. Euler removes the entire q-part of the totient.
lemma power_dvd_exponent {M q x e : ℕ} (hq : q.Prime) (hi : 1 < M) (ep : 0 < e)
    (qe : q^e ∣ M) (hx : x^(M-1) ≡ 1 [MOD M]) :
    orderOf (x:ZMod (q^e)) ∣ (q-1).gcd (M-1) := by
  have qm := (dvd_pow_self q ep.ne').trans qe
  have nd : ¬q ∣ x := by
    intro h
    have z := hx.of_dvd qm
    have u := (Nat.modEq_zero_iff_dvd.mpr h).pow (M-1)
    rw [zero_pow (by omega : M-1 ≠ 0)] at u
    exact hq.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (z.symm.trans u))
  have a := hx.of_dvd qe
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at a
  have m := orderOf_dvd_iff_pow_eq_one.mpr a
  have div := Nat.ModEq.pow_totient (((hq.coprime_iff_not_dvd.mpr nd).symm).pow_right e)
  rw [Nat.totient_prime_pow hq ep,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at div
  have cm : (M-1).Coprime M := (Nat.coprime_self_sub_left hi.le).mpr (Nat.coprime_one_left _)
  have cop := (cm.of_dvd_left m).of_dvd_right qm
  exact Nat.dvd_gcd ((cop.pow_right _).dvd_of_dvd_mul_left
    (orderOf_dvd_iff_pow_eq_one.mpr div)) m

lemma scalar_power {M q x e : ℕ} (hq : q.Prime) (hi : 1 < M) (ep : 0 < e)
    (qe : q^e ∣ M) (hx : x^(M-1) ≡ 1 [MOD M]) :
    (x : ZMod (q^e))^(q-1)=1 :=
  orderOf_dvd_iff_pow_eq_one.mp
    ((power_dvd_exponent hq hi ep qe hx).trans (Nat.gcd_dvd_left _ _))

lemma first_order {R : Type*} [CommRing R] (x z : R) (z2 : z^2=0) (n : ℕ) :
    (x+z)^(n+1)=x^(n+1)+(n+1:R)*z*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x+z),ih,pow_succ x (n+1),pow_succ x,Nat.cast_succ]
    linear_combination (n+1:R)*x^n*z2

-- Raising both sides to the q-th power gains one level of precision.
lemma raise_level {q x y n : ℕ} (hn : 0 < n)
    (h : x ≡ y [MOD q^n]) : x^q ≡ y^q [MOD q^(n+1)] := by
  let R := ZMod (q^(n+1))
  let z : R := (x:R)-y
  have zero : (q:R)*(q:R)^n=0 := by
    rw [←pow_succ',←Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  have hdiv : (q:R)^n ∣ z := by
    change (q:ZMod (q^(n+1)))^n ∣ (x:ZMod (q^(n+1)))-y
    have w := Nat.modEq_iff_dvd.mp h.symm
    obtain ⟨c,hc⟩ := w
    refine ⟨c,?_⟩
    have zc := congrArg (fun t : ℤ => (t : ZMod (q^(n+1)))) hc
    simpa using zc
  have qz : (q:R)*z=0 := by
    obtain ⟨c,hc⟩ := hdiv
    rw [hc,←mul_assoc,zero,zero_mul]
  have z2 : z^2=0 := by
    obtain ⟨w,hw⟩ := (dvd_pow_self (q:R) hn.ne').trans hdiv
    rw [sq]
    conv_lhs => lhs;rw [hw]
    rw [mul_comm (q:R) w,mul_assoc,qz,mul_zero]
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow]
  change (x:R)^q=(y:R)^q
  by_cases e : q=0
  · simp only [e,pow_zero]
  have p := first_order (y:R) z z2 (q-1)
  rw [←Nat.cast_one (R:=R),←Nat.cast_add,Nat.sub_add_cancel (by omega : 1 ≤ q),qz,zero_mul,add_zero] at p
  simpa [z] using p

lemma lift_equal {q x y n : ℕ} (hq : q.Prime)
    (hx : x^(q-1) ≡ 1 [MOD q^n]) (hy : y^(q-1) ≡ 1 [MOD q^n])
    (xy : x ≡ y [MOD q]) : x ≡ y [MOD q^n] := by
  have fix (a : ℕ) (h : a^(q-1) ≡ 1 [MOD q^n]) : a^q ≡ a [MOD q^n] := by
    have t := h.mul_right a
    rwa [←pow_succ,Nat.sub_add_cancel hq.pos,one_mul] at t
  have step (j : ℕ) (hj : j ≤ n) : x ≡ y [MOD q^j] := by
    induction j with
    | zero => rw [pow_zero];simp only [Nat.ModEq,Nat.mod_one]
    | succ j ih =>
      by_cases z : j=0
      · simpa [z] using xy
      have h := raise_level (Nat.pos_of_ne_zero z) (ih (by omega))
      exact ((fix x hx).symm.of_dvd (pow_dvd_pow q hj)).trans (h.trans
        ((fix y hy).of_dvd (pow_dvd_pow q hj)))
  exact step n le_rfl

-- Two fixed points of the q-th power map that agree modulo q
-- also agree modulo the full q-power. Apply this to each choice of sign.
lemma lift_sign {q x i e : ℕ} (hq : q.Prime) (oq : Odd q) (ze : e ≠ 0)
    (hx : (x:ZMod (q^e))^(q-1)=1) (hy : (2:ZMod (q^e))^(q-1)=1)
    (root : (x:ZMod q)=2^i ∨ (x:ZMod q)= -(2^i)) :
    (x:ZMod (q^e))=2^i ∨ (x:ZMod (q^e))= -(2^i) := by
  have eq (a b : ℕ) (ha : (a:ZMod (q^e))^(q-1)=1) (hb : (b:ZMod (q^e))^(q-1)=1)
      (h : (a:ZMod q)=(b:ZMod q)) : (a:ZMod (q^e))=(b:ZMod (q^e)) := by
    rw [ZMod.natCast_eq_natCast_iff] at h ⊢
    apply lift_equal hq _ _ h <;> rwa [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
  rcases root with a|a
  · left
    have y := eq x (2^i) hx (by
      rw [Nat.cast_pow,Nat.cast_ofNat,←pow_mul,mul_comm,pow_mul,hy,one_pow]) (by simpa using a)
    simpa using y
  have ev : Even (q-1) := by obtain ⟨r,hr⟩ := oq;exact ⟨r,by omega⟩
  let b := (-((2:ZMod (q^e))^i)).val
  have hb : (b:ZMod (q^e))= -(2^i) := by
    let _ : NeZero (q^e) := ⟨pow_ne_zero e hq.ne_zero⟩
    exact ZMod.natCast_zmod_val _
  have bq : (b:ZMod q)= -(2^i) := by
    have cast := congrArg (ZMod.castHom (dvd_pow_self q ze) (ZMod q)) hb
    simpa only [map_natCast,map_neg,map_pow,map_ofNat] using cast
  right
  refine (eq x b hx ?_ (a.trans bq.symm)).trans hb
  rw [hb,ev.neg_pow,←pow_mul,mul_comm,pow_mul,hy,one_pow]

lemma double_fermat {p : ℕ} (hp : p.Prime) (po : Odd p) : 2*p ∣ 2^p-2 := by
  have h1 := Nat.ModEq.pow_card_sub_one_eq_one hp (Nat.coprime_two_left.mpr po)
  have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp h1.symm
  rw [show 2^p-2=2*(2^(p-1)-1) by
    rw [Nat.mul_sub_left_distrib,← pow_succ',Nat.sub_add_cancel hp.pos,mul_one]]
  exact Nat.mul_dvd_mul_left 2 h

lemma restore_index {p a u : ℕ} (hp : p.Prime) (po : Odd p)
    (eq : p-1=2^a*u) (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1]) :
    (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1] := by
  have hm : 2^p ≡ 1 [MOD 2^p-1] := by
    symm
    rw [Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))]
  have pd : p ∣ 2^p-2 := (dvd_mul_left _ _).trans (double_fermat hp po)
  obtain ⟨c,hc⟩ := pd
  have ht : (2^a)^(2^p-2) ≡ 1 [MOD 2^p-1] := by
    rw [← pow_mul,hc,mul_left_comm,pow_mul]
    simpa only [one_pow] using hm.pow (a*c)
  rw [eq,mul_pow]
  simpa only [one_mul] using ht.mul hu

lemma two_generator {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (qd : q ∣ 2^p-1) : IsPrimitiveRoot (2:ZMod q) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr qd
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)), Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime h (by
    intro e
    have z : (1:ZMod q)=0 := by linear_combination e
    exact one_ne_zero z))

lemma signed_root {p q x d : ℕ} (hp : p.Prime) (hq : q.Prime) (odd : Odd p)
    (qd : q ∣ 2^p-1) :
    x^(2*p*d) ≡ 1 [MOD q] ↔
    ∃ i < p, (x:ZMod q)^d = 2^i ∨ (x:ZMod q)^d = -(2^i) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have gen := two_generator hp hq qd
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,
    show 2*p*d=d*p*2 by ring,pow_mul,pow_mul,sq_eq_one_iff]
  constructor
  · rintro (h|h)
    · obtain ⟨i,e,f⟩ := gen.eq_pow_of_pow_eq_one h
      exact ⟨i,e,.inl f.symm⟩
    · have n : (-((x:ZMod q)^d))^p=1 := by rw [odd.neg_pow,h,neg_neg]
      obtain ⟨i,e,f⟩ := gen.eq_pow_of_pow_eq_one n
      exact ⟨i,e,.inr (by rw [f,neg_neg])⟩
  rintro ⟨i,_,h|h⟩
  · left; rw [h,←pow_mul,mul_comm,pow_mul,gen.pow_eq_one,one_pow]
  · right; rw [h,odd.neg_pow,←pow_mul,mul_comm,pow_mul,gen.pow_eq_one,one_pow]

lemma odd_inj {b : ℕ} (hb : 1 < b) (ho : Odd b)
    {x y : ℕ × ℕ} (h : 2^x.1*b^x.2 = 2^y.1*b^y.2) : x = y := by
  have value (i j : ℕ) : (2^i*b^j).factorization 2 = i := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show Odd (b^j) from ho.pow).not_two_dvd_nat,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.prime_two.factorization_self]
    simp
  have e : x.1 = y.1 := by rw [← value x.1 x.2, h, value]
  rw [e] at h
  exact Prod.ext e (Nat.pow_right_injective hb (Nat.eq_of_mul_eq_mul_left (by positivity) h))

-- A collision in a rectangle of exponents yields a nonzero sum
-- or difference divisible by any modulus with this signed residue.
lemma sign_witness {p b r s : ℕ} (hp : 0 < p) (hb : 1 < b) (ho : Odd b)
    (area : p < (r+1)*(s+1)) (i : ℕ) (ε : ℤ) (es : ε^2=1) :
    ∃ w : ℕ, 0 < w ∧ w < 2^(r+1)*b^s ∧
      ∀ q : ℕ, q ∣ 2^p-1 → (b : ZMod q) = ε*2^i → q ∣ w := by
  let T := range (r+1) ×ˢ range (s+1)
  let phase := fun z : ℕ × ℕ => (z.1+i*z.2)%p
  let val := fun z : ℕ × ℕ => 2^z.1*b^z.2
  have count : (range p).card < T.card := by simpa [T]
  have bound (z : ℕ × ℕ) (m : z ∈ T) : 0 < val z ∧ val z ≤ 2^r*b^s := by
    simp only [T,mem_product,mem_range] at m
    unfold val
    exact ⟨by positivity, Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega))⟩
  obtain ⟨x,hx,y,hy,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to count
    (f:=phase) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp))
  have diff : val x ≠ val y := fun h => ne (odd_inj hb ho h)
  have vx := bound x hx
  have vy := bound y hy
  have ub : 2^(r+1)*b^s = 2*(2^r*b^s) := by rw [pow_succ',mul_assoc]
  have red (q : ℕ) (qd : q ∣ 2^p-1) (bq : (b : ZMod q)=ε*2^i) (z : ℕ × ℕ) :
      (val z : ZMod q) = (↑(ε^z.2) : ZMod q)*2^(phase z) := by
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr qd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)), Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at eq
    have t : (2:ZMod q)^(z.1+i*z.2) = 2^(phase z) := by
      conv_lhs => rw [← Nat.div_add_mod (z.1+i*z.2) p,pow_add,pow_mul,eq,one_pow,one_mul]
    unfold val
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,bq,mul_pow,Int.cast_pow,
      ← t,pow_add,pow_mul,mul_left_comm]
  have ee (k : ℕ) : (ε^k)^2=1 := by rw [←pow_mul,mul_comm,pow_mul,es,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((ee x.2).trans (ee y.2).symm) with same|opp
  · have divisible (q : ℕ) (qd : q ∣ 2^p-1) (bq : (b : ZMod q)=ε*2^i) :
        val x ≡ val y [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff,red q qd bq x,red q qd bq y,same,e]
    rcases lt_or_gt_of_ne diff with lt|lt
    · exact ⟨val y-val x,by omega,by omega,fun q hq h =>
        (Nat.modEq_iff_dvd' lt.le).mp (divisible q hq h)⟩
    · exact ⟨val x-val y,by omega,by omega,fun q hq h =>
        (Nat.modEq_iff_dvd' lt.le).mp (divisible q hq h).symm⟩
  refine ⟨val x+val y,by omega,by omega,?_⟩
  intro q qd bq
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,red q qd bq x,red q qd bq y,
    opp,e,Int.cast_neg,neg_mul,neg_add_cancel]

lemma gcd_complement {q e r M : ℕ} (hq : q.Prime) (hr : 1 < r) (hm : M = q^e*r) :
    (q-1).gcd (M-1) = (q-1).gcd (r-1) := by
  have d := Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd e)
  rw [pow_one] at d
  obtain ⟨t,ht⟩ := d
  have hp := hq.pos
  have eq : M-1 = r-1+(r*t)*(q-1) := by
    rw [mul_assoc r t, mul_comm t,← ht,Nat.mul_sub_left_distrib,mul_one,hm,mul_comm r (q^e)]
    have := Nat.le_mul_of_pos_left r (show 0 < q^e by positivity)
    omega
  rw [eq,Nat.gcd_add_mul_right_right]

lemma not_single_power {p q e : ℕ} (pl : 3 ≤ p) (ql : 1 < q) (oq : Odd q)
    (el : 2 ≤ e) (fact : 2^p-1=q^e) : False := by
  have high : 8 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) pl
  have pm : 8 ∣ 2^p := pow_dvd_pow 2 pl
  have odd := Nat.odd_iff.mp oq
  have dv : 2*(q+1) ∣ q^2-1 := by
    rw [show q^2-1=(q+1)*(q-1) by simpa using Nat.sq_sub_sq q 1,mul_comm 2]
    exact Nat.mul_dvd_mul_left _ (by omega)
  have z := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega) : 1 ≤ q^2)).mpr dv
  rcases Nat.even_or_odd e with even|oe
  · obtain ⟨w,hw⟩ := even
    have t := z.pow w
    rw [one_pow,←pow_mul,show 2*w=e by omega] at t
    have a : 4 ∣ 2*(q+1) := by omega
    have b : 4 ∣ q^e-1 := a.trans ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q^e)).mp t)
    omega
  obtain ⟨w,hw⟩ := oe
  have t := (z.pow w).mul_right q
  rw [one_pow,one_mul,←pow_mul,←pow_succ,←hw] at t
  have h : q+1 ≡ 2^p [MOD 2*(q+1)] := by
    have h := t.add_right 1
    rwa [show q^e+1=2^p by omega] at h
  have qd : q+1 ∣ 2^p := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply (h.symm.of_dvd (dvd_mul_left _ 2)).trans
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  obtain ⟨r,rl,hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp qd
  have l : q < q^e := by
    simpa using Nat.pow_lt_pow_right ql (by omega : 1 < e)
  have s : r+1 ≤ p := by
    by_contra! no
    rw [show r=p by omega] at hr
    omega
  have v : 2*(q+1) ∣ 2^p := by rw [hr,←pow_succ']; exact pow_dvd_pow _ s
  have div := Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr v))
  have := Nat.le_of_dvd (by omega : 0 < q+1) div
  omega

lemma size_estimate {p : ℕ} (hp : 4423 ≤ p) :
    (p-1)/2 ≤ 2^(p/360) ∧ 350*p+1 ≤ 2^(p/90) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p < 4783
    · have g : 2^12 ≤ 2^(p/360) := Nat.pow_le_pow_right (by decide) (by omega)
      have b : 2^21 ≤ 2^(p/90) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨a,b⟩ := ih (p-360) (by omega) (by omega)
    rw [show p/360=(p-360)/360+1 by omega,pow_succ,
      show p/90=(p-360)/90+4 by omega,pow_add]
    omega

lemma cofactor_limit {p q r u d : ℕ} (pl : 4423 ≤ p) (hm : 2^p-1=q*r)
    (us : u ≤ (p-1)/2) (hr : 1 < r)
    (rd : 2*p*d ∣ r-1)
    (rot : q < 2^(p/2+1)*u^d) : 350*p+1 < r := by
  by_contra! small
  obtain ⟨ub,rb⟩ := size_estimate pl
  have e := Nat.le_of_dvd (show 0 < r-1 by omega) rd
  have low : d ≤ 175 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*p by omega)
    omega
  have hi := Nat.mul_le_mul (Nat.mul_le_mul_left (2^(p/2+1))
    (Nat.pow_le_pow_left (us.trans ub) d)) (small.trans rb)
  rw [← pow_mul,← pow_add,← pow_add] at hi
  have exp : p/2+1+p/360*d+p/90 ≤ p-1 := by
    have y := Nat.mul_le_mul_left (p/360) low
    omega
  have v := hi.trans (Nat.pow_le_pow_right (by decide) exp)
  have last := (Nat.mul_lt_mul_of_pos_right rot (by omega : 0 < r)).trans_le v
  have x : 2^p=2^(p-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  omega

lemma order_divisibility {p t : ℕ} (hp : p.Prime) (po : Odd p) (ht : t.Prime)
    (tm : t ∣ 2^p-1) : 2*p ∣ t-1 ∧ Odd t := by
  have nt : t ≠ 2 := by rintro rfl; have := dvd_pow_self 2 hp.ne_zero; have := Nat.one_le_pow p 2 (by decide); omega
  have ot := ht.odd_of_ne_two nt
  let _ : Fact t.Prime := ⟨ht⟩
  have z := (two_generator hp ht tm)
  have a := ZMod.orderOf_dvd_card_sub_one (z.ne_zero hp.ne_zero)
  rw [←z.eq_orderOf] at a
  have mo := Nat.odd_iff.mp ot
  exact ⟨(Nat.coprime_two_left.mpr po).mul_dvd_of_dvd_of_dvd (by omega) a,ot⟩

lemma extend_sign {p t e u d : ℕ} (hp : p.Prime) (po : Odd p)
    (ht : t.Prime) (ep : 0 < e) (te : t^e ∣ 2^p-1)
    (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1])
    (td : orderOf (u:ZMod t) ∣ 2*p*d) :
    ∃ i < p, ((u^d:ℕ):ZMod (t^e))=2^i ∨ ((u^d:ℕ):ZMod (t^e))= -(2^i) := by
  have tm := (dvd_pow_self t ep.ne').trans te
  obtain ⟨ft,ot⟩ := order_divisibility hp po ht tm
  have z : u^(2*p*d) ≡ 1 [MOD t] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
    exact orderOf_dvd_iff_pow_eq_one.mp td
  obtain ⟨i,il,root⟩ := (signed_root hp ht po tm).mp z
  have high : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have pw := scalar_power ht (by omega : 1 < 2^p-1) ep te hu
  have x : ((u^d:ℕ):ZMod (t^e))^(t-1)=1 := by
    rw [Nat.cast_pow,←pow_mul,mul_comm,pow_mul,pw,one_pow]
  have y := (ZMod.natCast_eq_zero_iff _ _).mpr te
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)),Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at y
  have yt : (2:ZMod (t^e))^(t-1)=1 := by
    obtain ⟨c,hc⟩ : p ∣ t-1 := (dvd_mul_left _ _).trans ft
    rw [hc,pow_mul,y,one_pow]
  exact ⟨i,il,lift_sign ht ot ep.ne' x yt (by simpa using root)⟩

lemma prime_exponent_bound {p t e u d : ℕ} (hp : p.Prime) (po : Odd p)
    (ht : t.Prime) (ep : 0 < e) (te : t^e ∣ 2^p-1) (uo : Odd u) (up : 1 < u)
    (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1]) (dp : 0 < d)
    (td : orderOf (u:ZMod t) ∣ 2*p*d) (s : ℕ) :
    t^e < 2^(p/(s+1)+1)*u^(d*s) := by
  obtain ⟨i,_,w⟩ := extend_sign hp po ht ep te hu td
  have a : ∃ ε : ℤ, ε^2=1 ∧ ((u^d:ℕ):ZMod (t^e))=ε*2^i := by
    rcases w with x|x
    · exact ⟨1,by decide,by simpa using x⟩
    exact ⟨-1,by decide,by simpa using x⟩
  obtain ⟨j,je,ju⟩ := a
  obtain ⟨b,bp,bl,bd⟩ := sign_witness hp.pos (Nat.one_lt_pow dp.ne' up) uo.pow
    (show p < (p/(s+1)+1)*(s+1) by
      rw [mul_comm]; exact Nat.lt_mul_div_succ p (Nat.succ_pos s)) i j je
  rw [←pow_mul] at bl
  exact (Nat.le_of_dvd bp (bd (t^e) te ju)).trans_lt bl

-- Use each prime to its full multiplicity before taking the product.
lemma composite_bound {p r u d : ℕ} (hp : p.Prime) (po : Odd p)
    (rp : 0 < r) (rm : r ∣ 2^p-1) (uo : Odd u) (up : 1 < u)
    (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1]) (dp : 0 < d)
    (all : ∀ t ∈ r.primeFactors, orderOf (u:ZMod t) ∣ 2*p*d)
    (s : ℕ) : r ≤ (2^(p/(s+1)+1)*u^(d*s))^r.primeFactors.card := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization rp.ne']
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro t m
  have ht := Nat.prime_of_mem_primeFactors m
  have ep := (ht.dvd_iff_one_le_factorization rp.ne').mp (Nat.dvd_of_mem_primeFactors m)
  have td := (ht.pow_dvd_iff_le_factorization rp.ne').mpr (le_refl _)
  exact (prime_exponent_bound hp po ht ep (td.trans rm) uo up hu dp (all t m) s).le

lemma individual_exp {p t u : ℕ} (hp : p.Prime) (po : Odd p) (ht : t.Prime)
    (tm : t ∣ 2^p-1) (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1]) :
    let d := (t-1).gcd (2^p-2)/(2*p)
    0 < d ∧ orderOf (u:ZMod t) ∣ 2*p*d ∧ 2*p*d=(t-1).gcd (2^p-2) := by
  intro d
  have high : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have z := power_dvd_exponent ht (by omega : 1 < 2^p-1) (by decide : 0 < 1)
    (by rwa [pow_one] : t^1 ∣ 2^p-1) hu
  rw [pow_one,show 2^p-1-1=2^p-2 by omega] at z
  have eq : 2*p*d=(t-1).gcd (2^p-2) := Nat.mul_div_cancel'
    (Nat.dvd_gcd (order_divisibility hp po ht tm).1 (double_fermat hp po))
  have gl := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left (t-1) (2^p-2)) (by have := ht.one_lt; omega)
  exact ⟨Nat.pos_of_mul_pos_left (show 0 < 2*p*d by omega),by rwa [eq],eq⟩

lemma residual_size {p q e r u : ℕ} (pl : 4423 ≤ p) (hp : p.Prime) (po : Odd p)
    (hq : q.Prime) (oq : Odd q) (el : 2 ≤ e) (hm : 2^p-1=q^e*r)
    (uo : Odd u) (up : 1 < u) (us : u ≤ (p-1)/2)
    (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1]) : 350*p+1 < r := by
  have big : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have hr := Nat.pos_of_mul_pos_left (show 0 < q^e*r by omega)
  have rp : 1 < r := by
    by_contra! small
    rw [show r=1 by omega,mul_one] at hm
    exact not_single_power (by omega) hq.one_lt oq el hm
  have qe : q^e ∣ 2^p-1 := ⟨r,hm⟩
  have qm := (dvd_pow_self q (by omega : e ≠ 0)).trans qe
  obtain ⟨dp,dx,eq⟩ := individual_exp hp po hq qm hu
  have z := prime_exponent_bound hp po hq (by omega : 0 < e) qe uo up hu dp dx 1
  simp only [mul_one] at z
  refine cofactor_limit pl hm us rp ?_ z
  rw [eq]
  have e1 := gcd_complement hq rp hm
  rw [show 2^p-1-1=2^p-2 by omega] at e1
  rw [e1]
  exact Nat.gcd_dvd_right _ _

lemma remove_maximum {M q : ℕ} (hi : 1 < M) (hq : q.Prime) (q2 : q^2 ∣ M) :
    ∃ e r : ℕ, 2 ≤ e ∧ M=q^e*r ∧ ¬ q ∣ r := by
  let e := M.factorization q
  have nz : M ≠ 0 := by omega
  obtain ⟨r,hr⟩ := (hq.pow_dvd_iff_le_factorization nz).mpr (show e ≤ M.factorization q by rfl)
  refine ⟨e,r,(hq.pow_dvd_iff_le_factorization nz).mp q2,hr,?_⟩
  intro dr
  apply Nat.pow_succ_factorization_not_dvd nz hq
  change q^(e+1) ∣ M
  rw [pow_succ]
  exact (Nat.mul_dvd_mul_left _ dr).trans (dvd_of_eq hr.symm)

lemma mod_diff {q t b : ℕ} (h : q=2*b*t+1) :
    2*(b:ZMod (q^2))+1=((q:ZMod (q^2))-2*b*(t-1 : ZMod (q^2))) := by
  have e := congrArg (fun n : ℕ => (n:ZMod (q^2))) h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at e
  linear_combination -e

-- Set c=2b+1. As c-q=-2b(p-1), expand (c-q)^g modulo q squared.
-- The linear correction is nonzero, so q divides c^g-b^g only once.
lemma local_difference {p q b g : ℕ} (hp : p.Prime) (hq : q.Prime) (eq : q=2*b*p+1)
    (ge : Even g) (gp : 0 < g) (gq : g ∣ q-1)
    (y : (2:ZMod (q^2))^g=1) (x : ((p-1:ℕ):ZMod (q^2))^g=1) :
    let c := 2*b+1
    c^g ≡ b^g+q*g*c^(g-1) [MOD q^2] ∧ ¬ c^g ≡ b^g [MOD q^2] := by
  intro c
  have cl : c < q := by
    have : 0 < b := by by_contra! z; have := hq.one_lt; simp [show b=0 by omega] at eq; omega
    unfold c
    nlinarith [hp.two_le]
  have cp : 0 < c := by unfold c;omega
  have lin : c^g ≡ b^g+q*g*c^(g-1) [MOD q^2] := by
    let R := ZMod (q^2)
    have z2 : (-(q:R))^2=0 := by
      rw [neg_sq,←Nat.cast_pow]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    have z := first_order (c:R) (-(q:R)) z2 (g-1)
    rw [←Nat.cast_one (R:=R),←Nat.cast_add,Nat.sub_add_cancel gp] at z
    have l : (c:R) + -(q:R)= -(2*(b:R)*((p-1:ℕ):R)) := by
      unfold c
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
        Nat.cast_sub hp.pos,Nat.cast_one,mod_diff eq]
      ring
    rw [l,ge.neg_pow,mul_pow,mul_pow,y,x,one_mul,mul_one] at z
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    linear_combination -z
  refine ⟨lin,?_⟩
  intro he
  have h := he.symm.trans lin
  have t := (Nat.modEq_iff_dvd' (show b^g ≤ b^g+q*g*c^(g-1) by omega)).mp h
  rw [Nat.add_sub_cancel_left,pow_two,mul_assoc q g] at t
  have dvd := Nat.dvd_of_mul_dvd_mul_left hq.pos t
  have gl := Nat.le_of_dvd (by have := hq.one_lt; omega : 0 < q-1) gq
  rcases hq.dvd_mul.mp dvd with w|w
  · have := Nat.le_of_dvd gp w; omega
  have := Nat.le_of_dvd cp (hq.dvd_of_dvd_pow w)
  omega

-- For p=k*l+1 a divisor too large to come from 2^k-1 must contain
-- a prime where the order of 2^k is exactly l.
lemma big_factor {k l d : ℕ} (hl : l.Prime) (ol : Odd l)
    (kp : 1 ≤ k) (kl : k ≤ 6) (ll : 64 < l)
    (de : d ∣ 2^(k*l)-1) (dl : 2^k-1 < d) :
    ∃ r : ℕ, r.Prime ∧ r ∣ d ∧ 2*l ∣ r-1 := by
  let _ : Fact l.Prime := ⟨hl⟩
  let X := 2^k
  change X-1 < d at dl
  have xp : 1 < X := Nat.one_lt_pow (by omega) (by decide)
  have xl : X ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) kl
  rw [pow_mul] at de
  let g := d.gcd (X-1)
  let W := ∑ i ∈ range l, X^i
  have gw : X^l-1=(X-1)*W := by
    have h := geom_sum_mul_add (X-1) l
    rw [Nat.sub_add_cancel (by omega : 1 ≤ X),mul_comm] at h
    exact Nat.sub_eq_of_eq_add h.symm
  have gd : g ∣ d := Nat.gcd_dvd_left _ _
  have ge : g ∣ X-1 := Nat.gcd_dvd_right _ _
  have gp := Nat.pos_of_dvd_of_pos gd (by omega)
  have gl := Nat.le_of_dvd (by omega : 0 < X-1) ge
  have zW : d/g ∣ W := by
    apply (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left gp
    change g*(d/g) ∣ g*((X-1)/g*W)
    rw [Nat.mul_div_cancel' gd,←mul_assoc,Nat.mul_div_cancel' ge,←gw]
    exact de
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (show d/g ≠ 1 by
    intro h
    have t := Nat.mul_div_cancel' gd
    rw [h,mul_one] at t
    omega)
  let _ : Fact r.Prime := ⟨hr⟩
  have rw0 := rd.trans zW
  have rx := rw0.trans (dvd_mul_left W (X-1))
  rw [←gw] at rx
  have xr := (ZMod.natCast_eq_zero_iff _ _).mpr rx
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < X)),Nat.cast_pow,Nat.cast_one,
    sub_eq_zero] at xr
  have one : (X:ZMod r) ≠ 1 := by
    intro e
    have a := (ZMod.natCast_eq_zero_iff _ _).mpr rw0
    simp [W,e] at a
    have re := (Nat.prime_dvd_prime_iff_eq hr hl).mp ((ZMod.natCast_eq_zero_iff l r).mp a)
    have h : r ∣ X-1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega : 1 ≤ X),e,Nat.cast_one,sub_self]
    have := Nat.le_of_dvd (by omega : 0 < X-1) h
    omega
  have xn : (X:ZMod r) ≠ 0 := by
    intro e
    rw [e,zero_pow hl.ne_zero] at xr
    exact zero_ne_one xr
  have rr := ZMod.orderOf_dvd_card_sub_one xn
  rw [orderOf_eq_prime xr one] at rr
  have rn := Nat.le_of_dvd (by have := hr.one_lt; omega : 0 < r-1) rr
  have ro := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  exact ⟨r,hr,rd.trans (Nat.div_dvd_of_dvd gd),
    (Nat.coprime_two_left.mpr ol).mul_dvd_of_dvd_of_dvd (by omega) rr⟩

-- The large prime must divide bp+1 when b is small. Its complement
-- is then congruent to b+1 modulo 2l and small enough to force equality.
lemma large_multiplier {p q b l k r : ℕ} (ll : 64 < l)
    (kp : k=2 ∨ k=4 ∨ k=6) (bp : 0 < b) (pk : p=k*l+1)
    (qe : q=2*b*p+1) (qm : q%8=1 ∨ q%8=7)
    (hr : r.Prime) (rd : r ∣ 2*b*(b*p+1)) (rr : 2*l ∣ r-1) : 4*l ≤ k*b := by
  by_contra! h
  have lower : 2 ≤ k := by omega
  have upper : k ≤ 6 := by omega
  have bl : b < 2*l := by nlinarith [Nat.mul_le_mul_right b lower]
  obtain ⟨n,hn⟩ := rr
  have re : r=2*l*n+1 := by have := hr.one_lt; omega
  have np : 1 ≤ n := by
    by_contra! y
    rw [show n=0 by omega,mul_zero] at re
    exact hr.ne_one re
  have rl : 2*l < r := by nlinarith
  have nd : ¬r ∣ 2*b := by
    intro t
    rcases hr.dvd_mul.mp t with w|w
    · have := Nat.le_of_dvd (by decide : 0 < 2) w;omega
    have := Nat.le_of_dvd bp w;omega
  obtain ⟨c,hc⟩ := (hr.dvd_mul.mp rd).resolve_left nd
  have cp := Nat.pos_of_mul_pos_left (by omega : 0 < r*c)
  have cl : c ≤ 2*l := by
    by_contra! y
    have high := Nat.mul_le_mul (show 2*l+1 ≤ r by omega) (show 2*l+1 ≤ c by omega)
    have t := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < l)
    rw [pk] at hc
    nlinarith
  have bc : b+1 ≡ c [MOD 2*l] := by
    have pe : p ≡ 1 [MOD 2*l] := by
      symm
      rw [Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ p),pk,Nat.add_sub_cancel]
      exact Nat.mul_dvd_mul (by omega : 2 ∣ k) (dvd_refl l)
    have rm : 1 ≡ r [MOD 2*l] := (Nat.modEq_iff_dvd' hr.pos).mpr (show 2*l ∣ r-1 by exact ⟨n,hn⟩)
    have f := (pe.symm.mul_left b).add_right 1
    rw [hc] at f
    have x := f.trans (rm.symm.mul_right c)
    rwa [mul_one,one_mul] at x
  have ce : c=b+1 := by
    rcases lt_trichotomy (b+1) c with lt|eq|gt
    · have := Nat.le_of_dvd (by omega : 0 < c-(b+1)) ((Nat.modEq_iff_dvd' lt.le).mp bc); omega
    · exact eq.symm
    have := Nat.le_of_dvd (by omega : 0 < b+1-c) ((Nat.modEq_iff_dvd' gt.le).mp bc.symm); omega
  rw [ce,pk,re] at hc
  have be : k*b=2*n*(b+1) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < l)
    nlinarith
  have nm : n < 3 := by
    by_contra! h3
    nlinarith [Nat.mul_le_mul_right b upper,Nat.mul_le_mul_right (b+1) h3]
  have cases : (k=4 ∧ b=1) ∨ (k=6 ∧ b=2) := by
    interval_cases n <;> rcases kp with e|e|e <;> subst k <;> omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

-- Use three rectangle heights to bound the number of distinct primes.
lemma count_estimate {p r q u d : ℕ} (pl : 4423 ≤ p) (hm : 2^p-1=q^2*r)
    (qs : q ≤ 2*p^2+1) (us : u ≤ (p-1)/2)
    (bound : ∀ s : ℕ, r ≤ (2^(p/(s+1)+1)*u^(d*s))^r.primeFactors.card) :
    (d ≤ 3 → 6 ≤ r.primeFactors.card) ∧ (d ≤ 15 → 3 ≤ r.primeFactors.card) ∧
    (d ≤ 63 → 2 ≤ r.primeFactors.card) := by
  obtain ⟨ub,pb⟩ := size_estimate pl
  have ql : q ≤ (2^(p/90))^2 := by
    apply le_trans _ (Nat.pow_le_pow_left pb 2)
    nlinarith
  have lower (s n c : ℕ) (ds : d*s ≤ n) (cs : r.primeFactors.card ≤ c) :
      p-1 ≤ p/90*4+(p/(s+1)+1+p/360*n)*c := by
    have hs : u^(d*s) ≤ (2^(p/360))^n :=
      (Nat.pow_le_pow_left (us.trans ub) _).trans (Nat.pow_le_pow_right (by positivity) ds)
    have br := Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^(p/(s+1)+1)) hs) r.primeFactors.card
    have y := Nat.mul_le_mul (Nat.pow_le_pow_left ql 2)
      ((bound s).trans (br.trans (Nat.pow_le_pow_right (by positivity) cs)))
    rw [←hm,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_mul,←pow_add] at y
    have hh : 2^(p-1) ≤ 2^p-1 := by
      have h : 2^p=2^(p-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
      have pos : 0 < 2^(p-1) := by positivity
      omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hh.trans y)
  refine ⟨fun dl => ?_,fun dl => ?_,fun dl => ?_⟩ <;> by_contra! h
  · have := lower 10 30 5 (by omega) (by omega); omega
  · have := lower 4 60 2 (by omega) (by omega); omega
  · have := lower 1 63 1 (by omega) (by omega); omega

lemma projection_count {p q r b u d : ℕ} (pl : 4423 ≤ p)
    (hm : 2^p-1=q^2*r) (qe : q=2*b*p+1) (bp : 0 < b) (qm : q%8=1 ∨ q%8=7)
    (de : 2*p*d ∣ 2^p-2) (dq : 2*p*d ∣ q^2-1) (us : u ≤ (p-1)/2)
    (bound : ∀ s : ℕ, r ≤ (2^(p/(s+1)+1)*u^(d*s))^r.primeFactors.card)
    (k l : ℕ) (hl : l.Prime) (kp : k=2 ∨ k=4 ∨ k=6) (pk : p=k*l+1)
    (sml : k*b < 4*l) :
    d ≤ 2^k-1 ∧ (k=2 → 6 ≤ r.primeFactors.card) ∧
      (k=4 → 3 ≤ r.primeFactors.card) ∧ 2 ≤ r.primeFactors.card := by
  have ll : 64 < l := by rcases kp with h|h|h <;> rw [h] at pk <;> omega
  have ol := hl.odd_of_ne_two (by omega)
  have bs : b ≤ p := by rcases kp with h|h|h <;> subst k <;> omega
  have qs : q ≤ 2*p^2+1 := by nlinarith [Nat.mul_le_mul_right p bs]
  have ds : d ≤ 2^k-1 := by
    by_contra! large
    have z : 2^p-2=2*(2^(p-1)-1) := by
      rw [Nat.mul_sub, ←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p),mul_one]
    rw [mul_assoc,z,show p-1=k*l by omega] at de
    have a := (dvd_mul_left d p).trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) de)
    rw [show q^2-1=2*p*(2*b*(b*p+1)) by
      rw [qe, Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring] at dq
    have dy := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2*p) dq
    obtain ⟨z,hz,zd,zz⟩ := big_factor hl ol (by omega : 1 ≤ k) (by omega) ll a large
    exact sml.not_ge (large_multiplier ll kp bp pk qe qm hz (zd.trans dy) zz)
  obtain ⟨a,c,f⟩ := count_estimate pl hm qs us bound
  refine ⟨ds,fun k2 => a ?_,fun k4 => c ?_,f ?_⟩
  · rw [k2] at ds; exact ds
  · rw [k4] at ds; exact ds
  exact ds.trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : k ≤ 6)) 1)

lemma factors_one {z l : ℕ} (zp : 0 < z)
    (all : ∀ r : ℕ, r.Prime → r ∣ z → r ≡ 1 [MOD l]) : z ≡ 1 [MOD l] := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases h : z=1
    · rw [h]
    obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨w,hw⟩ := rd
    have wp := Nat.pos_of_mul_pos_left (by omega : 0 < r*w)
    have low : w < z := by nlinarith [hr.one_lt]
    have e := ih w low wp (fun u pu ud => all u pu (by rw [hw]; exact dvd_mul_of_dvd_right ud _))
    have f := (all r hr ⟨w,hw⟩).mul e
    rwa [← hw,one_mul] at f

-- The missing prime power divides t-1. If it divided every predecessor
-- in the cofactor, then the product identity would force it to divide q^e-1.
lemma missed_power {p u q r e t : ℕ} (pl : 4423 ≤ p)
    (hq : q.Prime) (ep : 0 < e) (hm : 2^p-1=q^e*r) (rp : 1 < r) (nd : ¬q ∣ r)
    (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1]) (mt : t ∈ r.primeFactors)
    (no : ¬orderOf (u:ZMod t) ∣ q^e-1) :
    ∃ l j s : ℕ, l.Prime ∧ Odd l ∧ 0 < j ∧
      l^j ∣ orderOf (u:ZMod t) ∧ l^j ∣ t-1 ∧ l^j ∣ 2^(p-1)-1 ∧
      ¬l^j ∣ q^e-1 ∧ s ∈ r.primeFactors ∧ ¬l^j ∣ s-1 ∧ s ≠ t ∧ t ≠ q ∧ s ≠ q := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at no
  push Not at no
  obtain ⟨l,j,hl,ld,no⟩ := no
  have jp : 0 < j := by by_contra! s; simp [show j=0 by omega] at no
  have b : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ p)
  have tm : t^1 ∣ 2^p-1 := by
    rw [hm,pow_one]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors mt) _
  have a := power_dvd_exponent (Nat.prime_of_mem_primeFactors mt)
    (by omega : 1 < 2^p-1) (by decide : 0 < 1) tm hu
  rw [pow_one,show 2^p-1-1=2^p-2 by omega] at a
  have tx := (ld.trans a).trans (Nat.gcd_dvd_left _ _)
  have ty := (ld.trans a).trans (Nat.gcd_dvd_right _ _)
  have qpos := Nat.one_lt_pow ep.ne' hq.one_lt
  have ne : l ≠ 2 := by
    intro h
    subst l
    have tz : 4 ∣ 2^p := pow_dvd_pow 2 (by omega : 2 ≤ p)
    have sm : j < 2 := by
      by_contra! z
      have w : 4 ∣ 2^p-2 := (pow_dvd_pow 2 z).trans ty
      omega
    have qo : Odd q := hq.odd_of_ne_two (by
      rintro rfl
      have t := (dvd_pow_self 2 ep.ne').trans (dvd_mul_right (2^e) r)
      have h : 2 ∣ 2^p := dvd_pow_self 2 (by omega)
      omega)
    have qh := Nat.odd_iff.mp (show Odd (q^e) from qo.pow)
    rw [show j=1 by omega,pow_one] at no
    omega
  have ol := hl.odd_of_ne_two ne
  have tl : l^j ∣ 2^(p-1)-1 := by
    rw [show 2^p-2=2*(2^(p-1)-1) by
      rw [Nat.mul_sub,←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p),mul_one]] at ty
    exact ((Nat.coprime_two_right.mpr ol).pow_left j).dvd_of_dvd_mul_left ty
  have other : ∃ s ∈ r.primeFactors, ¬l^j ∣ s-1 := by
    by_contra! univ
    have rs : r ≡ 1 [MOD l^j] := by
      apply factors_one (by omega)
      intro z hz zd
      exact ((Nat.modEq_iff_dvd' hz.pos).mpr (univ z (Nat.mem_primeFactors.mpr
        ⟨hz,zd,by omega⟩))).symm
    have m : 1 ≡ 2^p-1 [MOD l^j] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2^p-1)).mpr ty
    have x := rs.mul_left (q^e)
    rw [←hm,mul_one] at x
    exact no ((Nat.modEq_iff_dvd' qpos.le).mp (m.trans x))
  obtain ⟨s,ms,ls⟩ := other
  exact ⟨l,j,s,hl,ol,jp,ld,tx,tl,no,ms,ls,fun h => ls (h.symm ▸ tx),
    fun h => nd (h ▸ Nat.dvd_of_mem_primeFactors mt),
    fun h => nd (h ▸ Nat.dvd_of_mem_primeFactors ms)⟩

-- Take q to its full multiplicity. Separate the cases according as
-- all orders in the cofactor divide q^e-1 or an odd prime power is missed.
lemma residual_alternative (common : H1) (separate : H2)
    {p q a u : ℕ} (hp : p.Prime) (pl : 4423 ≤ p) (hq : q.Prime) (ql : 139912 ≤ q)
    (al : 1 ≤ a) (uo : Odd u) (ul : 3 ≤ u) (pe : p-1=2^a*u) (q2 : q^2 ∣ 2^p-1)
    (fq : 2*p ∣ q-1) (qm : q%8=1 ∨ q%8=7)
    (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1]) : False := by
  have po := hp.odd_of_ne_two (by omega)
  have qo := hq.odd_of_ne_two (by omega)
  have hj := restore_index hp po pe hu
  have up : 1 < u := by omega
  have us : u ≤ (p-1)/2 := by
    have h : 2*u ≤ 2^a*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) al)
    omega
  have high : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  obtain ⟨e,r,el,hm,nd⟩ := remove_maximum (by omega : 1 < 2^p-1) hq q2
  have ep : 0 < e := by omega
  have qe : q^e ∣ 2^p-1 := ⟨r,hm⟩
  have rm : r ∣ 2^p-1 := ⟨q^e,hm.trans (mul_comm _ _)⟩
  have qd := (dvd_pow_self q ep.ne').trans qe
  have rs := residual_size pl hp po hq qo el hm uo up us hu
  have rp : 1 < r := by omega
  obtain ⟨b,be⟩ := fq
  have qb : q=2*b*p+1 := by rw [show 2*b*p=2*p*b by ring];omega
  have bp : 0 < b := by
    by_contra! z
    rw [show b=0 by omega,mul_zero,zero_mul] at qb
    omega
  let g := (q-1).gcd (2^p-2)
  have gp := Nat.pos_of_dvd_of_pos (show g ∣ q-1 from Nat.gcd_dvd_left _ _) (by omega)
  have fg : 2*p ∣ g := Nat.dvd_gcd ⟨b,be⟩ (double_fermat hp po)
  have two : (2:ZMod (q^2))^g=1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr q2
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)),Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at z
    obtain ⟨j,jg⟩ : p ∣ g := (dvd_mul_left _ _).trans fg
    rw [jg,pow_mul,z,one_pow]
  have base := power_dvd_exponent hq (by omega : 1 < 2^p-1) (by decide : 0 < 2) q2 hj
  rw [show 2^p-1-1=2^p-2 by omega] at base
  obtain ⟨difference,neq⟩ := local_difference hp hq qb
    (even_iff_two_dvd.mpr ((dvd_mul_right _ _).trans fg)) gp
    (Nat.gcd_dvd_left _ _) two (orderOf_dvd_iff_pow_eq_one.mp base)
  obtain ⟨dp,dx,_⟩ := individual_exp hp po hq qd hu
  have qsign := extend_sign hp po hq ep qe hu dx
  simp only [Nat.cast_pow] at qsign
  have qbound := prime_exponent_bound hp po hq ep qe uo up hu dp dx
  by_cases all : ∀ t ∈ r.primeFactors, orderOf (u:ZMod t) ∣ q^e-1
  · let d := (q^e-1).gcd (2^p-2)/(2*p)
    have pq : 2*p ∣ q^e-1 := by
      have w := Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd e)
      rw [pow_one] at w
      exact (show 2*p ∣ q-1 from ⟨b,be⟩).trans w
    have gd : 2*p*d=(q^e-1).gcd (2^p-2) := Nat.mul_div_cancel'
      (Nat.dvd_gcd pq (double_fermat hp po))
    have de : 2*p*d ∣ 2^p-2 := by rw [gd];exact Nat.gcd_dvd_right _ _
    have dq : 2*p*d ∣ q^e-1 := by rw [gd];exact Nat.gcd_dvd_left _ _
    have dh := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos de (by omega))
    have dr : 2*p*d ∣ r-1 := by
      have h := Nat.dvd_sub de (Nat.dvd_mul_right_of_dvd dq r)
      have qr := Nat.le_mul_of_pos_left r (show 0 < q^e from pow_pos hq.pos _)
      rwa [show 2^p-2-(q^e-1)*r=r-1 by rw [Nat.sub_mul,one_mul];omega] at h
    have divided (t : ℕ) (mt : t ∈ r.primeFactors) : orderOf (u:ZMod t) ∣ 2*p*d := by
      have td := (Nat.dvd_of_mem_primeFactors mt).trans rm
      have a := hu.of_dvd td
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at a
      rw [gd]
      exact Nat.dvd_gcd (all t mt) (orderOf_dvd_iff_pow_eq_one.mpr a)
    have bound := composite_bound hp po (by omega : 0 < r) rm uo up hu dh divided
    refine common p q a u b e r hp pl hq ql al uo ul pe bp qb qm el hm nd rs
      difference neq qsign qbound d dh dq dr ?_ bound ?_
    · intro t f ht fp tr
      have mem := Nat.mem_primeFactors.mpr ⟨ht,(dvd_pow_self t fp.ne').trans tr,(by omega : r ≠ 0)⟩
      simpa only [Nat.cast_pow] using extend_sign hp po ht fp (tr.trans rm) hu (divided t mem)
    intro et
    subst e
    exact projection_count pl hm qb bp qm de dq us bound
  push Not at all
  obtain ⟨t,mt,miss⟩ := all
  refine separate p q a u b e r hp pl hq ql al uo ul pe bp qb qm el hm nd rs
    difference neq qsign qbound ?_ ⟨t,mt,missed_power pl hq ep hm rp nd hu mt miss⟩
  intro s f hs fp sr
  obtain ⟨_,sd,_⟩ := individual_exp hp po hs ((dvd_pow_self s fp.ne').trans (sr.trans rm)) hu
  simpa only [Nat.cast_pow] using extend_sign hp po hs fp (sr.trans rm) hu sd

-- Compute the initial interval by iterated squaring in blocks of 64.
lemma orbit {k j : ℕ} (hk : 1 < k)
    (h : j ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ k - 1]) :
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    (f^[64])^[k/64] (f^[k%64] j) = (j^2)%N := by
  intro N f
  have e (i : ℕ) : f^[i] j ≡ j^(2^i) [MOD N] := by
    induction i with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      rw [Function.iterate_succ_apply',pow_succ,pow_mul,pow_two]
      exact (Nat.mod_mod _ _).trans (ih.mul ih)
  have h4 : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k from hk)
  have z := h.mul_right (j^2)
  rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ 2^k),one_mul] at z
  have red : f^[k] j % N = f^[k] j := by
    have step : f^[k] j = f (f^[k-1] j) := by
      rw [← Function.iterate_succ_apply' f (k-1) j,show (k-1).succ=k by omega]
    rw [step]
    exact Nat.mod_mod _ _
  rw [←Function.iterate_mul,←Function.iterate_add_apply,Nat.div_add_mod]
  exact red.symm.trans ((e k).trans z)

set_option maxRecDepth 8192 in
lemma restrict_0 : ∀ t : Fin 805,
    let k := 101+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    k=107 ∨ k=127 ∨ k=257 ∨ k=521 ∨ k=607 ∨ k=1279 := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma restrict_1 : ∀ t : Fin 350,
    let k := 1711+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    k=2203 ∨ k=2281 := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma restrict_2 : ∀ t : Fin 250,
    let k := 2411+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma restrict_3 : ∀ t : Fin 180,
    let k := 2911+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    k=3217 := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma restrict_4 : ∀ t : Fin 160,
    let k := 3271+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma restrict_5 : ∀ t : Fin 130,
    let k := 3591+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma restrict_6 : ∀ t : Fin 110,
    let k := 3851+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma restrict_7 : ∀ t : Fin 90,
    let k := 4071+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma restrict_8 : ∀ t : Fin 86,
    let k := 4251+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    k=4253 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma lucas_cases {p : ℕ} (okay : p=107 ∨ p=127 ∨ p=521 ∨ p=607 ∨ p=1279 ∨ p=2203 ∨ p=2281 ∨ p=3217 ∨ p=4253) :
    (2^p-1).Prime := by
  rcases okay with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lucas_lehmer_sufficiency 107 (by decide) (by unfold LucasLehmerTest; decide +kernel)
  · exact lucas_lehmer_sufficiency 127 (by decide) (by unfold LucasLehmerTest; decide +kernel)
  · exact lucas_lehmer_sufficiency 521 (by decide) (by unfold LucasLehmerTest; decide +kernel)
  · exact lucas_lehmer_sufficiency 607 (by decide) (by unfold LucasLehmerTest; decide +kernel)
  · exact lucas_lehmer_sufficiency 1279 (by decide) (by unfold LucasLehmerTest; decide +kernel)
  · exact lucas_lehmer_sufficiency 2203 (by decide) (by unfold LucasLehmerTest; decide +kernel)
  · exact lucas_lehmer_sufficiency 2281 (by decide) (by unfold LucasLehmerTest; decide +kernel)
  · exact lucas_lehmer_sufficiency 3217 (by decide) (by unfold LucasLehmerTest; decide +kernel)
  · exact lucas_lehmer_sufficiency 4253 (by decide) (by unfold LucasLehmerTest; decide +kernel)

lemma exclude257 {a u : ℕ} (uo : Odd u) (ul : 3 ≤ u) (pe : 257-1=2^a*u) : False := by
  have ud : u ∣ 2^8 := by change u ∣ 257-1; rw [pe]; exact dvd_mul_left _ _
  have c := (Nat.coprime_two_right.mpr uo).pow_right 8
  have := c.eq_one_of_dvd ud
  omega

lemma large_exponent {p q a u : ℕ} (pl : 101 ≤ p) (po : Odd p)
    (uo : Odd u) (ul : 3 ≤ u) (pe : p-1=2^a*u)
    (hq : q.Prime) (qd : q^2 ∣ 2^p-1)
    (pd : p ∣ 2^p-2) (hj : (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1]) :
    4423 ≤ p := by
  by_contra! small
  have no : p ≠ 257 := by rintro rfl; exact exclude257 uo ul pe
  have test := orbit (by omega) hj
  have n := Nat.odd_iff.mp po
  have np : ¬ (2^p-1).Prime := by
    intro h
    have eq := ((Nat.dvd_prime h).mp ((dvd_pow_self q (by decide : 2 ≠ 0)).trans qd)).resolve_left hq.ne_one
    have v := Nat.le_of_dvd h.pos qd
    nlinarith [hq.two_le]
  apply np
  apply lucas_cases
  by_cases h0 : p < 1711
  · have h := restrict_0 ⟨(p-101)/2,by omega⟩
    simp only [show 101+2*((p-101)/2)=p by omega] at h
    have r := h pd test
    omega
  by_cases h1 : p < 2411
  · have h := restrict_1 ⟨(p-1711)/2,by omega⟩
    simp only [show 1711+2*((p-1711)/2)=p by omega] at h
    have r := h pd test
    omega
  by_cases h2 : p < 2911
  · have h := restrict_2 ⟨(p-2411)/2,by omega⟩
    simp only [show 2411+2*((p-2411)/2)=p by omega] at h
    have r := h pd test
    contradiction
  by_cases h3 : p < 3271
  · have h := restrict_3 ⟨(p-2911)/2,by omega⟩
    simp only [show 2911+2*((p-2911)/2)=p by omega] at h
    have r := h pd test
    omega
  by_cases h4 : p < 3591
  · have h := restrict_4 ⟨(p-3271)/2,by omega⟩
    simp only [show 3271+2*((p-3271)/2)=p by omega] at h
    have r := h pd test
    contradiction
  by_cases h5 : p < 3851
  · have h := restrict_5 ⟨(p-3591)/2,by omega⟩
    simp only [show 3591+2*((p-3591)/2)=p by omega] at h
    have r := h pd test
    contradiction
  by_cases h6 : p < 4071
  · have h := restrict_6 ⟨(p-3851)/2,by omega⟩
    simp only [show 3851+2*((p-3851)/2)=p by omega] at h
    have r := h pd test
    contradiction
  by_cases h7 : p < 4251
  · have h := restrict_7 ⟨(p-4071)/2,by omega⟩
    simp only [show 4071+2*((p-4071)/2)=p by omega] at h
    have r := h pd test
    contradiction
  have h := restrict_8 ⟨(p-4251)/2,by omega⟩
  simp only [show 4251+2*((p-4251)/2)=p by omega] at h
  have r := h pd test
  omega

set_option maxRecDepth 4096 in
lemma verify_chunk_0 : ∀ i j : Fin 64, ∀ a ∈ ([1,7] : List ℕ),
    let q := 8*(i.val+64*j.val+1105)+a
    ¬ 2^(q-1) ≡ 1 [MOD q^2] := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma verify_chunk_1 : ∀ i j : Fin 64, ∀ a ∈ ([1,7] : List ℕ),
    let q := 8*(i.val+64*j.val+5201)+a
    ¬ 2^(q-1) ≡ 1 [MOD q^2] := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma verify_chunk_2 : ∀ i j : Fin 64, ∀ a ∈ ([1,7] : List ℕ),
    let q := 8*(i.val+64*j.val+9297)+a
    ¬ 2^(q-1) ≡ 1 [MOD q^2] := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma verify_chunk_3 : ∀ i j : Fin 64, ∀ a ∈ ([1,7] : List ℕ),
    let q := 8*(i.val+64*j.val+13393)+a
    ¬ 2^(q-1) ≡ 1 [MOD q^2] := by
  decide +kernel

lemma repeated_large {q : ℕ} (ql : 8847 ≤ q) (qm : q%8=1 ∨ q%8=7)
    (qw : 2^(q-1) ≡ 1 [MOD q^2]) : 139912 ≤ q := by
  by_contra! tiny
  have from_chunk (n : ℕ) (lo : n ≤ q/8) (hi : q/8 < n+4096)
      (h : ∀ i j : Fin 64, ∀ a ∈ ([1,7] : List ℕ),
        let x := 8*(i.val+64*j.val+n)+a
        ¬ 2^(x-1) ≡ 1 [MOD x^2]) : False := by
    have u := h ⟨(q/8-n)%64,by omega⟩ ⟨(q/8-n)/64,by omega⟩ (q%8) (by simpa using qm)
    simp only [show 8*((q/8-n)%64+64*((q/8-n)/64)+n)+q%8=q by omega] at u
    exact u qw
  by_cases h0 : q/8 < 5201
  · exact from_chunk 1105 (by omega) (by omega) verify_chunk_0
  by_cases h1 : q/8 < 9297
  · exact from_chunk 5201 (by omega) (by omega) verify_chunk_1
  by_cases h2 : q/8 < 13393
  · exact from_chunk 9297 (by omega) (by omega) verify_chunk_2
  exact from_chunk 13393 (by omega) (by omega) verify_chunk_3

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1.H3 := by
  intro common separate p q a u hp pl hq al uo ul pe q2 fq qm qw hu
  have po := hp.odd_of_ne_two (by omega)
  have hj := restore_index hp po pe hu
  have large := large_exponent pl po uo ul pe hq q2 ((dvd_mul_left _ _).trans (double_fermat hp po)) hj
  have b := Nat.le_of_dvd (by have := hq.one_lt; omega : 0 < q-1) fq
  have high := repeated_large (by omega) qm qw
  exact residual_alternative common separate hp large hq high al uo ul pe q2 fq qm hu

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1

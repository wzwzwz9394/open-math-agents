import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H1_R1

-- Reduction oeis-a000043.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step oeis-a000043.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Finset

-- When D is a power of three, D is at most 3j. Exclude a covering by
-- signed powers of two with the required number of distinct pairs.
def H1 : Prop :=
  ∀ p : ℕ, 4423 ≤ p → p.Prime → p % 4 = 3 →
    let j := (p-1)/2
    let M := 2^p-1
    let S := M.primeFactors
    Squarefree M → ¬ M.Prime →
    (∀ q ∈ S, 2*p ∣ q-1 ∧ (q%8=1 ∨ q%8=7)) →
    ∀ k : ℕ, let D := 3^k
    D ∣ 3*j →
    (0 < k → ∃ q ∈ S, 2*p*D ∣ q-1 ∧
      ∀ i < p, (j:ZMod q)^(D/3) ≠ 2^i ∧ (j:ZMod q)^(D/3) ≠ -(2^i)) →
    ∀ I : Finset (ℕ × ℤ), (∀ v ∈ I, v.1 < p ∧ v.2^2=1) →
      (∀ q ∈ S, ∃ v ∈ I, (j:ZMod q)^D=v.2*2^v.1) →
      (∀ v ∈ I, ∃ q ∈ S, (j:ZMod q)^D=v.2*2^v.1) →
      I.card ≤ S.card → (D=1 → 10 ≤ I.card) → (D=3 → 6 ≤ I.card) →
      (∀ L : ℕ, 1 < L → j ≤ 2^L → p < 4*D*L*I.card^2) → False

-- Otherwise each prime l > 3 in D must be needed at a specific factor.
-- Exclude the resulting system in the multipliers a = (q-1)/(2p).
def H2 : Prop :=
  ∀ p : ℕ, 4423 ≤ p → p.Prime → p % 4 = 3 →
    let j := (p-1)/2
    let M := 2^p-1
    let S := M.primeFactors
    Squarefree M → ¬ M.Prime →
    (∀ q ∈ S, 2*p ∣ q-1 ∧ (q%8=1 ∨ q%8=7)) →
    ∀ D : ℕ, 0 < D → p*D ∣ 4^j-1 → (2*p)^S.card*D < M →
    (∃ l : ℕ, l.Prime ∧ 3 < l ∧ l ∣ D) →
    (∀ l : ℕ, l.Prime → 3 < l → l ∣ D →
      (∃ f : ℕ, 1 < f ∧ f ∣ j ∧ 2*f ∣ l-1) ∧
      ∃ q ∈ S, (∀ i < p, (j:ZMod q)^(D/l) ≠ 2^i ∧ (j:ZMod q)^(D/l) ≠ -(2^i)) ∧
        ∀ e : ℕ, l^e ∣ D → 2*p*l^e ∣ q-1 ∧ (l^e)^3 < M) →
    (∀ q ∈ S, let a := (q-1)/(2*p)
              let d := a.gcd D
              ∃ i < p, ((2*a+1:ℕ):ZMod q)^d=(a:ZMod q)^d*2^i ∨
                ((2*a+1:ℕ):ZMod q)^d= -((a:ZMod q)^d*2^i)) → False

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

lemma local_exponent {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (qd : q ∣ 2^p-1) (pd : 2*p ∣ q-1) (pe : 2*p ∣ 2^p-2) (_xp : 0 < x)
    (hx : x^(2^p-2) ≡ 1 [MOD 2^p-1]) :
    let a := (q-1)/(2*p)
    let H := (2^p-2)/(2*p)
    x^(2*p*(a.gcd H)) ≡ 1 [MOD q] := by
  have h4 : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  let _ : Fact q.Prime := ⟨hq⟩
  have h := hx.of_dvd qd
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at h
  have nz : (x:ZMod q) ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : 2^p-2 ≠ 0)] at h
    exact zero_ne_one h
  dsimp only
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,← Nat.gcd_mul_left,
    Nat.mul_div_cancel' pd,Nat.mul_div_cancel' pe,← orderOf_dvd_iff_pow_eq_one]
  exact Nat.dvd_gcd (ZMod.orderOf_dvd_card_sub_one nz) (orderOf_dvd_iff_pow_eq_one.mpr h)

lemma double_fermat {p : ℕ} (hp : p.Prime) (po : Odd p) : 2*p ∣ 2^p-2 := by
  have h1 := Nat.ModEq.pow_card_sub_one_eq_one hp (Nat.coprime_two_left.mpr po)
  have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp h1.symm
  rw [show 2^p-2=2*(2^(p-1)-1) by
    rw [Nat.mul_sub_left_distrib,← pow_succ',Nat.sub_add_cancel hp.pos,mul_one]]
  exact Nat.mul_dvd_mul_left 2 h

lemma local_order {p q j : ℕ} (hp : p.Prime) (po : Odd p) (hq : q.Prime)
    (qd : q ∣ 2^p-1) (pd : 2*p ∣ q-1) (jp : 0 < j)
    (hj : j^(2^p-2) ≡ 1 [MOD 2^p-1]) :
    let d := orderOf ((j:ZMod q)^(2*p))
    0 < d ∧ Odd d ∧ d ∣ (q-1)/(2*p) ∧ d ∣ (2^p-2)/(2*p) ∧
      (∀ c : ℕ, d ∣ c ↔ ∃ i < p, (j:ZMod q)^c=2^i ∨ (j:ZMod q)^c= -(2^i)) := by
  have pe := double_fermat hp po
  have h := local_exponent hp hq qd pd pe jp hj
  have dp : 0 < 2*p := Nat.mul_pos (by decide) hp.pos
  have he : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have dg : orderOf ((j:ZMod q)^(2*p)) ∣ ((q-1)/(2*p)).gcd ((2^p-2)/(2*p)) := by
    rw [orderOf_dvd_iff_pow_eq_one,← pow_mul]
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at h
    exact h
  have de := dg.trans (Nat.gcd_dvd_right _ _)
  have pos : 0 < (2^p-2)/(2*p) := Nat.div_pos (Nat.le_of_dvd (by omega) pe) dp
  have odd : Odd ((2^p-2)/(2*p)) := by
    apply Nat.odd_iff.mpr
    have d4 : 4 ∣ 2^p := pow_dvd_pow 2 hp.two_le
    have no : ¬ 2 ∣ (2^p-2)/(2*p) := by
      rintro ⟨k,hk⟩
      have eq := Nat.mul_div_cancel' pe
      rw [hk,show 2*p*(2*k) = 4*(p*k) by ring] at eq
      omega
    omega
  refine ⟨Nat.pos_of_dvd_of_pos de pos,odd.of_dvd_nat de,dg.trans (Nat.gcd_dvd_left _ _),de,?_⟩
  intro c
  rw [← signed_root hp hq po qd,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,
    orderOf_dvd_iff_pow_eq_one,←pow_mul]

-- For each prime l dividing the lcm, one factor needs the entire l-part.
lemma exact_multiple {S : Finset ℕ} {h : ℕ → ℕ} (pos : ∀ q ∈ S, 0 < h q)
    {l : ℕ} (hl : l.Prime) (ld : l ∣ S.lcm h) :
    ∃ q ∈ S, ¬ h q ∣ S.lcm h / l ∧ (∀ e : ℕ, l^e ∣ S.lcm h → l^e ∣ h q) := by
  have dp := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun q m => (pos q m).ne'))
  have no : ¬ S.lcm h ∣ S.lcm h / l := by
    have dh := Nat.div_pos (Nat.le_of_dvd dp ld) hl.pos
    exact fun t => (Nat.div_lt_self dp hl.one_lt).not_ge (Nat.le_of_dvd dh t)
  have bad : ∃ q ∈ S, ¬ h q ∣ S.lcm h / l := by
    by_contra! x
    exact no (Finset.lcm_dvd x)
  obtain ⟨q,m,t⟩ := bad
  obtain ⟨u,hu⟩ := (show h q ∣ S.lcm h from Finset.dvd_lcm m)
  have cp : l.Coprime u := hl.coprime_iff_not_dvd.mpr (by
    intro y
    apply t
    rw [Nat.dvd_div_iff_mul_dvd ld,hu,mul_comm l]
    exact Nat.mul_dvd_mul_left _ y)
  refine ⟨q,m,t,?_⟩
  intro e he
  rw [hu] at he
  exact (cp.pow_left e).dvd_of_dvd_mul_right he

lemma essential {p j : ℕ} (hp : p.Prime) (po : Odd p)
    (jp : 0 < j) (hj : j^(2^p-2) ≡ 1 [MOD 2^p-1])
    (fq : ∀ q ∈ (2^p-1).primeFactors, 2*p ∣ q-1) :
    let S := (2^p-1).primeFactors
    let h := fun q : ℕ => orderOf ((j:ZMod q)^(2*p))
    let D := S.lcm h
    0 < D ∧ D ∣ (2^p-2)/(2*p) ∧ (∀ q ∈ S, h q ∣ D) ∧
      (∀ l : ℕ, l.Prime → l ∣ D → ∃ q ∈ S,
        (∀ i < p, (j:ZMod q)^(D/l) ≠ 2^i ∧ (j:ZMod q)^(D/l) ≠ -(2^i)) ∧
        ∀ e : ℕ, l^e ∣ D → 2*p*l^e ∣ q-1) := by
  intro S h D
  have prop := fun q (m : q ∈ S) => local_order hp po (Nat.prime_of_mem_primeFactors m)
    (Nat.dvd_of_mem_primeFactors m) (fq q m) jp hj
  have ps : ∀ q ∈ S, 0 < h q := fun q m => (prop q m).1
  refine ⟨Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun q m => (ps q m).ne')),
    Finset.lcm_dvd (fun q m => (prop q m).2.2.2.1),fun q m => Finset.dvd_lcm m,?_⟩
  intro l hl ld
  obtain ⟨q,m,n,b⟩ := exact_multiple ps hl ld
  obtain ⟨_,_,t,_,a⟩ := prop q m
  refine ⟨q,m,?_,fun e he => (Nat.dvd_div_iff_mul_dvd (fq q m)).mp ((b e he).trans t)⟩
  intro i hi
  exact ⟨fun x => n ((a _).mpr ⟨i,hi,Or.inl x⟩),fun x => n ((a _).mpr ⟨i,hi,Or.inr x⟩)⟩

lemma four_power {p j : ℕ} (eq : p=2*j+1) :
    2^p-2=2*(4^j-1) := by
  have := Nat.one_le_pow j 4 (by decide)
  rw [eq,pow_succ,pow_mul]
  norm_num
  omega

lemma three_power {j k : ℕ} (jp : 0 < j) (dvd : 3^k ∣ 4^j-1) : 3^k ∣ 3*j := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have lte := padicValNat.pow_sub_pow (by decide : Odd 3) (by decide : 1 < 4) (by decide)
    (by decide) jp.ne'
  rw [one_pow] at lte
  have big : 1 < 4^j := Nat.one_lt_pow jp.ne' (by decide)
  rw [padicValNat_dvd_iff_le (show 4^j-1 ≠ 0 by omega),lte] at dvd
  rwa [padicValNat_dvd_iff_le (by positivity),padicValNat.mul (by decide) jp.ne']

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

lemma ratio_root {p q a d : ℕ} (hp : p.Prime) (op : Odd p) (hq : q.Prime)
    (qd : q ∣ 2^p-1) (qa : q = 2*p*a+1) :
    ((p-1)/2)^(2*p*d) ≡ 1 [MOD q] ↔
    ∃ i < p, ((2*a+1:ℕ):ZMod q)^d=(a:ZMod q)^d*2^i ∨
             ((2*a+1:ℕ):ZMod q)^d= -((a:ZMod q)^d*2^i) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let x := (((p-1)/2:ℕ):ZMod q)
  let y := ((2*a+1:ℕ):ZMod q)
  have j : 2*((p-1)/2)+1=p := by have := Nat.odd_iff.mp op; omega
  have pa : 0 < a := by by_contra! h; rw [show a=0 by omega,mul_zero,zero_add] at qa; exact hq.ne_one qa
  have an : (a:ZMod q) ≠ 0 := by
    intro e
    have := Nat.le_of_dvd pa ((ZMod.natCast_eq_zero_iff _ _).mp e)
    nlinarith [hp.two_le]
  have ty : y= -(2^2*x*a) := by
    have eq : (2*a+1)+2^2*((p-1)/2)*a=q := by rw [qa]; linear_combination 2*a*j
    have e := (ZMod.natCast_eq_zero_iff _ q).mpr (show q ∣ (2*a+1)+2^2*((p-1)/2)*a by rw [eq])
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e
    exact eq_neg_of_add_eq_zero_left e
  have gen := two_generator hp hq qd
  have pm : (-1:ZMod q)^(2*p*d)=1 :=
    (show Even (2*p*d) by exact even_iff_two_dvd.mpr (by rw [mul_assoc]; exact dvd_mul_right _ _)).neg_one_pow
  have tz : (2:ZMod q)^(2*p*d)=1 := by
    rw [mul_comm 2 p,mul_assoc,pow_mul,gen.pow_eq_one,one_pow]
  have eq : y^(2*p*d) = x^(2*p*d)*(a:ZMod q)^(2*p*d) := by
    rw [ty,←neg_one_mul,mul_pow,pm,one_mul,mul_pow,mul_pow,←pow_mul,mul_comm 2,pow_mul,tz,one_pow,one_mul]
  have L : x^(2*p*d)=1 ↔ ((y/(a:ZMod q))^(2*p*d)=1) := by
    rw [div_pow,eq,mul_div_cancel_right₀ _ (pow_ne_zero _ an)]
  have T : ∀ z : ZMod q, z^(2*p*d)=1 ↔ ∃ i < p, z^d=2^i ∨ z^d= -(2^i) := by
    intro z
    have u := signed_root (x:=z.val) (d:=d) hp hq op qd
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,ZMod.natCast_zmod_val] at u
    exact u
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
  change x^(2*p*d)=1 ↔ _
  rw [L,T,div_pow]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  rw [div_eq_iff (pow_ne_zero _ an),div_eq_iff (pow_ne_zero _ an),neg_mul,
      mul_comm (2^i : ZMod q)]

lemma multiplier_test {p D : ℕ} (hp : p.Prime) (pl : 300 < p) (po : Odd p)
    (hj : ((p-1)/2)^(2^p-2) ≡ 1 [MOD 2^p-1])
    (fq : ∀ q ∈ (2^p-1).primeFactors, 2*p ∣ q-1)
    (all : ∀ q ∈ (2^p-1).primeFactors, orderOf ((((p-1)/2:ℕ):ZMod q)^(2*p)) ∣ D) :
    ∀ q ∈ (2^p-1).primeFactors,
      let a := (q-1)/(2*p)
      let d := a.gcd D
      ∃ i < p, ((2*a+1:ℕ):ZMod q)^d=(a:ZMod q)^d*2^i ∨
               ((2*a+1:ℕ):ZMod q)^d= -((a:ZMod q)^d*2^i) := by
  intro q m a d
  have pq := Nat.prime_of_mem_primeFactors m
  have qd := Nat.dvd_of_mem_primeFactors m
  have qa : q=2*p*a+1 := by
    unfold a
    rw [Nat.mul_div_cancel' (fq q m),Nat.sub_add_cancel pq.pos]
  obtain ⟨_,_,ha,_,ux⟩ := local_order hp po pq qd (fq q m) (by omega) hj
  exact (ratio_root (d:=d) hp po pq qd qa).mp
    ((signed_root hp pq po qd).mpr ((ux d).mp (Nat.dvd_gcd ha (all q m))))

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

-- A collision in a rectangle of exponents gives one nonzero difference or
-- sum divisible by every factor with the same index and sign.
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

lemma signed_cover_bound {p b r s : ℕ} (hp : 1 < p) (hb : 1 < b) (ho : Odd b)
    (area : p < (r+1)*(s+1)) (sq : Squarefree (2^p-1)) (I : Finset (ℕ × ℤ))
    (sig : ∀ v ∈ I, v.2^2=1)
    (cov : ∀ q ∈ (2^p-1).primeFactors, ∃ v ∈ I, (b:ZMod q)=v.2*2^v.1) :
    2^p-1 < (2^(r+1)*b^s)^I.card := by
  have high : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  choose! w pos lt spec using fun v hv => sign_witness (by omega : 0 < p) hb ho area v.1 v.2 (sig v hv)
  have ne : I.Nonempty := by
    obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (by omega : 2^p-1 ≠ 1)
    obtain ⟨i,h,_⟩ := cov q (Nat.mem_primeFactors.mpr ⟨hq,d,by omega⟩)
    exact ⟨i,h⟩
  have dv : 2^p-1 ∣ ∏ i ∈ I, w i := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree sq]
    apply Finset.prod_primes_dvd
    · exact fun q hq => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hq)
    · intro q hq
      obtain ⟨i,hi,t⟩ := cov q hq
      exact (spec i hi q (Nat.dvd_of_mem_primeFactors hq) t).trans (dvd_prod_of_mem _ hi)
  have strict := Finset.prod_lt_prod_of_nonempty (s:=I) (fun i hi => pos i hi) (fun i hi => lt i hi) ne
  rw [Finset.prod_const] at strict
  exact (Nat.le_of_dvd (Finset.prod_pos (fun i hi => pos i hi)) dv).trans_lt strict

lemma signed_cover {p j D : ℕ} (hp : p.Prime) (po : Odd p)
    (jp : 1 < j) (jo : Odd j) (sq : Squarefree (2^p-1))
    (hj : j^(2^p-2) ≡ 1 [MOD 2^p-1])
    (fq : ∀ q ∈ (2^p-1).primeFactors, 2*p ∣ q-1)
    (dp : 0 < D)
    (mult : ∀ q ∈ (2^p-1).primeFactors, orderOf ((j:ZMod q)^(2*p)) ∣ D) :
    ∃ I : Finset (ℕ × ℤ), (∀ v ∈ I, v.1 < p ∧ v.2^2=1) ∧ I.card ≤ (2^p-1).primeFactors.card ∧
      (∀ q ∈ (2^p-1).primeFactors, ∃ v ∈ I, (j:ZMod q)^D=v.2*2^v.1) ∧
      (∀ v ∈ I, ∃ q ∈ (2^p-1).primeFactors, (j:ZMod q)^D=v.2*2^v.1) ∧
      ∀ r s : ℕ, p < (r+1)*(s+1) → 2^p-1 < (2^(r+1)*j^(D*s))^I.card := by
  let S := (2^p-1).primeFactors
  have each (q : ℕ) (m : q ∈ S) :
      ∃ v : ℕ × ℤ, (v.1 < p ∧ v.2^2=1) ∧ (j:ZMod q)^D=v.2*2^v.1 := by
    have pq := Nat.prime_of_mem_primeFactors m
    have qd := Nat.dvd_of_mem_primeFactors m
    obtain ⟨_,_,_,_,f⟩ := local_order hp po pq qd (fq q m) (by omega) hj
    obtain ⟨i,l,h|h⟩ := (f D).mp (mult q m)
    · exact ⟨(i,1),⟨l,by norm_num⟩,by simpa using h⟩
    · exact ⟨(i,-1),⟨l,by norm_num⟩,by simpa using h⟩
  choose! f spec val using each
  let I := S.image f
  have sub : ∀ v ∈ I, v.1 < p ∧ v.2^2=1 := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact spec q hq
  have cov : ∀ q ∈ S, ∃ v ∈ I, (j:ZMod q)^D=v.2*2^v.1 :=
    fun q hq => ⟨f q,mem_image_of_mem f hq,val q hq⟩
  refine ⟨I,sub,card_image_le,cov,?_,?_⟩
  · intro v mv
    obtain ⟨q,m,rfl⟩ := mem_image.mp mv
    exact ⟨q,m,val q m⟩
  intro r s area
  have sz := signed_cover_bound hp.one_lt (Nat.one_lt_pow dp.ne' jp)
    jo.pow area sq I (fun i hi => (sub i hi).2) (by simpa only [Nat.cast_pow] using cov)
  rwa [← pow_mul] at sz

-- Use the rectangle of height 2c for a cover by c signed residues.
lemma dispersion {p j D L c : ℕ} (hp : 1 < p) (hD : 0 < D) (hl : 1 < L) (jL : j ≤ 2^L)
    (bound : ∀ r s : ℕ, p < (r+1)*(s+1) → 2^p-1 < (2^(r+1)*j^(D*s))^c) :
    p < 4*D*L*c^2 := by
  have sz (r s : ℕ) (a : p < (r+1)*(s+1)) : p ≤ (r+1+L*(D*s))*c := by
    have b := bound r s a
    have hi := Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^(r+1))
      (Nat.pow_le_pow_left jL (D*s))) c
    rw [←pow_mul,←pow_add,←pow_mul] at hi
    by_contra! no
    have w := (b.trans_le hi).trans_le (Nat.pow_le_pow_right (by decide) (show (r+1+L*(D*s))*c ≤ p-1 by omega))
    have x : 2^p=2^(p-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
    omega
  have cp : 0 < c := by
    by_contra! h
    have t := sz p 0 (by omega)
    rw [show c=0 by omega,mul_zero] at t
    omega
  let r := p/(2*c)
  let s := 2*c-1
  have eq : s+1=2*c := by unfold s; omega
  have upper := Nat.div_mul_le_self p (2*c)
  have low := sz r s (by rw [eq]; exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*c)).mp (Nat.lt_succ_self _))
  have u : 2*(r*c) ≤ p := by simpa [r,mul_assoc,mul_left_comm,mul_comm] using upper
  have v : 2 ≤ L*D := (show 2 ≤ L from hl).trans (Nat.le_mul_of_pos_right _ hD)
  have w := Nat.mul_le_mul_right c v
  have z : 2*((r+1+L*(D*s))*c) + 2*(L*D*c) = 2*(r*c)+2*c + 4*D*L*c^2 := by
    linear_combination 2*L*D*c*eq
  omega

lemma exp_estimate {p : ℕ} (hp : 4423 ≤ p) :
    (p-1)/2 ≤ 2^(p/360) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p < 4783
    · have g : 2^12 ≤ 2^(p/360) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have b := ih (p-360) (by omega) (by omega)
    rw [show p/360=(p-360)/360+1 by omega,pow_succ]
    omega

lemma growth {p D c : ℕ} (hp : 4423 ≤ p) (hd : 0 < D)
    (bound : ∀ r s : ℕ, p < (r+1)*(s+1) → 2^p-1 < (2^(r+1)*((p-1)/2)^(D*s))^c) :
    90 < D*c^2 ∧ ∀ L : ℕ, 1 < L → (p-1)/2 ≤ 2^L → p < 4*D*L*c^2 := by
  have g := fun L hL l => dispersion (by omega : 1 < p) hd (L:=L) hL l bound
  refine ⟨?_,g⟩
  have b := g (p/360) (by omega) (exp_estimate hp)
  by_contra! small
  have t := Nat.mul_le_mul_left (4*(p/360)) small
  rw [show 4*D*(p/360)*c^2=4*(p/360)*(D*c^2) by ring] at b
  omega

lemma class_sizes {p D c : ℕ} (hp : 4423 ≤ p) (hd : D=1 ∨ D=3)
    (bound : ∀ r s : ℕ, p < (r+1)*(s+1) → 2^p-1 < (2^(r+1)*((p-1)/2)^(D*s))^c) :
    (D=1 → 10 ≤ c) ∧ 6 ≤ c ∧ ∀ L : ℕ, 1 < L → (p-1)/2 ≤ 2^L → p < 4*D*L*c^2 := by
  obtain ⟨gt,all⟩ := growth hp (by omega : 0 < D) bound
  refine ⟨?_,?_,all⟩
  · intro e
    subst D
    by_contra! low
    nlinarith
  by_contra! low
  have := Nat.mul_le_mul (show D ≤ 3 by omega) (Nat.pow_le_pow_left (show c ≤ 5 by omega) 2)
  omega

lemma global_bound {p j : ℕ} (hp : p.Prime) (po : Odd p) (sq : Squarefree (2^p-1))
    (jp : 0 < j) (hj : j^(2^p-2) ≡ 1 [MOD 2^p-1])
    (fq : ∀ q ∈ (2^p-1).primeFactors, 2*p ∣ q-1) :
    let S := (2^p-1).primeFactors
    let h := fun q : ℕ => orderOf ((j:ZMod q)^(2*p))
    let D := S.lcm h
    (2*p)^S.card*D < 2^p-1 := by
  intro S h D
  let a := fun q : ℕ => (q-1)/(2*p)
  have da : D ∣ ∏ q ∈ S, a q := by
    apply Finset.lcm_dvd
    intro q m
    have pr := local_order hp po (Nat.prime_of_mem_primeFactors m)
      (Nat.dvd_of_mem_primeFactors m) (fq q m) jp hj
    exact pr.2.2.1.trans (dvd_prod_of_mem a m)
  have sz : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have ne : S.Nonempty := by
    obtain ⟨q,pq,qd⟩ := Nat.exists_prime_and_dvd (by omega : 2^p-1 ≠ 1)
    exact ⟨q,Nat.mem_primeFactors.mpr ⟨pq,qd,by omega⟩⟩
  have ap : ∀ q ∈ S, 0 < a q := by
    intro q m
    have qp := (Nat.prime_of_mem_primeFactors m).one_lt
    exact Nat.div_pos (Nat.le_of_dvd (by omega) (fq q m)) (Nat.mul_pos (by decide) hp.pos)
  have diff : ∏ q ∈ S, (2*p*a q) < ∏ q ∈ S, q := by
    apply Finset.prod_lt_prod_of_nonempty _ _ ne
    · exact fun q m => Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) (ap q m)
    · intro q m
      have qp := (Nat.prime_of_mem_primeFactors m).one_lt
      unfold a
      rw [Nat.mul_div_cancel' (fq q m)]
      omega
  rw [prod_mul_distrib,prod_const,Nat.prod_primeFactors_of_squarefree sq] at diff
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Finset.prod_pos ap) da)).trans_lt diff

-- The prime-power cube estimate below adapts my earlier argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382596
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

lemma cube_slope {X h a c w : ℕ}
    (hx : Even X) (ha : 0 < a) (hc : 0 < c) (hp : 3 ≤ a*c)
    (eq : X^2 = 1 + h*(a+c) + 2*h^2*(a*c))
    (hw : X = h*w+1 ∨ X+1 = h*w) : h ≤ 4*(a*c) := by
  by_contra! hh
  have h2 : 2 ≤ h := by omega
  have sp : a+c ≤ a*c+1 := by nlinarith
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
  have bound : a+c+2*w < h := by omega
  rcases hw with e|e
  · have d : a+c+h*(2*(a*c))=2*w+h*w^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < h)
      rw [e] at eq
      nlinarith
    have y : a+c=2*w := by
      apply Nat.ModEq.eq_of_lt_of_lt _ (by omega : a+c < h) (by omega)
      change (a+c)%h=2*w%h
      simpa only [Nat.add_mul_mod_self_left] using congrArg (· % h) d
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
    rw [Nat.mod_eq_of_lt bound] at y
    omega

lemma cube_factored {X h a c : ℕ}
    (hx : Even X) (ha : 0 < a) (hc : 0 < c) (hp : 3 ≤ a*c)
    (eq : 2*X^2=(1+2*h*a)*(1+2*h*c)+1)
    (hw : h ∣ X-1 ∨ h ∣ X+1) (xp : 0 < X) :
    h^3 < (1+2*h*a)*(1+2*h*c) := by
  have s : X^2=1+h*(a+c)+2*h^2*(a*c) := by nlinarith
  have low : h ≤ 4*(a*c) := by
    rcases hw with ⟨w,e⟩|⟨w,e⟩
    · exact cube_slope (w := w) hx ha hc hp s (.inl (by omega))
    · exact cube_slope (w := w) hx ha hc hp s (.inr e)
  nlinarith [Nat.mul_le_mul_left (h^2) low]

lemma cube_local {j k q r h : ℕ} (hj : 0 < j) (hk : k=2*j+1)
    (hq : q.Prime) (hr : 1 < r) (hm : 2^k-1=q*r)
    (ho : Odd h) (hd : h ∣ (q-1).gcd (r-1)) (hw : h ∣ 2^j-1 ∨ h ∣ 2^j+1) :
    h^3 < 2^k-1 := by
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
  have ap : 0 < a := Nat.pos_of_mul_pos_left (by omega : 0 < 2*h*a)
  have cp' : 0 < c := Nat.pos_of_mul_pos_left (by omega : 0 < 2*h*c)
  have mult : 3 ≤ a*c := by
    rw [mul_assoc] at ha hc
    rcases qr8 with u|u
    · have x : 4 ∣ a := (cp.pow_left 2).dvd_of_dvd_mul_left (show 4 ∣ h*a by omega)
      exact le_trans (by omega : 3 ≤ a) (Nat.le_mul_of_pos_right a cp')
    · have x : 4 ∣ c := (cp.pow_left 2).dvd_of_dvd_mul_left (show 4 ∣ h*c by omega)
      exact le_trans (by omega : 3 ≤ c) (Nat.le_mul_of_pos_left c ap)
  have eq : 2*(2^j)^2=2^k := by rw [← pow_mul,mul_comm j, hk,pow_succ',mul_comm]
  have ht : 2^k-1=(1+2*h*a)*(1+2*h*c) := by
    rw [hm,show 1+2*h*a=q by omega,show 1+2*h*c=r by omega]
  rw [ht]
  exact cube_factored (even_iff_two_dvd.mpr (dvd_pow_self 2 hj.ne')) ap cp' mult
    (by omega) hw (by positivity)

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

lemma cube_prime_power {k q r p e : ℕ} (hk : 2 < k) (odd : Odd k) (hq : q.Prime)
    (hr : 1 < r) (hm : 2^k-1=q*r) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p^e ∣ (q-1).gcd (2^k-2)) : (p^e)^3 < 2^k-1 := by
  obtain ⟨j,hj⟩ := odd
  have xp : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
  have eq : 2^k=2*(2^j)^2 := by rw [hj,← pow_mul,mul_comm j,pow_succ']
  have sign := sign_of_prime_power hp hp2 xp
    (show p^e ∣ 2*((2^j)^2-1) by
      rw [Nat.mul_sub, mul_one,← eq]
      exact hd.trans (Nat.gcd_dvd_right _ _))
  have adj := gcd_complement (q:=q) (r:=r) (e:=1) hq hr (by rwa [pow_one] : 2^k-1=q^1*r)
  rw [show 2^k-1-1=2^k-2 by omega] at adj
  rw [adj] at hd
  exact cube_local (by omega : 0 < j) hj hq hr hm (hp.odd_of_ne_two hp2).pow hd sign

lemma supported_prime {p j D : ℕ} (pl : 4423 ≤ p) (eq : p=2*j+1)
    (hn : ¬ (2^p-1).Prime) (de : p*D ∣ 4^j-1)
    (ess : ∀ l : ℕ, l.Prime → l ∣ D → ∃ q ∈ (2^p-1).primeFactors,
        (∀ i < p, (j:ZMod q)^(D/l) ≠ 2^i ∧ (j:ZMod q)^(D/l) ≠ -(2^i)) ∧
        ∀ e : ℕ, l^e ∣ D → 2*p*l^e ∣ q-1)
    (l : ℕ) (hl : l.Prime) (ll : 3 < l) (ld : l ∣ D) :
    (∃ f : ℕ, 1 < f ∧ f ∣ j ∧ 2*f ∣ l-1) ∧
    ∃ q ∈ (2^p-1).primeFactors,
      (∀ i < p, (j:ZMod q)^(D/l) ≠ 2^i ∧ (j:ZMod q)^(D/l) ≠ -(2^i)) ∧
      ∀ e : ℕ, l^e ∣ D → 2*p*l^e ∣ q-1 ∧ (l^e)^3 < 2^p-1 := by
  have dd := (dvd_mul_left D p).trans de
  obtain ⟨q,m,miss,mult⟩ := ess l hl ld
  refine ⟨projected_order (by omega) hl ll (ld.trans dd),q,m,miss,?_⟩
  intro e he
  obtain ⟨r,hr⟩ := Nat.dvd_of_mem_primeFactors m
  have hq := Nat.prime_of_mem_primeFactors m
  have rp : 1 < r := by
    have h4 : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ p)
    have pos := Nat.pos_of_mul_pos_left (by omega : 0 < q*r)
    by_contra! x
    rw [show r=1 by omega,mul_one] at hr
    exact hn (hr.symm ▸ hq)
  have a := mult e he
  have b : l^e ∣ 2^p-2 := by
    rw [four_power eq]
    exact dvd_mul_of_dvd_right (he.trans dd) _
  exact ⟨a,cube_prime_power (by omega) ⟨j,eq⟩ hq rp hr hl (by omega)
    (Nat.dvd_gcd ((dvd_mul_left (l^e) (2*p)).trans a) b)⟩

-- Check the initial range by iterated squaring in blocks of 64.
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
lemma orbit_interval1 : ∀ u : Fin 475,
    let k := 303 + 4*u.val
    let j := (k-1)/2
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] j) = (j^2)%N → k=607 ∨ k=1279 := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_interval2 : ∀ u : Fin 140,
    let k := 2203 + 4*u.val
    let j := (k-1)/2
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] j) = (j^2)%N → k=2203 := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_interval3 : ∀ u : Fin 140,
    let k := 2763 + 4*u.val
    let j := (k-1)/2
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] j) = (j^2)%N → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_interval4 : ∀ u : Fin 140,
    let k := 3323 + 4*u.val
    let j := (k-1)/2
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] j) = (j^2)%N → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_interval5 : ∀ u : Fin 135,
    let k := 3883 + 4*u.val
    let j := (k-1)/2
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] j) = (j^2)%N → False := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma pass_prime {k : ℕ} (ok : k=607 ∨ k=1279 ∨ k=2203) : (2^k-1).Prime := by
  rcases ok with rfl|rfl|rfl
  · exact lucas_lehmer_sufficiency 607 (by decide) (by unfold LucasLehmerTest; decide +kernel)
  · exact lucas_lehmer_sufficiency 1279 (by decide) (by unfold LucasLehmerTest; decide +kernel)
  · exact lucas_lehmer_sufficiency 2203 (by decide) (by unfold LucasLehmerTest; decide +kernel)

lemma initial_range {p : ℕ} (pl : 300 < p) (ph : p < 4423) (pm : p%4=3)
    (pd : p ∣ 2^p-2) (hj : ((p-1)/2)^(2^p-2) ≡ 1 [MOD 2^p-1]) : (2^p-1).Prime := by
  have step := orbit (by omega) hj
  apply pass_prime
  by_cases h0 : p < 2203
  · have u := orbit_interval1 ⟨(p-303)/4,by omega⟩
    simp only [show 303+4*((p-303)/4)=p by omega] at u
    have pass := u pd step
    exact pass.imp_right Or.inl
  by_cases h1 : p < 2763
  · have u := orbit_interval2 ⟨(p-2203)/4,by omega⟩
    simp only [show 2203+4*((p-2203)/4)=p by omega] at u
    have pass := u pd step
    exact .inr (.inr pass)
  by_cases h2 : p < 3323
  · have u := orbit_interval3 ⟨(p-2763)/4,by omega⟩
    simp only [show 2763+4*((p-2763)/4)=p by omega] at u
    have pass := u pd step
    contradiction
  by_cases h3 : p < 3883
  · have u := orbit_interval4 ⟨(p-3323)/4,by omega⟩
    simp only [show 3323+4*((p-3323)/4)=p by omega] at u
    have pass := u pd step
    contradiction
  have u := orbit_interval5 ⟨(p-3883)/4,by omega⟩
  simp only [show 3883+4*((p-3883)/4)=p by omega] at u
  have pass := u pd step
  contradiction

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro ternary other p pl hp _ pm sq hj primes
  let j := (p-1)/2
  let S := (2^p-1).primeFactors
  let D := S.lcm (fun q : ℕ => orderOf ((j:ZMod q)^(2*p)))
  have jp : 1 < j := by unfold j; omega
  have jo : Odd j := Nat.odd_iff.mpr (by unfold j; omega)
  have idx : p=2*j+1 := by unfold j; omega
  have po : Odd p := ⟨j,idx⟩
  have pe := double_fermat hp po
  by_cases small : p < 4423
  · exact initial_range pl small pm ((dvd_mul_left _ _).trans pe) hj
  have big : 4423 ≤ p := by omega
  have factors : ∀ q ∈ S, 2*p ∣ q-1 ∧ (q%8=1 ∨ q%8=7) :=
    fun q m => primes q (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m)
  have fq : ∀ q ∈ S, 2*p ∣ q-1 := fun q m => (factors q m).1
  by_contra composite
  obtain ⟨dp,dd,mult,ess⟩ := essential hp po (show 0 < j by omega) hj fq
  have de : p*D ∣ 4^j-1 := by
    have z : 2*p*D ∣ 2^p-2 := (Nat.dvd_div_iff_mul_dvd pe).mp dd
    rw [mul_assoc,four_power idx] at z
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) z
  by_cases many : ∃ l : ℕ, l.Prime ∧ 3 < l ∧ l ∣ D
  · exact other p big hp pm sq composite factors D dp de
      (global_bound hp po sq (by omega : 0 < j) hj fq)
      many (supported_prime big idx composite de ess) (multiplier_test hp pl po hj fq mult)
  have all3 : ∀ {l : ℕ}, l.Prime → l ∣ D → l=3 := by
    intro l hl ld
    have hl2 := hl.two_le
    have n2 : l ≠ 2 := by
      rintro rfl
      have two := (ld.trans (dvd_mul_left _ p)).trans de
      have four := dvd_pow_self 4 (show j ≠ 0 by omega)
      have pos := Nat.one_le_pow j 4 (by decide)
      omega
    by_contra h
    exact many ⟨l,hl,by omega,ld⟩
  obtain ⟨k,hk⟩ : ∃ k : ℕ, D=3^k := ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd dp.ne' all3⟩
  have dj : 3^k ∣ 3*j := three_power (by omega) (by rw [← hk]; exact (dvd_mul_left D p).trans de)
  have needed : 0 < k → ∃ q ∈ S, 2*p*D ∣ q-1 ∧
      ∀ i < p, (j:ZMod q)^(D/3) ≠ 2^i ∧ (j:ZMod q)^(D/3) ≠ -(2^i) := by
    intro kp
    obtain ⟨q,m,e,f⟩ := ess 3 Nat.prime_three (show 3 ∣ D by rw [hk]; exact dvd_pow_self 3 kp.ne')
    exact ⟨q,m,by rw [hk]; exact f k (show 3^k ∣ D by rw [hk]),e⟩
  obtain ⟨I,sg,le,cov,used,b⟩ := signed_cover hp po jp jo sq hj fq dp mult
  have cut := growth big dp b
  have n1 : D=1 → 10 ≤ I.card := fun eq => (class_sizes big (.inl eq) b).1 eq
  have n3 : D=3 → 6 ≤ I.card := fun eq => (class_sizes big (.inr eq) b).2.1
  have result := ternary p big hp pm sq composite factors k dj
  rw [← hk] at result
  exact result needed I sg cov used le n1 n3 cut.2

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H1_R1_H2_R1

import OMAReductions.R_mo_308886_R2
import Mathlib

/-! Reduction of the mixed Lucas split by the full 2- and p-primary parts of the index.
The quotient excludes orders dividing L/2 or L/p for every prime factor of h.
The resulting opposite signs and the residue 1 modulo three bound the two divisors.
Credit: @para1lel. -/

namespace OMA.R_mo_308886_R2

open OMA.S_mo_308886
open scoped QuadraticAlgebra

theorem quotient_powers {q p j : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hp : p.Prime) (hodd : Odd p) (hpq : p ≠ q) (_hj : 0 < j)
    (hd : (q : ℤ) ∣ P p (P j 4) / P j 4) :
    let a : QuadraticAlgebra (ZMod q) 3 0 := ⟨2, 1⟩
    a ^ (4 * p * j) = 1 ∧ a ^ (2 * p * j) ≠ 1 ∧ a ^ (4 * j) ≠ 1 := by
  let A := QuadraticAlgebra (ZMod q) 3 0
  let a : A := ⟨2, 1⟩
  let c : A := ⟨2, -1⟩
  let x := P j 4
  let y := P p x / x
  change (q : ℤ) ∣ y at hd
  change a ^ (4 * p * j) = 1 ∧ a ^ (2 * p * j) ≠ 1 ∧ a ^ (4 * j) ≠ 1
  have hx : x ≠ 0 := by
    have := (trace_positive j).1
    dsimp [x]
    omega
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨_, v, _, hv⟩ := trace_linearization m x
  have hfactor : P p x = x * ((-1) ^ m * (p : ℤ) + x * v) := by
    rw [hm, hv]
    push_cast
    ring
  have hy : y = (-1) ^ m * (p : ℤ) + x * v :=
    Int.ediv_eq_of_eq_mul_right hx hfactor
  have hprod : P p x = x * y := by rw [hy, ← hfactor]
  have hqx : ¬ (q : ℤ) ∣ x := by
    intro hqx
    have hqd : (q : ℤ) ∣ (-1) ^ m * (p : ℤ) :=
      (dvd_add_left (dvd_mul_of_dvd_left hqx v)).mp (hy ▸ hd)
    have hqp : q ∣ p := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp hqd
    exact hpq (((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one).symm
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨by omega⟩
  have hqzero : (q : A) = 0 := by ext <;> simp [A]
  let : CharP A q := (CharP.charP_iff_prime_eq_zero (R := A) hq).mpr hqzero
  have hac : a * c = 1 := by
    ext <;> norm_num [A, a, c, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hs : a + c = ((4 : ℤ) : A) := by ext <;> norm_num [A, a, c]
  have hpow (n : ℕ) : a ^ n * c ^ n = 1 := by rw [← mul_pow, hac, one_pow]
  have htrace (n : ℕ) : (P n 4 : A) = 0 ↔ a ^ (2 * n) = -1 := by
    rw [cast_trace hs hac, two_mul, pow_add]
    constructor
    · intro hz
      linear_combination a ^ n * hz - hpow n
    · intro hn
      linear_combination c ^ n * hn - a ^ n * hpow n
  have hz : (P p x : A) = 0 := by
    rw [hprod, Int.cast_mul, (CharP.intCast_eq_zero_iff A q y).mpr hd, mul_zero]
  have hsum : a ^ j + c ^ j = (x : A) := (cast_trace hs hac j).symm
  have hcompose : (P p x : A) = (P (p * j) 4 : A) := by
    rw [cast_trace hsum (hpow j), cast_trace hs hac, ← pow_mul, ← pow_mul, mul_comm j p]
  have hneg : a ^ (2 * p * j) = -1 := by
    rw [mul_assoc]
    exact (htrace (p * j)).mp (hcompose ▸ hz)
  refine ⟨?_, hneg.trans_ne (CharP.neg_one_ne_one A q), ?_⟩
  · rw [show 4 * p * j = (2 * p * j) * 2 by ring, pow_mul, hneg]
    norm_num
  · intro hfour
    have hsq : (a ^ (2 * j)) ^ 2 = 1 := by
      rw [← pow_mul, show (2 * j) * 2 = 4 * j by ring, hfour]
    have hsodd : (a ^ (2 * j)) ^ p = a ^ (2 * j) := by
      rw [hm, pow_succ, pow_mul, hsq, one_pow, one_mul]
    have he : a ^ (2 * j) = -1 := by
      rw [← hsodd, ← pow_mul, show (2 * j) * p = 2 * p * j by ring, hneg]
    exact hqx ((CharP.intCast_eq_zero_iff A q x).mp ((htrace j).mpr he))

end OMA.R_mo_308886_R2

namespace LucasPrimary


private theorem ordProj_dvd_orderOf {G : Type*} [Monoid G] {a : G} {L q : ℕ}
    (hL : 0 < L) (hq : q ∣ L) (ha : a ^ L = 1) (haq : a ^ (L / q) ≠ 1) :
    q ^ L.factorization q ∣ orderOf a := by
  obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one ha
  have hprod : orderOf a * c ≠ 0 := hc ▸ hL.ne'
  have horder : orderOf a ≠ 0 := fun h => hprod (by simp [h])
  have hc₀ : c ≠ 0 := fun h => hprod (by simp [h])
  have hqc : ¬ q ∣ c := by
    intro h
    apply haq (orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_div_iff_mul_dvd hq).mpr ?_))
    rw [hc, mul_comm q (orderOf a)]
    exact Nat.mul_dvd_mul_left _ h
  have hfactor : L.factorization q = (orderOf a).factorization q := by
    rw [hc, Nat.factorization_mul horder hc₀, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hqc, add_zero]
  rw [hfactor]
  exact Nat.ordProj_dvd _ _

theorem primaryPart_dvd_orderOf {G : Type*} [Monoid G] {a : G} {L p : ℕ}
    (hL : 0 < L) (hp : Odd p) (h2 : 2 ∣ L) (hpL : p ∣ L)
    (ha : a ^ L = 1) (ha2 : a ^ (L / 2) ≠ 1) (hap : a ^ (L / p) ≠ 1) :
    (fun (L p : ℕ) => 2 ^ L.factorization 2 * p ^ L.factorization p) L p ∣ orderOf a := by
  exact (hp.coprime_two_left.pow (L.factorization 2) (L.factorization p)).mul_dvd_of_dvd_of_dvd
    (ordProj_dvd_orderOf hL h2 ha ha2) (ordProj_dvd_orderOf hL hpL ha hap)

theorem pow_dvd_primaryPart {b u v n k L p : ℕ} (hp : p.Prime)
    (hb : b = 2 ^ u * p ^ v) (hk : L = k * b ^ n) (hL : 0 < L) :
    b ^ n ∣ (fun (L p : ℕ) => 2 ^ L.factorization 2 * p ^ L.factorization p) L p := by
  have hd : b ^ n ∣ L := hk ▸ Nat.dvd_mul_left (b ^ n) k
  simp only [hb, mul_pow, ← pow_mul] at hd ⊢
  exact Nat.mul_dvd_mul
    ((Nat.prime_two.pow_dvd_iff_dvd_ordProj hL.ne').mp
      ((Nat.dvd_mul_right _ _).trans hd))
    ((hp.pow_dvd_iff_dvd_ordProj hL.ne').mp
      ((Nat.dvd_mul_left _ _).trans hd))

theorem primaryPart_dvd {L p : ℕ} (hp : Odd p) : (fun (L p : ℕ) => 2 ^ L.factorization 2 * p ^ L.factorization p) L p ∣ L := by
  exact (hp.coprime_two_left.pow (L.factorization 2) (L.factorization p)).mul_dvd_of_dvd_of_dvd
    (Nat.ordProj_dvd L 2) (Nat.ordProj_dvd L p)

end LucasPrimary

namespace LucasCofactor

/-- A product of prime factors in the subgroup {+1,-1} stays there. -/
theorem sign {M h : ℕ} (hpos : 0 < h)
    (pr : ∀ q, q.Prime → q ∣ h → (q : ZMod M) = 1 ∨ (q : ZMod M) = -1) :
    (h : ZMod M) = 1 ∨ (h : ZMod M) = -1 := by
  induction h using Nat.recOnMul with
  | zero => omega
  | one => exact Or.inl Nat.cast_one
  | prime p hp => exact pr _ hp dvd_rfl
  | mul a b ha hb =>
    have ap : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
    have bp : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
    obtain h|h := ha ap (fun q hq hd => pr q hq (hd.trans (dvd_mul_right a b)))
    all_goals obtain j|j := hb bp (fun q hq hd => pr q hq (hd.trans (dvd_mul_left b a)))
    all_goals simp [Nat.cast_mul,h,j]

/-- If gh+1 is a multiple of M, signs of the two factors must be opposite. -/
theorem opposite {M g h : ℕ} (hd : M ∣ g*h+1)
    (hs : (h : ZMod M) = 1 ∨ (h : ZMod M) = -1) :
    ((g : ZMod M) = -1 ∧ (h : ZMod M) = 1) ∨
    ((h : ZMod M) = -1 ∧ (g : ZMod M) = 1) := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  rcases hs with h1|h1
  · left; refine ⟨?_,h1⟩; rw [h1,mul_one] at hz; linear_combination hz
  · right; refine ⟨h1,?_⟩; rw [h1,mul_neg_one] at hz; linear_combination -hz

private theorem size {M a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hm : (a : ZMod M) = -1) (hp : (b : ZMod M) = 1) : M-1 ≤ a ∧ M+1 ≤ b := by
  have da : M ∣ a+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [hm]; simp)
  have db : M ∣ b-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub (by omega),hp]; simp)
  have := Nat.le_of_dvd (by omega : 0 < a+1) da
  have := Nat.le_of_dvd (by omega : 0 < b-1) db
  omega

theorem square_bound {M g h : ℕ} (hM : 0 < M) (hg : 1 < g) (hh : 1 < h)
    (hd : M ∣ g*h+1) (hs : (h : ZMod M) = 1 ∨ (h : ZMod M) = -1) :
    M^2 ≤ g*h+1 := by
  have calcBound {a b : ℕ} (ha : M-1≤a) (hb : M+1≤b) : M^2≤a*b+1 := by
    have H := Nat.mul_le_mul ha hb
    have hsub : M-1+1=M := by omega
    nlinarith only [H,hsub,congrArg (fun z : ℕ => z*M) hsub]
  rcases opposite hd hs with ⟨hm,hp⟩|⟨hm,hp⟩
  · obtain ⟨x,y⟩ := size hg hh hm hp; exact calcBound x y
  · obtain ⟨x,y⟩ := size hh hg hm hp; simpa only [Nat.mul_comm h g] using calcBound x y
end LucasCofactor

namespace LucasCofactor

theorem bounds {a b M : ℕ} (hb : 1 < b)
    (hat : a%3=1) (hbt : b%3=1) (ht : ¬ 3 ∣ M)
    (hm : (a : ZMod M) = -1) (hp : (b : ZMod M) = 1) :
    (if M%3=1 then 2*M-1 else M-1) ≤ a ∧ 3*M+1 ≤ b := by
  have da : M ∣ a+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [hm]; simp)
  have db : M ∣ b-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub (by omega),hp]; simp)
  obtain ⟨u,hu⟩ := da
  obtain ⟨v,hv⟩ := db
  have hpos : 0 < u := by
    by_contra! h
    have : u=0 := by omega
    simp [this] at hu
  have hpos' : 0 < v := by
    by_contra! h
    have : v=0 := by omega
    rw [this,mul_zero] at hv
    omega
  have hd : 3 ∣ b-1 := by omega
  rw [hv] at hd
  have hv3 : 3 ∣ v := (Nat.prime_three.dvd_mul.mp hd).resolve_left ht
  have hvlo := Nat.mul_le_mul_left M (Nat.le_of_dvd hpos' hv3)
  constructor
  · split_ifs with h
    · have hlo : 2 ≤ u := by
        by_contra! hu'
        have e : u=1 := by omega
        rw [e,mul_one] at hu
        omega
      have := Nat.mul_le_mul_left M hlo
      omega
    · have := Nat.mul_le_mul_left M hpos
      omega
  · omega

end LucasCofactor

/-! Lower bounds on a split composite passing the complementary Lucas quotient. -/
namespace LucasMixedBound
open OMA.S_mo_308886 OMA.R_mo_308886_R2 LucasPrimary

private theorem prime_sign {p j q L : ℕ} (hp : p.Prime) (ho : Odd p) (hL : 4*p*j=L)
    (hj : 0 < j) (hq : q.Prime) (hq3 : 3 < q) (hpq : p ≠ q)
    (hd : (q : ℤ) ∣ P p (P j 4) / P j 4) :
    (q : ZMod ((fun (L p : ℕ) => 2 ^ L.factorization 2 * p ^ L.factorization p) L p)) = 1 ∨ (q : ZMod ((fun (L p : ℕ) => 2 ^ L.factorization 2 * p ^ L.factorization p) L p)) = -1 := by
  let a : QuadraticAlgebra (ZMod q) 3 0 := ⟨2,1⟩
  obtain ⟨h1,h2,hp'⟩ := quotient_powers hq hq3 hp ho hpq hj hd
  have hLp : 0 < L := hL ▸ Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hj
  have half : L/2 = 2*p*j := by rw [← hL,show 4*p*j=(2*p*j)*2 by ring,Nat.mul_div_cancel _ (by decide)]
  have divp : L/p = 4*j := by rw [← hL,show 4*p*j=(4*j)*p by ring,Nat.mul_div_cancel _ hp.pos]
  have hm : (fun (L p : ℕ) => 2 ^ L.factorization 2 * p ^ L.factorization p) L p ∣ orderOf a := primaryPart_dvd_orderOf hLp ho
    ⟨2*p*j,by rw [← hL]; ring⟩ ⟨4*j,by rw [← hL]; ring⟩ (hL ▸ h1) (half ▸ h2) (divp ▸ hp')
  obtain pos|neg := quadratic_period hq hq3 a (by
    ext <;> norm_num [a,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat])
  · left
    have hw := (ZMod.natCast_eq_zero_iff _ _).mpr (hm.trans (orderOf_dvd_of_pow_eq_one pos))
    rw [Nat.cast_sub (by have := hq.two_le; omega),Nat.cast_one] at hw
    exact sub_eq_zero.mp hw
  · right
    have hw := (ZMod.natCast_eq_zero_iff _ _).mpr (hm.trans (orderOf_dvd_of_pow_eq_one neg))
    push_cast at hw
    exact eq_neg_of_add_eq_zero_left hw

private theorem one_mod_three {d : ℕ} (hd : 0 < d) (pr : ∀ q, q.Prime → q ∣ d → q%3=1) : d%3=1 := by
  induction d using Nat.recOnMul with
  | zero => omega
  | one => decide
  | prime q h => exact pr _ h dvd_rfl
  | mul a b ha hb =>
    have ap : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
    have bp : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
    rw [Nat.mul_mod,ha ap (fun q hq h => pr q hq (h.trans (dvd_mul_right a b))),
      hb bp (fun q hq h => pr q hq (h.trans (dvd_mul_left b a)))]

/-- The two-primary and p-primary parts of L must together fit under sqrt L. -/
theorem split_bound {g h L p j : ℕ} (hg : 1 < g) (hh : 1 < h) (he : g*h+1=L)
    (hp : p.Prime) (ho : Odd p) (idx : 4*p*j=L)
    (pr : ∀ q, q.Prime → q ∣ g*h → q%3=1)
    (hd : (h : ℤ) ∣ P p (P j 4) / P j 4) :
    ((fun (L p : ℕ) => 2 ^ L.factorization 2 * p ^ L.factorization p) L p)^2 ≤ L ∧
    (if ((fun (L p : ℕ) => 2 ^ L.factorization 2 * p ^ L.factorization p) L p)%3=1 then 2*((fun (L p : ℕ) => 2 ^ L.factorization 2 * p ^ L.factorization p) L p)-1 else ((fun (L p : ℕ) => 2 ^ L.factorization 2 * p ^ L.factorization p) L p)-1)*
      (3*((fun (L p : ℕ) => 2 ^ L.factorization 2 * p ^ L.factorization p) L p)+1) ≤ g*h := by
  let M := (fun (L p : ℕ) => 2 ^ L.factorization 2 * p ^ L.factorization p) L p
  have hl : 0 < L := by omega
  have hj : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at idx; omega)
  have hpL : p ∣ L := ⟨4*j,by rw [← idx]; ring⟩
  have hML : M ∣ L := primaryPart_dvd ho
  have modg := one_mod_three (by omega : 0 < g) (fun q hq hqg => pr q hq (hqg.trans (dvd_mul_right g h)))
  have modh := one_mod_three (by omega : 0 < h) (fun q hq hqh => pr q hq (hqh.trans (dvd_mul_left h g)))
  have hM₃ : ¬ 3 ∣ M := by
    intro H
    have H' := H.trans hML
    rw [← he] at H'
    have hh' : (g*h)%3=1 := by rw [Nat.mul_mod,modg,modh]
    omega
  have sign : (h : ZMod M)=1 ∨ (h : ZMod M) = -1 := by
    apply LucasCofactor.sign (by omega)
    intro q hq hqh
    have qgh := hqh.trans (dvd_mul_left h g)
    have qm := pr q hq qgh
    have q3 : 3 < q := by have := hq.two_le; omega
    have pq : p ≠ q := by
      rintro rfl
      rw [← he] at hpL
      have := Nat.dvd_add_right qgh |>.mp hpL
      exact hp.ne_one (Nat.dvd_one.mp this)
    exact prime_sign hp ho idx hj hq q3 pq ((Int.natCast_dvd_natCast.mpr hqh).trans hd)
  have hMp : 0 < M := Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp.pos _)
  constructor
  · exact (LucasCofactor.square_bound (M:=M) hMp hg hh (he ▸ hML) sign).trans_eq he
  · rcases LucasCofactor.opposite (M:=M) (he ▸ hML) sign with ⟨hm,hw⟩|⟨hm,hw⟩
    · obtain ⟨x,y⟩ := LucasCofactor.bounds hh modg modh hM₃ hm hw
      exact Nat.mul_le_mul x y
    · obtain ⟨x,y⟩ := LucasCofactor.bounds hg modh modg hM₃ hm hw
      simpa only [Nat.mul_comm h g] using Nat.mul_le_mul x y

end LucasMixedBound

namespace LucasMixedBound
open OMA.S_mo_308886 LucasPrimary

/-- A mixed Lucas split is impossible if a divisor supported on 2 and p
has square at least twice the original base. -/
theorem no_split_of_dominant {k b n p j g h d u v : ℕ}
    (hk : 0 < k) (hb : 0 < b) (hkbound : k < 2^n)
    (hp : p.Prime) (ho : Odd p) (idx : 4*p*j=k*b^n)
    (he : g*h+1=k*b^n) (hg : 1 < g) (hh : 1 < h)
    (pr : ∀ q, q.Prime → q ∣ g*h → q%3=1)
    (hd : d ∣ b) (hdform : d=2^u*p^v) (hdom : 2*b≤d^2) :
    ¬(h : ℤ) ∣ P p (P j 4) / P j 4 := by
  intro hquot
  obtain ⟨hsize,_⟩ := split_bound hg hh he hp ho idx pr hquot
  let L := k*b^n
  have hL : 0 < L := Nat.mul_pos hk (pow_pos hb _)
  obtain ⟨e,hbd⟩ := hd
  have hde : L=(k*e^n)*d^n := by dsimp [L]; rw [hbd,mul_pow]; ring
  have hpow := Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide : 0<2) _) (pow_pos hp.pos _))
    (pow_dvd_primaryPart hp hdform hde hL)
  have hbig := (Nat.mul_lt_mul_of_pos_right hkbound (pow_pos hb n)).trans_le
    (show 2^n*b^n≤(d^n)^2 by rw [← mul_pow,← pow_mul, Nat.mul_comm n 2,pow_mul]; exact Nat.pow_le_pow_left hdom n)
  exact (Nat.not_lt_of_ge hsize) (hbig.trans_le (Nat.pow_le_pow_left hpow 2))

theorem no_split_two_primes {k b n p j g h u v : ℕ}
    (hk : 0 < k) (hb : 2 ≤ b) (hkbound : k < 2^n)
    (hp : p.Prime) (ho : Odd p) (idx : 4*p*j=k*b^n)
    (he : g*h+1=k*b^n) (hg : 1 < g) (hh : 1 < h)
    (pr : ∀ q, q.Prime → q ∣ g*h → q%3=1) (hbform : b=2^u*p^v) :
    ¬(h : ℤ) ∣ P p (P j 4) / P j 4 :=
  no_split_of_dominant hk (by omega) hkbound hp ho idx he hg hh pr dvd_rfl hbform
    (by rw [pow_two]; exact Nat.mul_le_mul_right b hb)

end LucasMixedBound


namespace OMA.R_mo_308886_R2_H2_R1
open OMA.S_mo_308886

def H1 : Prop :=
  ∀ k b n s t p j : ℕ, 0 < k → ¬ 3 ∣ k → k < 2^n → 0 < b → Even b →
    ¬ 3 ∣ b → 2 < n → 3 ≤ s → Odd t → k*b^n = 2^s*t →
    p.Prime → Odd p → p ∣ b → 4*p*j = k*b^n →
    let N := k*b^n-1
    let B := 2^s
    (6*B+1)*(B-1) ≤ N → (Even s → (6*B+1)*(5*B-1) ≤ N) →
    (∀ q : ℕ, q.Prime → q ∣ N → q%3 = 1 ∧ (2*B ∣ q-1 ∨ (B ∣ q+1 ∧ ¬ 2*B ∣ q+1))) →
    (∀ u v : ℕ, u ∣ N → v ∣ N → u < v → u+(B-2) ≤ v) →
    ¬IsSquare (N+1) →
    (∀ x r : ℕ, 2 ≤ r → N+1 = x^r → r=s ∧ r.Prime ∧ Odd r ∧ x ≡ 2 [MOD 2*B]) →
    ∀ g h : ℕ, N = g*h → 1 < g → 1 < h → g.Coprime h →
      let L := k*b^n
      let M := 2^L.factorization 2 * p^L.factorization p
      M%3=1 → (2*M-1)*(3*M+1) ≤ N →
      (∀ d u v : ℕ, d ∣ b → d=2^u*p^v → d^2 < 2*b) →
      (g:ℤ) ∣ P j 4 → ¬(h:ℤ) ∣ P p (P j 4) / P j 4

def H2 : Prop :=
  ∀ k b n s t p j : ℕ, 0 < k → ¬ 3 ∣ k → k < 2^n → 0 < b → Even b →
    ¬ 3 ∣ b → 2 < n → 3 ≤ s → Odd t → k*b^n = 2^s*t →
    p.Prime → Odd p → p ∣ b → 4*p*j = k*b^n →
    let N := k*b^n-1
    let B := 2^s
    (6*B+1)*(B-1) ≤ N → (Even s → (6*B+1)*(5*B-1) ≤ N) →
    (∀ q : ℕ, q.Prime → q ∣ N → q%3 = 1 ∧ (2*B ∣ q-1 ∨ (B ∣ q+1 ∧ ¬ 2*B ∣ q+1))) →
    (∀ u v : ℕ, u ∣ N → v ∣ N → u < v → u+(B-2) ≤ v) →
    ¬IsSquare (N+1) →
    (∀ x r : ℕ, 2 ≤ r → N+1 = x^r → r=s ∧ r.Prime ∧ Odd r ∧ x ≡ 2 [MOD 2*B]) →
    ∀ g h : ℕ, N = g*h → 1 < g → 1 < h → g.Coprime h →
      let L := k*b^n
      let M := 2^L.factorization 2 * p^L.factorization p
      M%3=2 → (M-1)*(3*M+1) ≤ N →
      (∀ d u v : ℕ, d ∣ b → d=2^u*p^v → d^2 < 2*b) →
      (g:ℤ) ∣ P j 4 → ¬(h:ℤ) ∣ P p (P j 4) / P j 4

theorem main : H1 → H2 → OMA.R_mo_308886_R2.H2 := by
  intro h₁ h₂ k b n s t p j hk hk3 hkb hb heven hb3 hn hs ht hst hp ho hpb hj
  dsimp only
  intro hmin hmin' pr gaps sq powers g h hnprod hg hh hcop hshort hquot
  let L := k*b^n
  let M := 2^L.factorization 2 * p^L.factorization p
  have hL : 0 < L := Nat.mul_pos hk (pow_pos hb _)
  have eqL : g*h+1=L := by change L-1=g*h at hnprod; omega
  have primeRes : ∀ q, q.Prime → q ∣ g*h → q%3=1 := by
    intro q hq hd
    exact (pr q hq (hnprod ▸ hd)).1
  have small : ∀ d u v : ℕ, d ∣ b → d=2^u*p^v → d^2 < 2*b := by
    intro d u v hd hform
    by_contra! hdom
    exact LucasMixedBound.no_split_of_dominant hk hb hkb hp ho hj eqL hg hh primeRes hd hform hdom hquot
  obtain ⟨_,hbnd⟩ := LucasMixedBound.split_bound hg hh eqL hp ho hj primeRes hquot
  change (if M%3=1 then 2*M-1 else M-1)*(3*M+1)≤g*h at hbnd
  rw [← hnprod] at hbnd
  have hML : M ∣ L := LucasPrimary.primaryPart_dvd ho
  have not3 : ¬3 ∣ M := fun d => (Nat.prime_three.dvd_mul.mp (d.trans hML)).elim hk3
    (fun db => hb3 (Nat.prime_three.dvd_of_dvd_pow db))
  by_cases pos : M%3=1
  · rw [if_pos pos] at hbnd
    exact h₁ k b n s t p j hk hk3 hkb hb heven hb3 hn hs ht hst hp ho hpb hj hmin hmin' pr gaps sq powers g h hnprod hg hh hcop pos hbnd small hshort hquot
  · rw [if_neg pos] at hbnd
    have other : M%3=2 := by omega
    exact h₂ k b n s t p j hk hk3 hkb hb heven hb3 hn hs ht hst hp ho hpb hj hmin hmin' pr gaps sq powers g h hnprod hg hh hcop other hbnd small hshort hquot
end OMA.R_mo_308886_R2_H2_R1

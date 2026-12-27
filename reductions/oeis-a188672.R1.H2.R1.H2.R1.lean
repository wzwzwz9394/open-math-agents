import OMAReductions.R_oeis_a188672_R1_H2_R1

/-!
A188672 above 12000. In the even exponential branch a fifth-interval
prime power must be an ordinary prime. The proof uses a shortest vector
of the lattice v = zu modulo y and powers in the norm form X²+5Y².
It works for every positive t in 1+5·3^(2t) = 2 y^e.
We also constrain the exponent using the third and eighth intervals.
This is a reduction. All four residual steps remain open.
Research by @qtyan0721 with OpenAI Codex (GPT-6).
-/
namespace OMA.R_oeis_a188672_R1_H2_R1_H2_R1
set_option maxHeartbeats 1700000 in
theorem repeatPower (x b t m u : Nat)
    (h : x ^ b % m = u) (hh : x ^ (b + t) % m = u) (k : Nat) :
    x ^ (b + t*k) % m = u := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_add, Nat.mul_mod, ih, ← h,
      ← Nat.mul_mod, ← Nat.pow_add]
    exact Eq.trans hh h.symm

set_option maxHeartbeats 1700000 in
theorem compose (x e d u m v : Nat) (he : e%d=u)
    (h : x^u%m=v) (hh : x^(u+d)%m=v) : x^e%m=v := by
  have eq : u + d*(e/d) = e := by rw [← he, Nat.mod_add_div]
  exact Eq.trans (congrArg (fun z => x^z%m) eq.symm)
    (repeatPower x u d m v h hh (e/d))

set_option maxHeartbeats 1700000 in
theorem cubeFactors {x : Nat} (h : 9 ≤ x) :
    (x+1)*(x*x+1-x) = x^3+1 ∧
    x*x+1-x + 3*x = (x+1)*(x+1) ∧ 4 < x*x+1-x := by
  have hx := Nat.mul_le_mul_right x h
  have hn := Nat.mul_le_mul_left (x+1) (show x ≤ x*x+1 by omega)
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at hn
  simp only [Nat.mul_sub, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one,
    Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  omega

set_option maxHeartbeats 1700000 in
theorem sqFactors {x : Nat} (h : 8 ≤ x) :
    (x-1)*(x+1)+1=x^2 := by
  have hx := Nat.mul_le_mul_right x h
  simp only [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.pow_succ, Nat.pow_zero]
  omega

set_option maxHeartbeats 1700000 in
theorem powerOfTwo {m a : Nat} (h : 14 ≤ m) (h3 : m%3=2)
    (he : 2^a=m) : ∃ x : Nat, 8 ≤ x ∧ x%2=0 ∧ x^2=2*m := by
  have ha : a%2=1 := by
    have hh := Nat.mod_two_eq_zero_or_one a
    rcases hh with hh | hh
    · have := compose 2 a 2 0 3 1 hh rfl rfl
      omega
    · exact hh
  have hb : 5 ≤ a := by
    by_cases hl : a ≤ 3
    · have he' : 2^a ≤ 8 := Nat.pow_le_pow_right (by decide) hl
      omega
    · omega
  let k := (a+1)/2
  have hk : 3 ≤ k := by unfold k; omega
  refine ⟨2^k, Nat.pow_le_pow_right (show 2 > 0 by decide) hk, ?_, ?_⟩
  · have hd : 2^1 ∣ 2^k := Nat.pow_dvd_pow 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd hd
  · rw [← Nat.pow_mul, show k*2=a+1 by unfold k; omega, Nat.pow_succ, he, Nat.mul_comm]

set_option maxHeartbeats 1700000 in
theorem cubeBase {e : Nat} (h : 4 ≤ e) (hm : e%3=0) :
    ∃ x : Nat, 9 ≤ x ∧ x%3=0 ∧ x^3=3^e := by
  have hk : 2 ≤ e/3 := by omega
  refine ⟨3^(e/3), Nat.pow_le_pow_right (show 3 > 0 by decide) hk, ?_, ?_⟩
  · have hd : 3^1 ∣ 3^(e/3) := Nat.pow_dvd_pow 3 (by omega)
    exact Nat.mod_eq_zero_of_dvd hd
  · rw [← Nat.pow_mul, show e/3*3=e by omega]

set_option maxHeartbeats 1700000 in
theorem fiveCycle (a : Nat) : 5^a%13 ≠ 2 := by
  have hd : a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3 := by omega
  rcases hd with h | h | h | h
  · have := compose 5 a 4 0 13 1 h rfl rfl
    omega
  · have := compose 5 a 4 1 13 5 h rfl rfl
    omega
  · have := compose 5 a 4 2 13 12 h rfl rfl
    omega
  · have := compose 5 a 4 3 13 8 h rfl rfl
    omega

-- A factor too large to divide the multiplier must contain the base prime.
set_option maxHeartbeats 1700000 in
theorem commonBase {q x y c : Nat} (hq : IsPrimePow q)
    (he : x*y=c*q) (hx : c < x) (hy : c < y) :
    ∃ p : Nat, 2 ≤ p ∧ p ∣ x ∧ p ∣ y := by
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have aux : ∀ u v : Nat, u*v=c*p^k → c < u → p ∣ u := by
    intro u v he' hu
    by_cases hd : p ∣ u
    · exact hd
    · have hd' : p^k ∣ u*v := by rw [he', Nat.mul_comm]; exact Nat.dvd_mul_right _ _
      have hv := ((hp.coprime_iff_not_dvd.mpr hd).pow_left k).dvd_of_dvd_mul_left hd'
      obtain ⟨z,rfl⟩ := hv
      rw [Nat.mul_comm (p^k) z, ← Nat.mul_assoc] at he'
      have heq := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos : 0 < p^k) he'
      have hc : 0 < c := by
        have : 0 < x*y := Nat.mul_pos (by omega) (by omega)
        by_cases hz : c = 0
        · rw [he, hz, Nat.zero_mul] at this
          omega
        · omega
      have hle := Nat.le_of_dvd hc (show u ∣ c from ⟨z,heq.symm⟩)
      omega
  exact ⟨p,hp.two_le,aux x y he hx,aux y x (by rw [Nat.mul_comm, he]) hy⟩

set_option maxHeartbeats 1700000 in
theorem extract {p q : Nat} (hp : p.Prime) (hq : IsPrimePow q) (hd : p ∣ q) :
    ∃ k : Nat, 0 < k ∧ p^k=q := by
  obtain ⟨s,k,hs,hk,rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have heq := (Nat.prime_dvd_prime_iff_eq hp hs).mp (hp.dvd_of_dvd_pow hd)
  subst s
  exact ⟨k,hk,rfl⟩

set_option maxHeartbeats 1700000 in
theorem notSimple {p q : Nat} (hp : p.Prime) (hlt : p < q)
    (hq : IsPrimePow q) (hd : p ∣ q) : p^2 ∣ q := by
  obtain ⟨k,hk,he⟩ := extract hp hq hd
  have ht : 2 ≤ k := by
    by_cases h : k=1
    · rw [h, Nat.pow_one] at he
      omega
    · omega
  rw [← he]
  exact Nat.pow_dvd_pow _ ht

set_option maxHeartbeats 1700000 in
theorem noCube {q e c : Nat} (hq : IsPrimePow q)
    (he : 4 ≤ e) (hm : e%3=0) (hc : c ≤ 4) (h : 3^e+1=c*q) : False := by
  obtain ⟨x,hx,h3,heq⟩ := cubeBase he hm
  obtain ⟨hf,hs,hb⟩ := cubeFactors hx
  rw [heq,h] at hf
  obtain ⟨p,hp,ha,hd⟩ := commonBase hq hf (by omega) (by omega)
  have hprod : p ∣ (x+1)*(x+1) := Nat.dvd_mul_right_of_dvd ha _
  have ht : p ∣ 3*x := (Nat.dvd_add_iff_right hd).mpr (by rw [hs]; exact hprod)
  have hu : p ∣ 3*x + 3 := by
    rw [← Nat.mul_succ]
    exact Nat.dvd_mul_left_of_dvd ha _
  have hv : p ∣ 3 := (Nat.dvd_add_iff_right ht).mpr hu
  have hp3 : p=3 := (Nat.prime_three.eq_one_or_self_of_dvd p hv).resolve_left (by omega)
  subst p
  omega

set_option maxHeartbeats 1700000 in
theorem evenThird {n : Nat} (hn : 4 ≤ n) (h2 : IsPrimePow (2*n+1))
    (he : n%2=0) (h3 : IsPrimePow (3*n+2)) : False := by
  obtain ⟨a,_,ha⟩ := extract Nat.prime_two h3 (by omega)
  obtain ⟨x,hx,hpar,hs⟩ := powerOfTwo (by omega) (by omega) ha
  have hf := sqFactors hx
  have heq : (x-1)*(x+1)=3*(2*n+1) := by omega
  obtain ⟨p,hp,ha,hb⟩ := commonBase h2 heq (by omega) (by omega)
  have hd : p ∣ 2 := (Nat.dvd_add_iff_right ha).mpr (by rw [show x-1+2=x+1 by omega]; exact hb)
  have hp2 : p=2 := (Nat.prime_two.eq_one_or_self_of_dvd p hd).resolve_left (by omega)
  subst p
  omega

set_option maxHeartbeats 1700000 in
theorem seven {n : Nat} (hm : n%2340=20) :
    ∀ j : Nat, 0 < j → j < 7 → ¬ IsPrimePow (7*n+j) := by
  intro j hj hj' hq
  have hjj : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases hjj with rfl | rfl | rfl | rfl | rfl | rfl
  · have : 9 ∣ 7*n+1 := notSimple Nat.prime_three (by omega) hq (by omega)
    omega
  · have : 4 ∣ 7*n+2 := notSimple Nat.prime_two (by omega) hq (by omega)
    omega
  · obtain ⟨b,_,h⟩ := extract (show Nat.Prime 13 by decide) hq (by omega)
    have hh := compose 13 b 1 0 3 1 (by omega) rfl rfl
    omega
  · obtain ⟨b,_,h⟩ := extract Nat.prime_three hq (by omega)
    have hh := compose 3 b 1 0 2 1 (by omega) rfl rfl
    omega
  · obtain ⟨b,_,h⟩ := extract (show Nat.Prime 5 by decide) hq (by omega)
    have hh := fiveCycle b
    omega
  · have : 4 ∣ 7*n+6 := notSimple Nat.prime_two (by omega) hq (by omega)
    omega

set_option maxHeartbeats 1700000 in
theorem expCases {a : Nat} (ha : a%2=0) :
    a%3=0 ∨ (a+1)%3=0 ∨ a%12=10 ∨ a%12=4 := by
  have h2 : a%12%2=0 := (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 12)).trans ha
  have hl : a%12 < 12 := Nat.mod_lt a (by decide)
  rw [Nat.add_mod, ← Nat.mod_mod_of_dvd a (by decide : 3 ∣ 12)]
  generalize a%12 = z at h2 hl ⊢
  have h : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 ∨ z=7 ∨
      z=8 ∨ z=9 ∨ z=10 ∨ z=11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | decide | exact False.elim ((by decide : ¬ 1=0) h2)

-- The remaining case a = 4 (mod 12) is killed by the seventh interval.
set_option maxHeartbeats 1700000 in
theorem fourth {n : Nat} (hn : 2 < n) (hn3 : n%3=2)
    (h2 : IsPrimePow (2*n+1)) (h3 : IsPrimePow (3*n+1) ∨ IsPrimePow (3*n+2))
    (h4 : IsPrimePow (4*n+1)) :
    ∀ j : Nat, 0 < j → j < 7 → ¬ IsPrimePow (7*n+j) := by
  obtain ⟨a,_,ha⟩ := extract Nat.prime_three h4 (by omega)
  have hev : a%2=0 := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · exact h
    · have := compose 3 a 2 1 4 3 h rfl rfl
      omega
  have hlo : 4 ≤ a := by
    by_cases hl : a ≤ 2
    · have : 3^a ≤ 9 := Nat.pow_le_pow_right (by decide) hl
      omega
    · omega
  have h8 := compose 3 a 2 0 8 1 hev rfl rfl
  have hb : IsPrimePow (3*n+1) :=
    h3.resolve_right (evenThird (by omega) h2 (by omega))
  have hcases : a%3=0 ∨ (a+1)%3=0 ∨ a%12=10 ∨ a%12=4 := expCases hev
  rcases hcases with he | he | he | he
  · exact False.elim (noCube (c:=2) h2 hlo he (by decide) (by omega))
  · exact False.elim (noCube (e:=a+1) (c:=4) hb (by omega) he (by decide)
      (by rw [Nat.pow_succ]; omega))
  · have hm := compose 3 a 12 10 260 29 he rfl rfl
    obtain ⟨b,_,h⟩ := extract (show Nat.Prime 5 by decide) h2 (by omega)
    have hh := fiveCycle b
    omega
  · have hm := compose 3 a 12 4 9360 81 he rfl rfl
    exact seven (by omega)


set_option maxHeartbeats 1700000 in
theorem three_large (d : ℕ) (hd : 2 ≤ d) : 2*d+1 < 3^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ]; omega

set_option maxHeartbeats 1700000 in
theorem linear_part (c t : ℕ) :
    ∃ b : ℕ, (2*c+1)^t = 2*(c*(t+c*b))+1 := by
  induction t with
  | zero => exact ⟨0, by ring⟩
  | succ t ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b+2*t+2*c*b, by rw [pow_succ, hb]; ring⟩

set_option maxHeartbeats 1700000 in
theorem three_odd (d : ℕ) : ∃ c : ℕ, 3^d = 2*c+1 := by
  induction d with
  | zero => exact ⟨0, by decide⟩
  | succ d ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨3*c+1, by rw [pow_succ, hc]; ring⟩

set_option maxHeartbeats 1700000 in
theorem repunit_prime {a p k : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (h : 2*p^k+1=3^a) : a.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨ha,?_⟩
  intro t ht hts hta
  obtain ⟨d,hd⟩ := hta
  have htd : t ≤ d := Nat.le_of_mul_le_mul_left ((Nat.le_sqrt.mp hts).trans_eq hd) (by omega)
  obtain ⟨c,hc⟩ := three_odd d
  have hct : t < c := by have := three_large d (by omega);omega
  have had : d*2 ≤ a := by rw [hd,Nat.mul_comm d]; exact Nat.mul_le_mul_right d ht
  have hsq : c^2 ≤ p^k := by
    have hv := Nat.pow_le_pow_right (by decide : 0 < 3) had
    rw [Nat.pow_mul,hc,←h] at hv
    nlinarith
  obtain ⟨b,hb⟩ := linear_part c t
  have he : p^k=c*(t+c*b) := by
    rw [hd,Nat.mul_comm t,Nat.pow_mul,hc,hb] at h
    omega
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (show c ∣ p^k from ⟨_,he⟩)
  have hi2 : i*2 ≤ k := by
    rw [hi,← pow_mul] at hsq
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hsq
  have hcs : c*c ∣ p^k := by
    rw [← sq,hi,←pow_mul]
    exact pow_dvd_pow _ hi2
  rw [he] at hcs
  have hdt : c ∣ t+c*b := Nat.dvd_of_mul_dvd_mul_left (by omega) hcs
  have hct' : c ∣ t := (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr hdt
  exact (Nat.not_dvd_of_pos_of_lt (by omega) hct) hct'


namespace FifthLattice


set_option maxHeartbeats 1700000 in
theorem minimum (y z : ℤ) (hy : 0 < y) :
    ∃ u b : ℤ, 0 < u^2+5*(z*u+y*b)^2 ∧
      ∀ i j : ℤ, 0 < i^2+5*(z*i+y*j)^2 →
          u^2+5*(z*u+y*b)^2 ≤ i^2+5*(z*i+y*j)^2 := by
  classical
  let P := fun n : ℕ => ∃ i j : ℤ, 0 < i^2+5*(z*i+y*j)^2 ∧ (n:ℤ)=i^2+5*(z*i+y*j)^2
  have ex : ∃ n, P n := by
    refine ⟨(5*y^2).toNat,0,1,by nlinarith,?_⟩
    rw [Int.ofNat_toNat,max_eq_left (by nlinarith)]
    ring
  obtain ⟨u,b,h,hv⟩ := Nat.find_spec ex
  refine ⟨u,b,h,?_⟩
  intro i j hp
  let A := i^2+5*(z*i+y*j)^2
  have eq : (A.toNat:ℤ)=A := by rw [Int.ofNat_toNat,max_eq_left hp.le]
  have hh := Nat.find_min' ex (m:=A.toNat) ⟨i,j,hp,eq⟩
  change _ ≤ A
  omega

set_option maxHeartbeats 1700000 in
theorem primitive {y z u b : ℤ} (ha : 0 < u^2+5*(z*u+y*b)^2)
    (hm : ∀ i j : ℤ, 0 < i^2+5*(z*i+y*j)^2 →
        u^2+5*(z*u+y*b)^2 ≤ i^2+5*(z*i+y*j)^2) :
    (u.gcd b : ℤ)=1 := by
  let d : ℤ := u.gcd b
  obtain ⟨i,hi⟩ := Int.gcd_dvd_left u b
  obtain ⟨j,hj⟩ := Int.gcd_dvd_right u b
  change u=d*i at hi
  change b=d*j at hj
  let B := i^2+5*(z*i+y*j)^2
  have eq : u^2+5*(z*u+y*b)^2=d^2*B := by rw [hi,hj]; unfold B; ring
  have hb : 0 < B := pos_of_mul_pos_right (eq ▸ ha : 0 < d^2*B) (sq_nonneg d)
  have le : d^2*B≤1*B := by rw [←eq,one_mul]; exact hm i j hb
  have ub := le_of_mul_le_mul_right le hb
  have dn : 0≤d := by unfold d; omega
  change d=1
  by_contra h
  have : d=0 ∨ 2≤d := by omega
  rcases this with he|he
  · rw [he] at eq; simp at eq; omega
  · nlinarith

set_option maxHeartbeats 1700000 in
theorem reduced (A T : ℤ) (ha : 0 < A) :
    ∃ k : ℤ, 4*(T+k*A)^2 ≤ A^2 := by
  let k := (A-2*T)/(2*A)
  have hd : 0≤(A-2*T)%(2*A) := Int.emod_nonneg _ (by omega)
  have he := Int.emod_lt_of_pos (A-2*T) (by omega : 0 < 2*A)
  have hf : A-2*T= (A-2*T)%(2*A)+2*(k*A) := by
    unfold k
    rw [show 2*((A-2*T)/(2*A)*A)=2*A*((A-2*T)/(2*A)) by ring]
    exact (Int.emod_add_mul_ediv _ _).symm
  refine ⟨k,?_⟩
  have he1 : 0≤A-2*(T+k*A) := by omega
  have he2 : 0≤A+2*(T+k*A) := by omega
  nlinarith [mul_nonneg he1 he2]

set_option maxHeartbeats 1700000 in
theorem pos_norm {i l u v y : ℤ} (hy : 0 < y) (det : u*l-v*i=y) : 0 < i^2+5*l^2 := by
  by_contra h
  have h1 : i=0 := by nlinarith [sq_nonneg l]
  have h2 : l=0 := by nlinarith [sq_nonneg i]
  rw [h1,h2] at det; simp at det; omega

set_option maxHeartbeats 1700000 in
theorem upper {A B T y : ℤ} (hy : 0 < y) (ha : 0 < A) (hb : A ≤ B)
    (hid : A*B=T^2+5*y^2) (ht : 4*T^2≤A^2) : A < 3*y := by
  nlinarith [mul_le_mul_of_nonneg_left hb ha.le]

set_option maxHeartbeats 1700000 in
theorem short (y z : ℤ) (hy : 0 < y) :
    ∃ u v : ℤ, y ∣ z*u-v ∧ 0 < u^2+5*v^2 ∧ u^2+5*v^2 < 3*y := by
  obtain ⟨u,b,ha,hm⟩ := minimum y z hy
  have hg := primitive ha hm
  rw [Int.gcd_eq_gcd_ab] at hg
  let v := z*u+y*b
  let A := u^2+5*v^2
  let a := -Int.gcdB u b
  let c := Int.gcdA u b
  let w := z*a+y*c
  have hu : u*c-b*a=1 := by unfold a c; linarith
  obtain ⟨k,hk⟩ := reduced A (u*a+5*v*w) ha
  let i := a+k*u
  let j := c+k*b
  let l := z*i+y*j
  have eq : l=w+k*v := by unfold l i j w v; ring
  have det : u*l-v*i=y := by
    rw [eq]
    unfold v w i
    linear_combination y*hu
  have dot : u*i+5*v*l=u*a+5*v*w+k*A := by rw [eq]; unfold i A; ring
  have hp := pos_norm hy det
  have hb : A ≤ i^2+5*l^2 := hm i j hp
  have iden : A*(i^2+5*l^2)=(u*i+5*v*l)^2 + 5*(u*l-v*i)^2 := by unfold A; ring
  rw [det,dot] at iden
  refine ⟨u,v,⟨-b,by unfold v; ring⟩,ha,?_⟩
  change A < 3*y
  change 0 < A at ha
  exact upper hy ha hb iden hk

set_option maxHeartbeats 1700000 in
theorem sqFour (x : ℤ) : x^2%4=0 ∨ x^2%4=1 := by
  rw [pow_two, Int.mul_emod]
  have h := Int.emod_nonneg x (by decide : (4:ℤ)≠0)
  have hh := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 4)
  have : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases this with e|e|e|e <;> rw [e] <;> decide

set_option maxHeartbeats 1700000 in
theorem normTwo {y z : ℤ} (hy : 0 < y) (hc : y%4=3) (hd : y ∣ 1+5*z^2) :
    ∃ u v : ℤ, y ∣ z*u-v ∧ u^2+5*v^2=2*y := by
  obtain ⟨u,v,h,hp,hl⟩ := short y z hy
  have d : y ∣ u^2+5*v^2 := by
    obtain ⟨b,hb⟩ := hd
    obtain ⟨a,ha⟩ := h
    refine ⟨u^2*b-5*a*(z*u+v),?_⟩
    linear_combination u^2*hb - 5*(z*u+v)*ha
  obtain ⟨k,hk⟩ := d
  have hlo : 0 < k := pos_of_mul_pos_right (hk ▸ hp : 0 < y*k) hy.le
  have hhi : k < 3 := lt_of_mul_lt_mul_left (by linarith : y*k < y*3) hy.le
  have := sqFour u
  have := sqFour v
  have hh : k=2 := by
    by_contra h'
    rw [show k=1 by omega,mul_one] at hk
    have su := sqFour u
    omega
  exact ⟨u,v,h,by rw [hk,hh,mul_comm]⟩

set_option maxHeartbeats 1700000 in
theorem normPow (u v : ℤ) (f : ℕ → ℤ × ℤ) (f0 : f 0 = (1,0))
    (fs : ∀ i : ℕ, f (i+1)=(u*(f i).1-5*v^2*(f i).2,(f i).1+u*(f i).2)) (e : ℕ) :
    (f e).1^2+5*(v*(f e).2)^2=(u^2+5*v^2)^e := by
  induction e with
  | zero => simp [f0]
  | succ e ih =>
    rw [pow_succ (u^2+5*v^2) e,←ih,fs]
    simp only
    ring

set_option maxHeartbeats 1700000 in
theorem twoSteps (u v : ℤ) (f : ℕ → ℤ × ℤ)
    (fs : ∀ i : ℕ, f (i+1)=(u*(f i).1-5*v^2*(f i).2,(f i).1+u*(f i).2)) (e : ℕ) :
    f (e+2) =
      ((u^2-5*v^2)*(f e).1 - 10*u*v^2*(f e).2,
       2*u*(f e).1+(u^2-5*v^2)*(f e).2) := by
  rw [fs,fs]
  simp only
  congr 1 <;> ring

set_option maxHeartbeats 1700000 in
theorem dvdReal (u v : ℤ) (f : ℕ → ℤ × ℤ) (f0 : f 0 = (1,0))
    (fs : ∀ i : ℕ, f (i+1)=(u*(f i).1-5*v^2*(f i).2,(f i).1+u*(f i).2)) (k : ℕ) : u ∣ (f (2*k+1)).1 := by
  induction k with
  | zero => simp [fs,f0]
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega,twoSteps u v f fs]
    simp only
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)

set_option maxHeartbeats 1700000 in
theorem modThree {u v : ℤ} (f : ℕ → ℤ × ℤ) (f0 : f 0 = (1,0))
    (fs : ∀ i : ℕ, f (i+1)=(u*(f i).1-5*v^2*(f i).2,(f i).1+u*(f i).2)) (hu : u^2=1) (hv : 3 ∣ v) (k : ℕ) :
    (f (2*k+1)).1 ≡ u [ZMOD 3] ∧
    (f (2*k+1)).2 ≡ 2*(k:ℤ)+1 [ZMOD 3] := by
  induction k with
  | zero => simp [fs,f0]
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega,twoSteps u v f fs]
    simp only [Int.natCast_succ]
    have hw : u^2-5*v^2 ≡ 1 [ZMOD 3] := by
      rw [hu,Int.modEq_iff_dvd,show 1-(1-5*v^2)=5*v^2 by ring]
      exact dvd_mul_of_dvd_right (dvd_pow hv (by decide : 2≠0)) _
    constructor
    · have ht : 10*u*v^2*(f (2*k+1)).2 ≡ 0 [ZMOD 3] := by
        rw [Int.modEq_iff_dvd,zero_sub, dvd_neg]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hv (by decide : 2≠0)) _) _
      simpa only [one_mul,sub_zero] using (hw.mul ih.1).sub ht
    · have a := ((Int.ModEq.refl (n:=3) (2*u)).mul ih.1).add (hw.mul ih.2)
      rwa [one_mul,show 2*u*u=2 by linear_combination 2*hu,
        show (2:ℤ)+(2*k+1)=2*((k:ℤ)+1)+1 by ring] at a

set_option maxHeartbeats 1700000 in
theorem dvdRealPlus {u v z y : ℤ} (f : ℕ → ℤ × ℤ) (_f0 : f 0 = (1,0))
    (fs : ∀ i : ℕ, f (i+1)=(u*(f i).1-5*v^2*(f i).2,(f i).1+u*(f i).2)) {e : ℕ}
    (hd : y ∣ z*u-v) (hn : 1+5*z^2=2*y^e) (he : 0 < e)
    (k : ℕ) (hk : k≤e) :
    y^k ∣ (f k).1+5*z*(v*(f k).2) := by
  have d : y ∣ u+5*z*v := by
    have d' : y ∣ 1+5*z^2 := by
      rw [hn]; exact dvd_mul_of_dvd_right (dvd_pow (dvd_refl y) he.ne') _
    rw [show u+5*z*v=u*(1+5*z^2)-5*z*(z*u-v) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right d' _) (dvd_mul_of_dvd_right hd _)
  induction k with
  | zero => simp
  | succ k ih =>
    have H := ih (by omega)
    have d1 : y^(k+1) ∣ (u+5*z*v)*((f k).1+5*z*(v*(f k).2)) := by
      rw [pow_succ', mul_comm y]
      rw [mul_comm (u+5*z*v)]
      exact mul_dvd_mul H d
    have d2 : y^(k+1) ∣ 5*v^2*(f k).2*(1+5*z^2) := by
      rw [hn]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ hk) _) _
    rw [fs]
    simp only
    have step : ∀ A C : ℤ, (u*A-5*v^2*C)+5*z*(v*(A+u*C)) =
        (u+5*z*v)*(A+5*z*(v*C))-5*v^2*C*(1+5*z^2) := by intros;ring
    rw [step]
    exact dvd_sub d1 d2

set_option maxHeartbeats 1700000 in
theorem even_sq {x : ℤ} (h : x^2%4=0) : 2 ∣ x := by
  rw [pow_two, Int.mul_emod] at h
  have hw : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases hw with hv|hv|hv|hv <;> rw [hv] at h <;> omega

set_option maxHeartbeats 1700000 in
theorem twoOnly (n : ℕ) {a b : ℤ} (h : a^2+5*b^2=4^n) : b=0 := by
  induction n generalizing a b with
  | zero => rw [pow_zero] at h; nlinarith [sq_nonneg a]
  | succ n ih =>
    rw [pow_succ (4:ℤ) n] at h
    have ha := sqFour a
    have hb := sqFour b
    obtain ⟨x,hx⟩ := even_sq (x:=a) (by omega)
    obtain ⟨y,hy⟩ := even_sq (x:=b) (by omega)
    rw [hx,hy] at h
    have hy0 := ih (a:=x) (b:=y) (by linarith)
    omega

set_option maxHeartbeats 1700000 in
theorem aligned {A B z y : ℤ} {k : ℕ} (hy : 0 < y)
    (hz : 1+5*z^2=2*y^(2*k+1)) (h : A^2+5*B^2=(2*y)^(2*k+1))
    (d : y^(2*k+1) ∣ A+5*z*B) : z*A=B ∧ A^2=2^(2*k) := by
  let Y := y^(2*k+1)
  have hp : 0 < Y := pow_pos hy _
  have dw : Y ∣ z*A-B := by
    rw [show z*A-B=z*(A+5*z*B)-B*(1+5*z^2) by ring,hz]
    exact dvd_sub (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  obtain ⟨a,ha⟩ := d
  obtain ⟨b,hb⟩ := dw
  have eq : Y^2*(a^2+5*b^2)=Y^2*4^(k+1) := by
    calc
      _ = (Y*a)^2+5*(Y*b)^2 := by ring
      _ = (A+5*z*B)^2+5*(z*A-B)^2 := by change A+5*z*B=Y*a at ha; rw [ha,hb]
      _ = (A^2+5*B^2)*(1+5*z^2) := by ring
      _ = Y^2*4^(k+1) := by
        rw [h,hz,mul_pow,show (4:ℤ)=(2:ℤ)^2 by decide,←pow_mul (2:ℤ) 2 (k+1),show 2*(k+1)=2*k+1+1 by omega,
          pow_succ (2:ℤ) (2*k+1)]
        unfold Y
        ring
  have hd := twoOnly (k+1) (a:=a) (b:=b) (mul_left_cancel₀ (pow_pos hp 2).ne' eq)
  rw [hd,mul_zero] at hb
  have he : z*A=B := sub_eq_zero.mp hb
  refine ⟨he,?_⟩
  apply mul_right_cancel₀ (show (2:ℤ)*Y≠0 by positivity)
  change _=2^(2*k)*(2*y^(2*k+1))
  change A^2*(2*y^(2*k+1))=_
  nth_rw 1 [←hz]
  rw [show A^2*(1+5*z^2)=A^2+5*(z*A)^2 by ring,he,h,mul_pow,pow_succ (2:ℤ) (2*k)]
  ring



set_option maxHeartbeats 1700000 in
theorem oddFirst {u v y : ℤ} (h : u^2+5*v^2=2*y) (hy : y%4=3) :
    ¬ 2 ∣ u := by
  rintro ⟨a,rfl⟩
  have d : 4 ∣ (2*a)^2 := ⟨a^2,by ring⟩
  have := sqFour v
  omega

set_option maxHeartbeats 1700000 in
theorem unitFirst {u A : ℤ} {k : ℕ}
    (ho : ¬ 2 ∣ u) (h : u ∣ A) (ha : A^2=2^(2*k)) : u^2=1 := by
  have d : u ∣ (2:ℤ)^(2*k) := by rw [←ha]; exact h.trans (dvd_pow (dvd_refl _) (by decide : 2≠0))
  have dh := Int.natAbs_dvd_natAbs.mpr d
  rw [Int.natAbs_pow,show (2:ℤ).natAbs=2 by decide] at dh
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dh
  have hh : i=0 := by
    by_contra hn
    have hx : 2 ∣ u.natAbs := by rw [hi]; exact dvd_pow (dvd_refl _) hn
    exact ho ((Int.natAbs_dvd_natAbs (a:=(2:ℤ)) (b:=u)).mp hx)
  rw [hh,pow_zero] at hi
  rw [←Int.natAbs_sq,hi]
  decide

set_option maxHeartbeats 1700000 in
theorem threeV {u v y z : ℤ} {e : ℕ}
    (hu : u^2=1) (h : u^2+5*v^2=2*y) (hz : 1+5*z^2=2*y^e)
    (he : 0 < e) (dz : 3 ∣ z) : 3 ∣ v := by
  by_contra hd
  have hw : v%3=1 ∨ v%3=2 := by omega
  have h1 : v^2%3=1 := by
    rw [pow_two, Int.mul_emod]
    rcases hw with hw|hw <;> rw [hw] <;> decide
  have dy : 3 ∣ y := by omega
  have d : 3 ∣ y^e := dvd_pow dy he.ne'
  have d2 : 3 ∣ z^2 := dvd_pow dz (by decide : 2≠0)
  omega

set_option maxHeartbeats 1700000 in
theorem noOddPower {k t : ℕ} {y : ℤ} (hy : 1 < y) (ht : 0 < t) (hk : 0 < k)
    (h3 : ¬3 ∣ 2*k+1) (hc : y%4=3)
    (h : 1+5*((3:ℤ)^t)^2=2*y^(2*k+1)) : False := by
  let z : ℤ := 3^t
  change 1+5*z^2=2*y^(2*k+1) at h
  have hl : y ∣ 1+5*z^2 := by
    rw [h]; exact dvd_mul_of_dvd_right (dvd_pow (dvd_refl _) (by omega : 2*k+1≠0)) _
  obtain ⟨u,v,d,huv⟩ := normTwo (by omega : 0 < y) hc hl
  let f : ℕ → ℤ × ℤ := Nat.rec (motive:=fun _ => ℤ × ℤ) (1,0)
    (fun _ w => (u*w.1-5*v^2*w.2,w.1+u*w.2))
  have f0 : f 0 = (1,0) := rfl
  have fs : ∀ i : ℕ, f (i+1)=(u*(f i).1-5*v^2*(f i).2,(f i).1+u*(f i).2) := fun _ => rfl
  let A := (f (2*k+1)).1
  let C := (f (2*k+1)).2
  have hnorm : A^2+5*(v*C)^2=(2*y)^(2*k+1) := by rw [←huv];exact normPow u v f f0 fs (2*k+1)
  have dw := dvdRealPlus f f0 fs d h (by omega) (2*k+1) le_rfl
  obtain ⟨ha,hb⟩ := aligned (by omega : 0 < y) h hnorm dw
  have hu := unitFirst (oddFirst huv hc) (dvdReal u v f f0 fs k) hb
  have hv := threeV hu huv h (by omega) (dvd_pow (dvd_refl _) ht.ne')
  have hC : C%3=(2*(k:ℤ)+1)%3 := (modThree f f0 fs hu hv k).2
  have dc : ¬ 3 ∣ C.natAbs := by
    intro dd
    have dc' : (3:ℤ) ∣ C := (Int.natAbs_dvd_natAbs (a:=(3:ℤ)) (b:=C)).mp dd
    omega
  have cop : z.natAbs.Coprime C.natAbs := by
    unfold z
    rw [Int.natAbs_pow]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr dc).pow_left _
  have dv : z ∣ v*C := ⟨A,ha.symm⟩
  have dvd := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_mul] at dvd
  have dv' := cop.dvd_of_dvd_mul_right dvd
  have h0 : v≠0 := by
    intro hh; rw [hh] at huv; nlinarith
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) dv'
  have bound : z^2≤v^2 := by
    rw [←Int.natAbs_sq,←Int.natAbs_sq v]
    exact pow_le_pow_left₀ (by omega) (by omega) _
  have high : y^1 < y^(2*k+1) := pow_lt_pow_right₀ hy (by omega)
  rw [pow_one] at high
  omega

set_option maxHeartbeats 1700000 in
theorem nine (t : ℕ) : (3^t : ℕ)^2%8=1 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ 3 t,mul_pow,Nat.mul_mod,ih]; decide

set_option maxHeartbeats 1700000 in
theorem notCube {y : ℕ} : 2*y^3%9 ≠ 1 := by
  rw [Nat.mul_mod, Nat.pow_mod]
  have h : ∀ i : Fin 9, 2%9*(i.val^3%9)%9≠1 := by decide
  exact h ⟨y%9,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 1700000 in
theorem notPower (t y e : ℕ) (ht : 0 < t) (hy : 1 < y) (he : 1 < e)
    (h : 1+5*(3^t)^2=2*y^e) : False := by
  have hv := nine t
  have hr : y^e%4=3 := by omega
  have h3 : ¬ 3 ∣ e := by
    rintro ⟨b,hb⟩
    have d : 9 ∣ (3^t)^2 := by
      rw [←pow_mul]; exact pow_dvd_pow 3 (show 2≤t*2 by omega)
    rw [hb,mul_comm 3 b,pow_mul] at hr h
    exact notCube (y:=y^b) (by omega)
  have hw : 2*(e/2)≤e := by omega
  have odd : e=2*(e/2)+1 := by
    by_contra h'
    have hf : e=e/2*2 := by omega
    rw [hf,pow_mul] at hr
    rw [Nat.pow_mod] at hr
    have hf' : ∀ z : Fin 4, z.val^2%4≠3 := by decide
    exact hf' ⟨y^(e/2)%4,Nat.mod_lt _ (by decide)⟩ hr
  set k := e/2
  have hc : y%4=3 := by
    have ho : y%4=1 ∨ y%4=3 := by
      by_contra hh
      have h1 : 2 ∣ y := by omega
      have h2 : 2 ∣ y^e := dvd_pow h1 (by omega)
      omega
    rcases ho with ho|ho
    · rw [Nat.pow_mod,ho,one_pow] at hr; contradiction
    · exact ho
  rw [odd] at h h3
  exact noOddPower (y:=(y:ℤ)) (by omega) ht (by omega : 0 < k) h3 (by omega) (by exact_mod_cast h)

set_option maxHeartbeats 1700000 in
theorem fifthPrime (t n : ℕ) (ht : 0 < t) (hn : 2*n+1=3^(2*t))
    (hp : IsPrimePow (5*n+3)) : (5*n+3).Prime := by
  obtain ⟨p,e,pp,he,eq⟩ := (isPrimePow_nat_iff _).mp hp
  have hx : 1+5*(3^t)^2=2*p^e := by
    rw [←pow_mul,mul_comm t 2,←hn]; omega
  have he1 : e=1 := by
    by_contra h
    exact notPower t p e ht pp.one_lt (by omega) hx
  rw [he1,pow_one] at eq
  rwa [←eq]


end FifthLattice


set_option maxHeartbeats 1700000 in
theorem threeFactor {d a c : ℕ} (h : d ∣ c*3^a) (hc : c < d) (h0 : 0 < c) : 3 ∣ d := by
  by_contra hd
  have hf := ((Nat.prime_three.coprime_iff_not_dvd.mpr hd).pow_left a).symm.dvd_of_dvd_mul_right h
  exact Nat.not_dvd_of_pos_of_lt h0 hc hf

/- A prime power one above four times an even power of three is prime. -/
set_option maxHeartbeats 1700000 in
theorem eighthPrime {t q : ℕ} (he : q=4*(3^t)^2+1) (h : IsPrimePow q) : q.Prime := by
  obtain ⟨p,e,hp,hep,hq⟩ := (isPrimePow_nat_iff _).mp h
  by_cases hh : e=1
  · rw [hh,pow_one] at hq; rwa [←hq]
  have ho : e%2=1 := by
    by_contra hn
    have hs : (p^(e/2))^2=(2*3^t)^2+1 := by
      rw [←pow_mul,show e/2*2=e by omega,hq,he];ring
    rcases lt_or_ge (2*3^t) (p^(e/2)) with ha|ha
    · have hb := Nat.pow_le_pow_left (show 2*3^t+1≤p^(e/2) by omega) 2
      nlinarith [show 0 < 3^t by positivity]
    · have hb := Nat.pow_le_pow_left ha 2
      omega
  have hi : 0 < t := by
    by_contra ht
    rw [show t=0 by omega] at he
    norm_num at he
    have := Nat.pow_le_pow_right hp.pos (by omega : 3≤e)
    have hu := Nat.pow_le_pow_left hp.two_le 3
    norm_num at hu; omega
  have hr : p^e%3=1 := by
    have hd : 3 ∣ (3^t)^2 := by rw [←pow_mul];exact dvd_pow (dvd_refl _) (by positivity)
    omega
  have hp3 : p%3=1 := by
    rw [Nat.pow_mod] at hr
    have cl : p%3=0 ∨ p%3=1 ∨ p%3=2 := by omega
    rcases cl with hv|hv|hv
    · rw [hv,zero_pow hep.ne'] at hr; contradiction
    · exact hv
    · rw [hv,show e=2*(e/2)+1 by omega,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,
        show 2^2%3=1 by decide,one_pow] at hr
      contradiction
  have hp2 : p%2=1 := hp.eq_two_or_odd.resolve_left (by omega)
  let c := p/2
  have pc : p=2*c+1 := by unfold c; omega
  obtain ⟨b,hb⟩ := linear_part c e
  have hprod : c*(e+c*b)=2*3^(t*2) := by
    rw [←pc,hq,he,←pow_mul] at hb;omega
  have hel : 3 ∣ e+c*b := threeFactor (a:=t*2) (c:=2) ⟨c,by rw [←hprod,mul_comm]⟩ (by omega) (by decide)
  have hc : 3 ∣ c*b := dvd_mul_of_dvd_left (by omega) _
  obtain ⟨d,hd⟩ := (show 3 ∣ e by omega)
  let x := p^d
  have hx : x^3=4*3^(t*2)+1 := by
    unfold x; rw [←pow_mul,mul_comm d,←hd,hq,he,←pow_mul]
  have hx2 : x≥2 := by
    unfold x; exact le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1≤d))
  have hx3 : x%3=1 := by unfold x;rw [Nat.pow_mod,hp3,one_pow];decide
  have heq : (x-1)*(x^2+x+1) = 4*3^(t*2) := by
    have h1 : x-1+1=x := by omega
    linear_combination hx + (x^2+x+1)*h1
  have ht : x^2+x+1=3*(3*((x/3)^2+x/3)+1) := by
    have h1 : x=3*(x/3)+1 := by omega
    nth_rw 1 2 [h1]
    ring
  have hdiv : 3*((x/3)^2+x/3)+1 ∣ 4*3^(t*2) := by
    rw [←heq,ht]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hl : 4 < 3*((x/3)^2+x/3)+1 := by
    have : 1≤x/3 := by omega
    nlinarith
  have := threeFactor hdiv hl (by decide)
  omega

set_option maxHeartbeats 1700000 in
theorem noMinus {n x : ℕ} (hn : 1 < n) (h2 : 2*n+1=x^2) (H : IsPrimePow (8*n+3)) : False := by
  have hx : 2 < x := by nlinarith
  have fac : (2*x-1)*(2*x+1)=1*(8*n+3) := by
    have h : 2*x-1+1=2*x := by omega
    nlinarith [congrArg (fun v => v*(2*x+1)) h]
  obtain ⟨p,hp,h1,h2'⟩ := commonBase H fac (by omega) (by omega)
  have hd := Nat.dvd_sub h2' h1
  rw [show 2*x+1-(2*x-1)=2 by omega] at hd
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  rw [show p=2 by omega] at h1
  omega

set_option maxHeartbeats 1700000 in
theorem noEight {m : ℕ} (hm : 4 < m) (he : 2 ∣ m) (hd : ¬8 ∣ m) (h : IsPrimePow m) : False := by
  obtain ⟨e,_,hp⟩ := extract Nat.prime_two h he
  have ht : 3≤e := by
    by_contra! hh
    interval_cases e <;> norm_num at hp <;> omega
  exact hd (by rw [←hp];exact pow_dvd_pow _ ht)

set_option maxHeartbeats 1700000 in
theorem forceWindow {n : ℕ} (h : ¬ (∃ r : ℕ, 1 < r ∧ ∀ j : ℕ, 0 < j → j < r → ¬ IsPrimePow (r*n+j)))
    (r : ℕ) (hr : 1 < r) : ∃ j : ℕ, 0 < j ∧ j < r ∧ IsPrimePow (r*n+j) := by
  by_contra h'
  exact h ⟨r,hr,fun j h1 h2 hj => h' ⟨j,h1,h2,hj⟩⟩

set_option maxHeartbeats 1700000 in
theorem evenBranch {n a : ℕ} (hn : 12000 < n) (ha : 0 < a) (he : a%2=0) (hx : 2*n+1=3^a)
    (hb : IsPrimePow (3*n+1))
    (H : ¬ (∃ r : ℕ, 1 < r ∧ ∀ j : ℕ, 0 < j → j < r → ¬ IsPrimePow (r*n+j))) :
    a%12=6 ∧ (a+1).Prime ∧ (5*n+3).Prime ∧ (8*n+5).Prime := by
  obtain ⟨p,k,hp,_,heq⟩ := (isPrimePow_nat_iff _).mp hb
  have pr : (a+1).Prime := repunit_prime (p:=p) (k:=k) (by omega)
    hp (by rw [pow_succ,←hx,heq];ring)
  have h8 := compose 3 a 2 0 8 1 he rfl rfl
  have h9 : 9 ∣ 3^a := pow_dvd_pow 3 (by omega : 2≤a)
  have h5p : IsPrimePow (5*n+3) := by
    obtain ⟨j,hl,hu,hj⟩ := forceWindow H 5 (by decide)
    interval_cases j
    · have := notSimple Nat.prime_three (by omega) hj (by omega);omega
    · have := notSimple Nat.prime_two (by omega) hj (by omega);omega
    · exact hj
    · have := notSimple Nat.prime_three (by omega) hj (by omega);omega
  have hpow : 2*n+1=3^(2*(a/2)) := by rwa [show 2*(a/2)=a by omega]
  have f := FifthLattice.fifthPrime (a/2) n (by omega) hpow h5p
  have h8p : IsPrimePow (8*n+5) := by
    obtain ⟨j,hl,hu,hj⟩ := forceWindow H 8 (by decide)
    interval_cases j
    · have := notSimple Nat.prime_three (by omega) hj (by omega);omega
    · exact False.elim (noEight (by omega) (by omega) (by omega) hj)
    · exact False.elim (noMinus (x:=3^(a/2)) (by omega) (by rw [←pow_mul,mul_comm (a/2) 2];exact hpow) hj)
    · exact False.elim (noEight (by omega) (by omega) (by omega) hj)
    · exact hj
    · exact False.elim (noEight (by omega) (by omega) (by omega) hj)
    · have := notSimple Nat.prime_three (by omega) hj (by omega);omega
  have g := eighthPrime (t:=a/2) (by rw [←pow_mul,mul_comm (a/2) 2,←hpow];omega) h8p
  refine ⟨?_,pr,f,g⟩
  have h4 : a%4≠0 := by
    intro h
    have hh := compose 3 a 4 0 5 1 h rfl rfl
    have := (g.dvd_iff_eq (by decide : 5≠1)).mp (by omega)
    omega
  have h6 : a%6≠4 := by
    intro h
    have hh := compose 3 a 6 4 7 4 h rfl rfl
    have := (f.dvd_iff_eq (by decide : 7≠1)).mp (by omega)
    omega
  have h3 : a%3≠2 := by
    intro h
    have := (pr.dvd_iff_eq (by decide : 3≠1)).mp (by omega)
    rw [show a=2 by omega] at hx
    norm_num at hx;omega
  omega

def H1 : Prop := ∀ n : Nat, 12000 < n → n%3=0 →
    IsPrimePow (2*n+1) →
    (IsPrimePow (3*n+1) ∨ (n%2=1 ∧ IsPrimePow (3*n+2))) →
    (IsPrimePow (4*n+1) ∨ (n%2=0 ∧ IsPrimePow (4*n+3))) →
    (∀ r : Nat, 5 ≤ r → r ≤ 16 → ∃ j : Nat, 0 < j ∧ j < r ∧
      ∀ p : Nat, p.Prime → p ≤ 17 → p ∣ r*n+j → p^2 ∣ r*n+j) →
    ∃ r : Nat, 1 < r ∧ ∀ j : Nat, 0 < j → j < r → ¬ IsPrimePow (r*n+j)

/- The middle class is supported only on the sequence (3^a-1)/2. -/
def H2 : Prop := ∀ n a : Nat, 12000 < n → a%2=1 → n%2=1 → 2*n+1=3^a →
    (IsPrimePow (3*n+1) ∨ (n%2=1 ∧ IsPrimePow (3*n+2))) →
    (IsPrimePow (4*n+1) ∨ IsPrimePow (4*n+3)) →
    (∀ r : Nat, 5 ≤ r → r ≤ 16 → ∃ j : Nat, 0 < j ∧ j < r ∧
      ∀ p : Nat, p.Prime → p ≤ 17 → p ∣ r*n+j → p^2 ∣ r*n+j) →
    ∃ r : Nat, 1 < r ∧ ∀ j : Nat, 0 < j → j < r → ¬ IsPrimePow (r*n+j)

/- The fifth window and the repunit condition for the even branch. -/
def H3 : Prop := ∀ n a : Nat, 12000 < n → a%12=6 → (a+1).Prime → 2*n+1=3^a →
    IsPrimePow (3*n+1) → (5*n+3).Prime → (8*n+5).Prime →
    (IsPrimePow (4*n+1) ∨ IsPrimePow (4*n+3)) →
    (∀ r : Nat, 5 ≤ r → r ≤ 16 → ∃ j : Nat, 0 < j ∧ j < r ∧
      ∀ p : Nat, p.Prime → p ≤ 17 → p ∣ r*n+j → p^2 ∣ r*n+j) →
    ∃ r : Nat, 1 < r ∧ ∀ j : Nat, 0 < j → j < r → ¬ IsPrimePow (r*n+j)

/- The remaining class. Only the right candidate is needed at r=4. -/
def H4 : Prop := ∀ n : Nat, 12000 < n → n%3=2 →
    IsPrimePow (2*n+1) →
    (IsPrimePow (3*n+1) ∨ (n%2=1 ∧ IsPrimePow (3*n+2))) →
    IsPrimePow (4*n+3) →
    (∀ r : Nat, 5 ≤ r → r ≤ 16 → ∃ j : Nat, 0 < j ∧ j < r ∧
      ∀ p : Nat, p.Prime → p ≤ 17 → p ∣ r*n+j → p^2 ∣ r*n+j) →
    ∃ r : Nat, 1 < r ∧ ∀ j : Nat, 0 < j → j < r → ¬ IsPrimePow (r*n+j)

set_option maxHeartbeats 1700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a188672_R1_H2_R1.H2 := by
  intro u v z w n hn ha hb hc hf
  have ht : IsPrimePow (3*n+1) ∨ (n%2=1 ∧ IsPrimePow (3*n+2)) := by
    rcases hb with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(Nat.mod_two_eq_zero_or_one n).resolve_left
        (fun h' => evenThird (by omega) ha h' h), h⟩
  have hres : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hres with h | h | h
  · refine u n hn h ha ht ?_ hf
    rcases hc with hq | hq
    · exact Or.inl hq
    · obtain ⟨a,_,he⟩ := extract Nat.prime_three hq (by omega)
      refine Or.inr ⟨?_,hq⟩
      rcases Nat.mod_two_eq_zero_or_one a with he' | he'
      · have := compose 3 a 2 0 8 1 he' rfl rfl
        omega
      · have := compose 3 a 2 1 8 3 he' rfl rfl
        omega
  · obtain ⟨a,hpos,he⟩ := extract Nat.prime_three ha (by omega)
    rcases Nat.mod_two_eq_zero_or_one a with ha0|ha1
    · have hv : n%2=0 := by have := compose 3 a 2 0 8 1 ha0 rfl rfl; omega
      have hb1 := ht.resolve_right (fun h => by omega)
      by_contra hg
      obtain ⟨h12,hpr,h5,h8⟩ := evenBranch hn hpos ha0 he.symm hb1 hg
      exact hg (z n a hn h12 hpr he.symm hb1 h5 h8 hc hf)
    · have hv : n%2=1 := by have := compose 3 a 2 1 8 3 ha1 rfl rfl; omega
      exact v n a hn ha1 hv he.symm ht hc hf
  · rcases hc with hq | hq
    · exact ⟨7,by decide,fourth (by omega) h ha hb hq⟩
    · exact w n hn h ha ht hq hf

end OMA.R_oeis_a188672_R1_H2_R1_H2_R1

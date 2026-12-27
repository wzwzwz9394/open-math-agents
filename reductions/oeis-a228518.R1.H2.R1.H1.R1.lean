import OMAReductions.R_oeis_a228518_R1_H2_R1

/-!
The square cases at the first three multipliers. The overlap of the last
two gives a norm-one unit in Z[√3] which must be a cube. Its factorisation
forces the exceptional n = 56. Above that boundary, in residue 2 mod 3,
both outer hits have to be primes. A square at 4n+1 there need not be a hit.
This uses our earlier prime-power exclusion at multiplier seven as well.
Research by @qtyan0721 with OpenAI Codex (GPT-6).
-/
namespace OMA.R_oeis_a228518_R1_H2_R1_H1_R1

theorem repeatPower (x b t m u : Nat)
    (h : x ^ b % m = u) (hh : x ^ (b + t) % m = u) (k : Nat) :
    x ^ (b + t*k) % m = u := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_add, Nat.mul_mod, ih, ← h,
      ← Nat.mul_mod, ← Nat.pow_add]
    exact Eq.trans hh h.symm

theorem compose (x e d u m v : Nat) (he : e%d=u)
    (h : x^u%m=v) (hh : x^(u+d)%m=v) : x^e%m=v := by
  have eq : u + d*(e/d) = e := by rw [← he, Nat.mod_add_div]
  exact Eq.trans (congrArg (fun z => x^z%m) eq.symm)
    (repeatPower x u d m v h hh (e/d))

theorem cubeFactors {x : Nat} (h : 9 ≤ x) :
    (x+1)*(x*x+1-x) = x^3+1 ∧
    x*x+1-x + 3*x = (x+1)*(x+1) ∧ 4 < x*x+1-x := by
  have hx := Nat.mul_le_mul_right x h
  have hn := Nat.mul_le_mul_left (x+1) (show x ≤ x*x+1 by omega)
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at hn
  simp only [Nat.mul_sub, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one,
    Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  omega

theorem sqFactors {x : Nat} (h : 8 ≤ x) :
    (x-1)*(x+1)+1=x^2 := by
  have hx := Nat.mul_le_mul_right x h
  simp only [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.pow_succ, Nat.pow_zero]
  omega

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

theorem cubeBase {e : Nat} (h : 4 ≤ e) (hm : e%3=0) :
    ∃ x : Nat, 9 ≤ x ∧ x%3=0 ∧ x^3=3^e := by
  have hk : 2 ≤ e/3 := by omega
  refine ⟨3^(e/3), Nat.pow_le_pow_right (show 3 > 0 by decide) hk, ?_, ?_⟩
  · have hd : 3^1 ∣ 3^(e/3) := Nat.pow_dvd_pow 3 (by omega)
    exact Nat.mod_eq_zero_of_dvd hd
  · rw [← Nat.pow_mul, show e/3*3=e by omega]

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

theorem extract {p q : Nat} (hp : p.Prime) (hq : IsPrimePow q) (hd : p ∣ q) :
    ∃ k : Nat, 0 < k ∧ p^k=q := by
  obtain ⟨s,k,hs,hk,rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have heq := (Nat.prime_dvd_prime_iff_eq hp hs).mp (hp.dvd_of_dvd_pow hd)
  subst s
  exact ⟨k,hk,rfl⟩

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

theorem expCases {a : Nat} (ha : a%2=0) :
    a%3=0 ∨ (a+1)%3=0 ∨ a%12=10 ∨ a%12=4 := by
  have h2 : a%12%2=0 := (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 12)).trans ha
  have hl : a%12<12 := Nat.mod_lt a (by decide)
  rw [Nat.add_mod, ← Nat.mod_mod_of_dvd a (by decide : 3 ∣ 12)]
  generalize a%12 = z at h2 hl ⊢
  have h : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 ∨ z=7 ∨
      z=8 ∨ z=9 ∨ z=10 ∨ z=11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | decide | exact False.elim ((by decide : ¬ 1=0) h2)

-- The remaining case a = 4 (mod 12) is killed by the seventh interval.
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


set_option maxHeartbeats 950000 in
theorem share {p e u v c : ℕ} (hp : p.Prime) (hc : 0<c) (hu : c<u)
    (he : u*v=c*p^e) : p ∣ u := by
  by_contra h
  have hd : p^e ∣ u*v := by rw [he];exact dvd_mul_left _ _
  have hv := ((hp.coprime_iff_not_dvd.mpr h).pow_left e).dvd_of_dvd_mul_left hd
  obtain ⟨z,rfl⟩ := hv
  rw [Nat.mul_comm (p^e) z, ← Nat.mul_assoc] at he
  have eq := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos : 0<p^e) he
  have := Nat.le_of_dvd hc (show u ∣ c from ⟨z,eq.symm⟩)
  omega

set_option maxHeartbeats 950000 in
lemma gap {u v : ℕ} (h : v*v < u*u) (h' : u*u < (v+1)*(v+1)) : False := by
  rcases le_or_gt u v with he|he
  · exact (not_le_of_gt h) (Nat.mul_le_mul he he)
  · exact (not_le_of_gt h') (Nat.mul_le_mul he he)

set_option maxHeartbeats 950000 in
lemma step {u z : ℕ} (he : u^2=3*z^2+1) (hz : 3 ∣ z) (hpos : 0<z) :
    15 ≤ z := by
  by_contra! ht
  have hu : u*u=3*z*z+1 := by nlinarith
  have h : z=3 ∨ z=6 ∨ z=9 ∨ z=12 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact gap (v:=5) (u:=u) (by omega) (by omega)
  · exact gap (v:=10) (u:=u) (by omega) (by omega)
  · exact gap (v:=15) (u:=u) (by omega) (by omega)
  · exact gap (v:=20) (u:=u) (by omega) (by omega)

/- A norm-one unit with its second coefficient divisible by 3 is a cube.
The induction divides by 26 + 15√3, the cube of 2 + √3. -/
set_option maxHeartbeats 950000 in
theorem cube (z u : ℕ) (he : u^2=3*z^2+1) (hz : 3 ∣ z) :
    ∃ a b : ℕ, a^2=3*b^2+1 ∧ u=a*(1+12*b^2) ∧ z=b*(3+12*b^2) := by
  induction z using Nat.strongRecOn generalizing u with
  | ind z ih =>
    by_cases h0 : z=0
    · subst z
      have hu : u=1 := by nlinarith
      exact ⟨1,0,by decide,hu,by decide⟩
    have h15 := step he hz (by omega)
    have h1 : 15*u ≤ 26*z := by
      by_contra! h
      nlinarith [Nat.mul_le_mul h h]
    have h2 : 45*z ≤ 26*u := by
      by_contra! h
      nlinarith [Nat.mul_le_mul h h]
    have h3 : 5*z < 3*u := by
      by_contra! h
      nlinarith [Nat.mul_le_mul h h]
    let Z := 26*z-15*u
    let U := 26*u-45*z
    have e1 : Z+15*u=26*z := by unfold Z;omega
    have e2 : U+45*z=26*u := by unfold U;omega
    have e3 : U^2=3*Z^2+1 := by
      linear_combination (U+26*u)*e2 - 45*z*e2 - 3*(Z+26*z)*e1 + 45*u*e1 + he
    obtain ⟨a,b,h,hU,hZ⟩ := ih Z (by omega) U e3 (by omega)
    refine ⟨2*a+3*b,a+2*b,?_,?_,?_⟩
    · linear_combination h
    · have hu : u=26*U+45*Z := by omega
      rw [hu,hU,hZ]
      symm; linear_combination 12*(2*a+11*b)*h
    · have hz' : z=15*U+26*Z := by omega
      rw [hz',hU,hZ]
      symm; linear_combination 12*(a+6*b)*h

set_option maxHeartbeats 950000 in
theorem impossible {n x z p e : ℕ} (hn : 56 < n)
    (h3 : 3*n+1=x^2) (h4 : 4*n+1=z^2) (hz : 3 ∣ z)
    (hp : p.Prime) (he : 3*n+1=p^e) : False := by
  obtain ⟨a,b,h,hU,hZ⟩ := cube z (2*x) (by nlinarith) hz
  have hb : 2≤b := by
    by_contra! h
    interval_cases b <;> norm_num at hZ <;> nlinarith
  have ha : 4<a^2 := by nlinarith
  let c := 1+12*b^2
  have hc : 4<c^2 := by
    have hc' : 4<c := by unfold c;nlinarith
    nlinarith
  have prod : a^2*c^2=4*p^e := by
    rw [←mul_pow,show a*c=2*x from hU.symm];nlinarith
  have hd := share hp (by decide : 0<4) ha prod
  have hf := share hp (by decide : 0<4) hc ((Nat.mul_comm _ _).trans prod)
  have hk : p ∣ c := hp.dvd_of_dvd_pow hf
  have hn3 := Nat.dvd_sub (dvd_mul_of_dvd_right hd 4) hk
  rw [show 4*a^2-c=3 by unfold c;omega] at hn3
  have hmul : p ∣ 12*b^2 := dvd_mul_of_dvd_left (dvd_trans hn3 (by decide : 3 ∣ 12)) _
  exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_left hmul).mpr hk))

set_option maxHeartbeats 950000 in
lemma noLeft {n x : ℕ} (hn : 1<n) (hs : 3*n+1=x^2) (H : ∃ p e : ℕ, p.Prime ∧ 4*n+1=p^e) : False := by
  obtain ⟨p,e,hp,he⟩ := H
  have hx : 2<x := by nlinarith
  have fac : (2*x-1)*(2*x+1)=3*p^e := by
    have h : 2*x-1+1=2*x := by omega
    nlinarith [congrArg (fun v => v*(2*x+1)) h]
  have h1 := share hp (by decide : 0<3) (by omega : 3<2*x-1) fac
  have h2 := share hp (by decide : 0<3) (by omega : 3<2*x+1)
    ((Nat.mul_comm _ _).trans fac)
  have hd := Nat.dvd_sub h2 h1
  rw [show 2*x+1-(2*x-1)=2 by omega] at hd
  have h := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd
  subst p
  omega

theorem isPP {m : ℕ} (h : (∃ p k : ℕ, p.Prime ∧ m=p^(2^k))) : IsPrimePow m := by
  obtain ⟨p,k,hp,he⟩ := h
  exact (isPrimePow_nat_iff m).mpr ⟨p,2^k,hp,by positivity,he.symm⟩

theorem fdCases {m : ℕ} (h : (∃ p k : ℕ, p.Prime ∧ m=p^(2^k))) : m.Prime ∨ ∃ b : ℕ, m=b^2 := by
  obtain ⟨p,k,hp,he⟩ := h
  cases k with
  | zero => rw [he,pow_zero,pow_one]; exact .inl hp
  | succ k =>
    rw [pow_succ 2 k,pow_mul] at he
    exact .inr ⟨_,he⟩

theorem even4 {n z : ℕ} (hz : 4*n+1=z^2) : n%2=0 := by
  have he : z%2=1 := by
    by_contra h
    have : z^2%2=0 := by rw [Nat.pow_mod,show z%2=0 by omega]
    omega
  have h : z^2%8=1 := by
    have aux : ∀ i : Fin 8, i.val%2=1 → i.val^2%8=1 := by decide
    rw [Nat.pow_mod]; exact aux ⟨z%8,Nat.mod_lt _ (by decide)⟩ (by simp;omega)
  omega

theorem takeLeft {n : ℕ} (hn : 2<n) (h : n%2=0) (h2 : (∃ p k : ℕ, p.Prime ∧ 2*n+1=p^(2^k)))
    (h3 : (∃ p k : ℕ, p.Prime ∧ 3*n+1=p^(2^k)) ∨ (∃ p k : ℕ, p.Prime ∧ 3*n+2=p^(2^k))) : (∃ p k : ℕ, p.Prime ∧ 3*n+1=p^(2^k)) := by
  refine h3.resolve_right (fun hh => ?_)
  have hh4 : 4≤n := by omega
  exact evenThird hh4 (isPP h2) (by omega) (isPP hh)

theorem disjoint {n x z : ℕ} (hn : 2<n) (hne : n ≠ 56) (hm : n%3=2)
    (h2 : (∃ p k : ℕ, p.Prime ∧ 2*n+1=p^(2^k))) (h3 : (∃ p k : ℕ, p.Prime ∧ 3*n+1=p^(2^k)) ∨ (∃ p k : ℕ, p.Prime ∧ 3*n+2=p^(2^k)))
    (hx : 3*n+1=x^2) (hz : 4*n+1=z^2) : False := by
  have hd : 3 ∣ z := by
    have h : 3 ∣ z^2 := by omega
    exact Nat.prime_three.dvd_of_dvd_pow h
  have h15 := step (u:=2*x) (by nlinarith) hd (by nlinarith)
  have hn' : 56 < n := by
    have h' : 56 ≤ n := by nlinarith
    omega
  obtain ⟨p,k,hp,he⟩ := takeLeft hn (even4 hz) h2 h3
  exact impossible hn' hx hz hd hp he

/-- A multiple of six. The middle hit must be prime, and one or both
of the two outer hits must be a square. -/
def H1 : Prop := ∀ n : ℕ, 6 ∣ n → 0<n → n≠6 → n≠12 → n≠24 →
    (∃ p k : ℕ, p.Prime ∧ 2*n+1=p^(2^k)) → (3*n+1).Prime → (∃ p k : ℕ, p.Prime ∧ 4*n+1=p^(2^k)) →
    ((∃ x : ℕ, 2*n+1=x^2) ∨ (∃ z : ℕ, 4*n+1=z^2)) →
    ∃ r : ℕ, 1 < r ∧ ∀ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q=p^(2^k)) → ¬ (r*n < q ∧ q < r*(n+1))

/-- Only the middle position is square. Both outer hits are primes. -/
def H2 : Prop := ∀ n x : ℕ, 2<n → n%3=2 → n≠5 → n≠14 → n≠56 →
    3*n+1=x^2 → (∀ z : ℕ, 4*n+1≠z^2) →
    (2*n+1).Prime → ((∃ p k : ℕ, p.Prime ∧ 3*n+1=p^(2^k)) ∨ (3*n+2).Prime) → (4*n+3).Prime →
    ∃ r : ℕ, 1 < r ∧ ∀ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q=p^(2^k)) → ¬ (r*n < q ∧ q < r*(n+1))

/-- The square is a multiple of nine and does not supply the hit.
This remaining case is also covered by the sibling prime-pattern step. -/
def H3 : Prop := ∀ n z : ℕ, 2<n → n%3=2 → n%2=0 → n≠14 → n≠56 →
    4*n+1=z^2 → 3 ∣ z →
    (2*n+1).Prime → (3*n+1).Prime → (4*n+3).Prime →
    ∃ r : ℕ, 1 < r ∧ ∀ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q=p^(2^k)) → ¬ (r*n < q ∧ q < r*(n+1))

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a228518_R1_H2_R1.H1 := by
  intro L M R a ha s n hsq hn hout hmod h2 h3 h4
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hout
  simp only [not_or] at hout
  rcases hout with ⟨h1,htwo,_,_,hne5,hne6,_,hne12,hne14,hne24,hne56⟩
  have hn2 : 2<n := by clear * - hn h1 htwo; omega
  have sq : (∃ x : ℕ, 2*n+1=x^2) ∨ (∃ y : ℕ, 3*n+1=y^2) ∨ (∃ z : ℕ, 4*n+1=z^2) := by
    rcases ha with rfl|rfl|rfl
    · exact .inl ⟨_,hsq⟩
    · exact .inr (.inl ⟨_,hsq⟩)
    · exact .inr (.inr ⟨_,hsq⟩)
  have odd4 : ∀ z : ℕ, 4*n+3≠z^2 := by
    intro z he
    have aux : ∀ i : Fin 4, i.val^2%4≠3 := by decide
    have h : z^2%4≠3 := by rw [Nat.pow_mod]; exact aux ⟨z%4,Nat.mod_lt _ (by decide)⟩
    omega
  by_cases hm : n%3=0
  · have left4 : (∃ p k : ℕ, p.Prime ∧ 4*n+1=p^(2^k)) := by
      refine h4.resolve_right (fun hh => ?_)
      rcases fdCases hh with hp|⟨z,hz⟩
      · have := (hp.dvd_iff_eq Nat.prime_three.ne_one).mp (show 3 ∣ 4*n+3 by omega)
        omega
      · exact odd4 z hz
    have mid : ∀ x : ℕ, 3*n+1≠x^2 := by
      intro x hx
      obtain ⟨p,k,hp,he⟩ := left4
      exact noLeft (by omega) hx ⟨p,2^k,hp,he⟩
    have outer : (∃ x : ℕ, 2*n+1=x^2) ∨ (∃ z : ℕ, 4*n+1=z^2) := by
      rcases sq with hh|⟨x,hx⟩|hh
      · exact .inl hh
      · exact False.elim (mid x hx)
      · exact .inr hh
    have ev : n%2=0 := by
      rcases outer with ⟨x,hx⟩|⟨z,hz⟩
      · have hh : x^2%4=0 ∨ x^2%4=1 := by
          have aux : ∀ i : Fin 4, i.val^2%4=0 ∨ i.val^2%4=1 := by decide
          rw [Nat.pow_mod];exact aux ⟨x%4,Nat.mod_lt _ (by decide)⟩
        omega
      · exact even4 hz
    have pr : (3*n+1).Prime := by
      rcases fdCases (takeLeft hn2 ev h2 h3) with hh|⟨x,hx⟩
      · exact hh
      · exact False.elim (mid x hx)
    exact L n (by clear * - ev hm; omega) hn hne6 hne12 hne24 h2 pr left4 outer
  have m : n%3=2 := by clear * - hm hmod; omega
  have p2 : ∀ x : ℕ, 2*n+1≠x^2 := by
    intro x hx
    have aux : ∀ i : Fin 3, i.val^2%3≠2 := by decide
    have hh : x^2%3≠2 := by rw [Nat.pow_mod];exact aux ⟨x%3,Nat.mod_lt _ (by decide)⟩
    omega
  have pr2 : (2*n+1).Prime := by
    rcases fdCases h2 with hh|⟨x,hx⟩
    · exact hh
    · exact False.elim (p2 x hx)
  rcases h4 with ha4|ha4
  · have kill := fourth hn2 m (isPP h2) (h3.imp isPP isPP) (isPP ha4)
    refine ⟨7,by decide,?_⟩
    intro q hq hq'
    apply kill (q-7*n) (by omega) (by omega)
    rw [show 7*n+(q-7*n)=q by omega]
    exact isPP hq
  have pr4 : (4*n+3).Prime := by
    rcases fdCases ha4 with hh|⟨x,hx⟩
    · exact hh
    · exact False.elim (odd4 x hx)
  rcases sq with ⟨x,hx⟩|⟨x,hx⟩|⟨z,hz⟩
  · exact False.elim (p2 x hx)
  · refine M n x hn2 m hne5 hne14 hne56 hx
      (fun z hz => disjoint hn2 hne56 m h2 h3 hx hz) pr2 ?_ pr4
    rcases h3 with h|h
    · exact .inl h
    · rcases fdCases h with hh|⟨y,hy⟩
      · exact .inr hh
      · have hx1 : 0<x := by nlinarith
        exact False.elim (gap (v:=x) (u:=y) (by nlinarith) (by nlinarith))
  · have he := even4 hz
    have hd := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ z^2 by omega)
    refine R n z hn2 m he hne14 hne56 hz hd pr2 ?_ pr4
    rcases fdCases (takeLeft hn2 he h2 h3) with hh|⟨x,hx⟩
    · exact hh
    · exact False.elim (disjoint hn2 hne56 m h2 h3 hx hz)

end OMA.R_oeis_a228518_R1_H2_R1_H1_R1

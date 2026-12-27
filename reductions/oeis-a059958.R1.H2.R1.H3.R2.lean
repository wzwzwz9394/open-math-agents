import OMAReductions.R_oeis_a059958_R1_H2_R1

-- Reduction oeis-a059958.R1.H2.R1.H3.R2 of step oeis-a059958.R1.H2.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a059958_R1_H2_R1_H3_R2

open Finset

/-- Even start. The odd support of 2t+1 must beat each of three nearby
values by at least two. Bound its paired score by the earlier maximum. -/
def H1 : Prop :=
  let w := fun x : ℕ => (x.primeFactors.erase 2).card
  ∀ t : ℕ, 283984814228651855 ≤ t →
    let a := w (2*t+1)
    let b := w t
    24 ≤ a+b → 3 ≤ a → 3 ≤ b →
    (∀ x, x < 3*t → w x + 3 ≤ a+b) →
    max (w (2*t-1)) (max (w (t-1)) (w (t+1))) + 2 ≤ a →
    a+b ≤ (Icc 1 (t-1)).sup (fun i => w (2*i+1) + max (w i) (w (i+1))) + 1

/-- Odd start. Both terms must jump relative to t. The odd term must
also beat t+2. The earlier maximum stops before the current block. -/
def H2 : Prop :=
  let w := fun x : ℕ => (x.primeFactors.erase 2).card
  ∀ t : ℕ, 283984814228651855 ≤ t →
    let a := w (2*t+1)
    let b := w (t+1)
    24 ≤ a+b → 3 ≤ a → 3 ≤ b →
    (∀ x, x ≤ 3*t+1 → w x + 3 ≤ a+b) →
    max (w t) (w (t+2)) + 2 ≤ a → w t + 2 ≤ b →
    a+b ≤ (Icc 1 (t-1)).sup (fun i => w (2*i+1) + max (w i) (w (i+1))) + 1

/-- If all prime divisors are 3, the integer is a power of 3. -/
lemma only_three (z : ℕ) (pos : 0 < z) (all : ∀ q : ℕ, q.Prime → q ∣ z → q = 3) :
    ∃ k : ℕ, z = 3^k := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases small : z = 1
    · exact ⟨0,small⟩
    obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd small
    rw [all p pr d] at d
    obtain ⟨v,rfl⟩ := d
    have dv : v ∣ 3*v := dvd_mul_left v 3
    obtain ⟨k,hk⟩ := ih v (by omega) (by omega) (fun q qp qd => all q qp (qd.trans dv))
    exact ⟨k+1,by rw [hk,pow_succ,mul_comm]⟩

/-- Odd and even powers of 3 have different residues modulo 4.
For the other moduli it suffices to test a single square. -/
lemma neighbour_not_power (x z : ℕ) (odd : Odd x) (five : 5 ∣ x) (seven : 7 ∣ x)
    (near : z+1 = 2*x ∨ 2*x+1 = z) (k : ℕ) : z ≠ 3^k := by
  rintro rfl
  obtain ⟨a,ha⟩ := odd
  rcases Nat.even_or_odd k with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · have parity : 3^(t+t) ≡ 1 [MOD 4] := by
      rw [← two_mul, pow_mul]
      simpa using (show (3:ℕ)^2 ≡ 1 [MOD 4] by decide).pow t
    change 3^(t+t) % 4 = 1 % 4 at parity
    have m : 3^(t+t) % 7 = 6 := by omega
    rw [pow_add,Nat.mul_mod] at m
    have bd := Nat.mod_lt (3^t) (by decide : 0 < 7)
    interval_cases e : (3:ℕ)^t % 7 <;> contradiction
  · have parity : 3^(2*t+1) ≡ 3 [MOD 4] := by
      rw [pow_succ, pow_mul]
      simpa using ((show (3:ℕ)^2 ≡ 1 [MOD 4] by decide).pow t).mul_right 3
    change 3^(2*t+1) % 4 = 3 % 4 at parity
    have plus : 2*x+1 = 3^(2*t+1) := by
      rcases near with h|h
      · rw [ha] at h
        generalize (3:ℕ)^(2*t+1) = y at parity h ⊢
        clear five seven
        omega
      · exact h
    have m : 3^(2*t+1) % 5 = 1 := by rw [← plus]; clear parity ha near seven; omega
    rw [pow_succ, two_mul, pow_add, Nat.mul_mod _ 3 5, Nat.mul_mod (3^t) (3^t) 5] at m
    have bd := Nat.mod_lt (3^t) (by decide : 0 < 5)
    interval_cases e : (3:ℕ)^t % 5 <;> contradiction

lemma third_prime (x : ℕ) (odd : Odd x) (three : ¬3 ∣ x) (five : 5 ∣ x) (seven : 7 ∣ x) :
    ∃ z q : ℕ, (z+1 = 2*x ∨ 2*x+1 = z) ∧ 3 ∣ z ∧ q.Prime ∧ q ≠ 3 ∧ q ∣ z := by
  have zex : ∃ z : ℕ, (z+1 = 2*x ∨ 2*x+1 = z) ∧ 3 ∣ z := by
    clear five seven odd
    have hmod := Nat.mod_add_div x 3
    have lo := Nat.mod_lt x (by decide : 0 < 3)
    by_cases h : 3 ∣ 2*x+1
    · exact ⟨_, .inr rfl, h⟩
    · have ne : x % 3 ≠ 0 := fun he => three (Nat.dvd_of_mod_eq_zero he)
      have rem : x % 3 = 2 := by
        by_contra neq
        apply h
        exact ⟨2*(x/3)+1,by omega⟩
      exact ⟨2*x-1,.inl (by omega),2*(x/3)+1,by omega⟩
  obtain ⟨z,h,d⟩ := zex
  have pos : 0 < z := by omega
  by_contra! no
  have every : ∀ q : ℕ, q.Prime → q ∣ z → q = 3 :=
    fun q qp qz => by by_contra ne; exact no z q h d qp ne qz
  obtain ⟨k,hk⟩ := only_three z pos every
  exact neighbour_not_power x z odd five seven h k hk

lemma card_along (a b : ℕ) (neigh : a+1=b ∨ b+1=a) :
    (a*b).primeFactors.card = a.primeFactors.card + b.primeFactors.card := by
  have cop : a.Coprime b := by
    rcases neigh with rfl|rfl
    · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    · exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm
  rw [cop.primeFactors_mul,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro p pa pb
  have dv := Nat.dvd_gcd (Nat.mem_primeFactors.mp pa).2.1 (Nat.mem_primeFactors.mp pb).2.1
  rw [cop.gcd_eq_one] at dv
  exact (Nat.mem_primeFactors.mp pa).1.not_dvd_one dv

/-- With k primes above 3 including 5 and 7, a consecutive pair
containing at least k+3 distinct primes starts at most at twice their product. -/
lemma upper (T : Finset ℕ) (pr : ∀ p ∈ T, Nat.Prime p)
    (high : ∀ p ∈ T, 5 ≤ p) (h5 : 5 ∈ T) (h7 : 7 ∈ T) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2*(∏ p ∈ T, p) ∧ T.card+3 ≤ (r*(r+1)).primeFactors.card := by
  let x := ∏ p ∈ T, p
  have pos : 0 < x := prod_pos fun p hp => (pr p hp).pos
  have eq : x.primeFactors = T := Nat.primeFactors_prod pr
  have avoid : ∀ q : ℕ, Nat.Prime q → q < 5 → ¬ q ∣ x := by
    intro q pq lt d
    have mem : q ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨pq,d,pos.ne'⟩
    rw [eq] at mem
    exact lt.not_ge (high q mem)
  have odd := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp (avoid 2 (by decide) (by decide)))
  have five : 5 ∣ x := dvd_prod_of_mem id h5
  have seven : 7 ∣ x := dvd_prod_of_mem id h7
  obtain ⟨z,q,near,d,qp,q3,qz⟩ := third_prime x odd (avoid 3 (by decide) (by decide)) five seven
  have zp : z ≠ 0 := by omega
  have two : 2 ≤ z.primeFactors.card := by
    have sub : ({q,3} : Finset ℕ) ⊆ z.primeFactors := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨qp,qz,zp⟩
      · exact Nat.mem_primeFactors.mpr ⟨by decide,d,zp⟩
    simpa [q3] using card_le_card sub
  have size : (2*x).primeFactors.card = T.card+1 := by
    rw [Nat.primeFactors_mul (by decide) pos.ne',eq, Nat.prime_two.primeFactors]
    have no : 2 ∉ T := fun h => (by decide : ¬5 ≤ 2) (high 2 h)
    simp [no]
  have sum := card_along (2*x) z near.symm
  rcases near with h|h
  · refine ⟨z,by omega,by omega,?_⟩
    rw [h,mul_comm z]
    omega
  · refine ⟨2*x,by omega,le_rfl,?_⟩
    rw [h]
    omega

/-- Remove any three factors while avoiding 3, 5 and 7 on the retained
side. The three removed odd primes cost at least 3·5·7. -/
lemma trim (S : Finset ℕ) (size : 3 ≤ S.card)
    (ps : ∀ p ∈ S, Nat.Prime p) (odd : 2 ∉ S) :
    ∃ T : Finset ℕ, T.card + 1 = S.card ∧ (∀ p ∈ T, Nat.Prime p) ∧
      (∀ p ∈ T, 5 ≤ p) ∧ 5 ∈ T ∧ 7 ∈ T ∧
      3 * (∏ p ∈ T, p) ≤ ∏ p ∈ S, p := by
  have er (s : Finset ℕ) (i : ℕ) : s.card ≤ (s.erase i).card+1 := by
    by_cases h : i ∈ s
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  have enough : S.card-3 ≤ (((S.erase 3).erase 5).erase 7).card := by
    have h := er S 3
    have h' := er (S.erase 3) 5
    have h'' := er ((S.erase 3).erase 5) 7
    omega
  obtain ⟨U,us,uc⟩ := exists_subset_card_eq enough
  have info (p : ℕ) (hp : p ∈ U) : p ≠ 7 ∧ p ≠ 5 ∧ p ≠ 3 ∧ p ∈ S := by
    simpa only [mem_erase] using us hp
  have sub : U ⊆ S := fun p h => (info p h).2.2.2
  have no5 : 5 ∉ U := fun h => (info 5 h).2.1 rfl
  have no7 : 7 ∉ U := fun h => (info 7 h).1 rfl
  have low (p : ℕ) (hp : p ∈ S) : 3 ≤ p ∧ (p ≠ 3 → 5 ≤ p) ∧ (p ≠ 3 → p ≠ 5 → 7 ≤ p) := by
    have pr := ps p hp
    have h := pr.two_le
    have ne : p ≠ 2 := fun he => odd (he ▸ hp)
    have o := pr.odd_of_ne_two ne
    obtain ⟨a,ha⟩ := o
    omega
  have three : (S \ U).card = 3 := by rw [card_sdiff_of_subset sub]; omega
  have price : 105 ≤ ∏ p ∈ S \ U, p := by
    obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp three
    have get (q : ℕ) (h : q ∈ ({a,b,c} : Finset ℕ)) : q ∈ S :=
      (mem_sdiff.mp (e.symm ▸ h)).1
    have ha := low a (get a (by simp))
    have hb := low b (get b (by simp))
    have hc := low c (get c (by simp))
    rw [e, prod_insert (by simp [ab,ac]), prod_insert (by simp [bc]), prod_singleton]
    have mult (x y z : ℕ) (u : 3 ≤ x) (v : 5 ≤ y) (w : 7 ≤ z) : 105 ≤ x * (y*z) :=
      Nat.mul_le_mul u (Nat.mul_le_mul v w)
    have perm : (3 ≤ a ∧ 5 ≤ b ∧ 7 ≤ c) ∨ (3 ≤ a ∧ 5 ≤ c ∧ 7 ≤ b) ∨
        (3 ≤ b ∧ 5 ≤ a ∧ 7 ≤ c) ∨ (3 ≤ b ∧ 5 ≤ c ∧ 7 ≤ a) ∨
        (3 ≤ c ∧ 5 ≤ a ∧ 7 ≤ b) ∨ (3 ≤ c ∧ 5 ≤ b ∧ 7 ≤ a) := by omega
    rcases perm with h|h|h|h|h|h <;>
      simpa only [mul_comm,mul_assoc,mul_left_comm] using mult _ _ _ h.1 h.2.1 h.2.2
  refine ⟨insert 5 (insert 7 U),?_,?_,?_,by simp,by simp,?_⟩
  · rw [card_insert_of_notMem (by simp [no5]),card_insert_of_notMem no7]
    omega
  · intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|hp
    · decide
    · decide
    · exact ps p (sub hp)
  · intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|hp
    · decide
    · decide
    · exact (low p (sub hp)).2.1 (info p hp).2.2.1
  · rw [prod_insert (by simp [no5]),prod_insert no7,← prod_sdiff sub]
    simpa only [← mul_assoc, show (3:ℕ)*5*7 = 105 from rfl] using
      Nat.mul_le_mul_right (∏ p ∈ U, p) price

/-- A failed improvement at m bounds the odd support of every integer
up to, but not including, 3m/2. -/
lemma cap (n m : ℕ) (hn : 24 ≤ n)
    (past : ∀ r : ℕ, 1 ≤ r → r < m → (r*(r+1)).primeFactors.card < n)
    (x : ℕ) (small : 2*x < 3*m) : (x.primeFactors.erase 2).card + 3 ≤ n := by
  by_contra! h
  obtain ⟨S,sub,sc⟩ := exists_subset_card_eq (show n-2 ≤ (x.primeFactors.erase 2).card by omega)
  have info (p : ℕ) (hp : p ∈ S) := mem_erase.mp (sub hp)
  have ps : ∀ p ∈ S, Nat.Prime p :=
    fun p hp => (Nat.mem_primeFactors.mp (info p hp).2).1
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  have xp := (Nat.mem_primeFactors.mp (info a ha).2).2.2
  have dvd : (∏ p ∈ S,p) ∣ x :=
    (prod_dvd_prod_of_subset S x.primeFactors id (fun p hp => (info p hp).2)).trans
      (Nat.prod_primeFactors_dvd x)
  have le := Nat.le_of_dvd (Nat.pos_of_ne_zero xp) dvd
  obtain ⟨T,tc,pt,hi,h5,h7,cheap⟩ :=
    trim S (by omega) ps (fun h2 => (info 2 h2).1 rfl)
  obtain ⟨r,rp,ru,rich⟩ := upper T pt hi h5 h7
  have lt := past r rp (by omega)
  omega

/-- Exact score of a consecutive pair, after removing its unique factor 2. -/
lemma score (w : ℕ → ℕ) (hw : ∀ t : ℕ, w t = (t.primeFactors.erase 2).card)
    (u : ℕ) (pos : 1 ≤ u) :
    (u*(u+1)).primeFactors.card = w u + w (u+1) + 1 := by
  rw [card_along u (u+1) (.inl rfl),hw,hw]
  have iff2 (x : ℕ) (xp : 1 ≤ x) : 2 ∈ x.primeFactors ↔ 2 ∣ x := by
    rw [Nat.mem_primeFactors]
    simp [Nat.prime_two, show x ≠ 0 by omega]
  rcases Nat.even_or_odd u with ⟨c,h⟩ | ⟨c,h⟩
  · have u2 := (iff2 u pos).mpr (by omega)
    have v2 : 2 ∉ (u+1).primeFactors := fun hh => (by have := (iff2 (u+1) (by omega)).mp hh; omega)
    rw [card_erase_of_mem u2,erase_eq_of_notMem v2]
    have := card_pos.mpr ⟨2,u2⟩
    omega
  · have v2 := (iff2 (u+1) (by omega)).mpr (by omega)
    have u2 : 2 ∉ u.primeFactors := fun hh => (by have := (iff2 u pos).mp hh; omega)
    rw [card_erase_of_mem v2,erase_eq_of_notMem u2]
    have := card_pos.mpr ⟨2,v2⟩
    omega

lemma double (w : ℕ → ℕ) (hw : ∀ t : ℕ, w t = (t.primeFactors.erase 2).card)
    (u : ℕ) (pos : 1 ≤ u) : w (2*u) = w u := by
  rw [hw,hw,Nat.primeFactors_mul (by decide) (by omega),Nat.prime_two.primeFactors]
  congr 1
  ext p
  simp only [mem_erase,mem_union,mem_singleton]
  tauto

lemma under (w : ℕ → ℕ) (hw : ∀ t : ℕ, w t = (t.primeFactors.erase 2).card)
    (m n t : ℕ) (hn : 24 ≤ n) (past : ∀ r : ℕ, 1 ≤ r → r < m → (r*(r+1)).primeFactors.card < n)
    (lo : 1 ≤ t) (hi : 2*t ≤ m) :
    (Icc 1 (t-1)).sup (fun i => w (2*i+1) + max (w i) (w (i+1))) + 2 ≤ n := by
  suffices (Icc 1 (t-1)).sup (fun i => w (2*i+1) + max (w i) (w (i+1))) ≤ n-2 by omega
  apply Finset.sup_le
  intro i mem
  obtain ⟨a,b⟩ := mem_Icc.mp mem
  have e := past (2*i) (by omega) (by omega)
  have o := past (2*i+1) (by omega) (by omega)
  rw [score w hw _ (by omega),double w hw _ a] at e
  rw [score w hw _ (by omega),show 2*i+1+1 = 2*(i+1) by omega,double w hw _ (by omega)] at o
  omega

/-- An improvement in the pair score supplies exactly the requested
number of distinct prime divisors, even if the score overshoots. -/
lemma extract_primes (n r : ℕ) (many : n ≤ (r*(r+1)).primeFactors.card) :
    ∃ S : Finset ℕ, S.card = n ∧ (∀ p ∈ S, Nat.Prime p) ∧
      (∏ p ∈ S, p) ∣ r*(r+1) := by
  obtain ⟨S,sub,sc⟩ := exists_subset_card_eq many
  exact ⟨S,sc,fun p hp => (Nat.mem_primeFactors.mp (sub hp)).1,
    (prod_dvd_prod_of_subset S _ id sub).trans (Nat.prod_primeFactors_dvd _)⟩

theorem main : H1 → H2 → OMA.R_oeis_a059958_R1_H2_R1.H3 := by
  intro evenCase oddCase n m hn hm hit _
  change 567969628457303709 < m at hm
  change n+1 ≤ (m*(m+1)).primeFactors.card at hit
  by_contra fail
  have past : ∀ r : ℕ, 1 ≤ r → r < m → (r*(r+1)).primeFactors.card < n := by
    intro r pos lt
    by_contra! many
    exact fail ⟨r,pos,lt,extract_primes n r many⟩
  let w := fun x : ℕ => (x.primeFactors.erase 2).card
  have hw (x : ℕ) : w x = (x.primeFactors.erase 2).card := rfl
  have bound : ∀ x : ℕ, 2*x < 3*m → w x + 3 ≤ n := cap n m hn past
  have prev (r : ℕ) (rp : 1 ≤ r) (lt : r < m) : w r + w (r+1) + 2 ≤ n := by
    have h := past r rp lt
    rw [score w hw r rp] at h
    omega
  rw [score w hw m (by omega)] at hit
  rcases Nat.even_or_odd m with ⟨t,ht⟩|⟨t,ht⟩
  · rw [← two_mul] at ht
    subst m
    have big : 283984814228651855 ≤ t := by omega
    have pre := under w hw _ _ t hn past (by omega) le_rfl
    have pa := bound (2*t+1) (by omega)
    have pb := bound t (by omega)
    have first := prev (2*t-1) (by omega) (by omega)
    have second := prev (t-1) (by omega) (by omega)
    have third := prev t (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega),double w hw t (by omega)] at first
    rw [Nat.sub_add_cancel (by omega)] at second
    rw [double w hw t (by omega)] at hit
    have wide : ∀ x, x < 3*t → w x + 3 ≤ w (2*t+1) + w t :=
      fun x hx => (bound x (by omega)).trans (by omega)
    have step : w (2*t+1) + w t ≤
        (Icc 1 (t-1)).sup (fun i => w (2*i+1) + max (w i) (w (i+1))) + 1 :=
      evenCase t big (by change 24 ≤ w (2*t+1) + w t; omega)
        (by change 3 ≤ w (2*t+1); omega) (by change 3 ≤ w t; omega) wide
        (by change max (w (2*t-1)) (max (w (t-1)) (w (t+1))) + 2 ≤ w (2*t+1); omega)
    omega
  · subst m
    have big : 283984814228651855 ≤ t := by omega
    have pre := under w hw _ _ t hn past (by omega) (by omega)
    have pa := bound (2*t+1) (by omega)
    have pb := bound (t+1) (by omega)
    have first := prev (2*t) (by omega) (by omega)
    have second := prev t (by omega) (by omega)
    have third := prev (t+1) (by omega) (by omega)
    rw [show t+1+1 = t+2 by omega] at third
    rw [double w hw t (by omega)] at first
    rw [show 2*t+1+1=2*(t+1) by omega,double w hw _ (by omega)] at hit
    have wide : ∀ x, x ≤ 3*t+1 → w x + 3 ≤ w (2*t+1) + w (t+1) :=
      fun x hx => (bound x (by omega)).trans (by omega)
    have step : w (2*t+1) + w (t+1) ≤
        (Icc 1 (t-1)).sup (fun i => w (2*i+1) + max (w i) (w (i+1))) + 1 :=
      oddCase t big (by change 24 ≤ w (2*t+1) + w (t+1); omega)
        (by change 3 ≤ w (2*t+1); omega) (by change 3 ≤ w (t+1); omega) wide
        (by change max (w t) (w (t+2)) + 2 ≤ w (2*t+1); omega)
        (by change w t + 2 ≤ w (t+1); omega)
    omega

end OMA.R_oeis_a059958_R1_H2_R1_H3_R2

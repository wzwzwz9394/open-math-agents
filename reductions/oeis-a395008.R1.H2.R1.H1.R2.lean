import OMAReductions.R_oeis_a395008_R1_H2_R1
import Mathlib

/-!
# Diagonal slices of the sphere in OEIS A395008

For s = x+y+z the two successive gaps have Eisenstein norm
D = (3n−s²)/2. A sufficient cap condition is 296s² ≥ 645n.
We give a one-variable search criterion using only parity of valuations
of D. The three stated exceptions to this stronger test are checked
directly for the original width bound.
-/

namespace OMA.R_oeis_a395008_R1_H2_R1_H1_R2

/-- Even radii squared. Write n = 2m and s = 2t. -/
def H1 : Prop :=
  ∀ m : ℕ, 1258 < 2*m → Squarefree (2*m) →
    ∃ t D : ℕ, 2*t^2 + D = 3*m ∧ 296*D ≤ 243*m ∧
      ∀ p : ℕ, p.Prime → p%3 = 2 → Even (D.factorization p)

/-- For n = 4m+1 the odd sum 2t+1 gives an odd norm. -/
def H2 : Prop :=
  ∀ m : ℕ, 1258 < 4*m+1 → Squarefree (4*m+1) → 4*m+1 ≠ 3397 →
    ∃ t D : ℕ, 2*t*(t+1) + D = 6*m+1 ∧ 592*D ≤ 243*(4*m+1) ∧
      ∀ p : ℕ, p.Prime → p%3 = 2 → Even (D.factorization p)

/-- For n = 8m+3 remove the forced factor 4 from the norm.
Here D is the difference between 3m+1 and a triangular number. -/
def H3 : Prop :=
  ∀ m : ℕ, 1258 < 8*m+3 → Squarefree (8*m+3) → 8*m+3 ≠ 1387 → 8*m+3 ≠ 3259 →
    ∃ t D : ℕ, t*(t+1) + 2*D = 6*m+2 ∧ 2368*D ≤ 243*(8*m+3) ∧
      ∀ p : ℕ, p.Prime → p%3 = 2 → Even (D.factorization p)

lemma four_of_even (a b : ℤ) (h : 2 ∣ a^2+a*b+b^2) : 4 ∣ a^2+a*b+b^2 := by
  have red : (a : ZMod 2)^2 + a*b + b^2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by simpa using h :
      ((2:ℕ) : ℤ) ∣ a^2+a*b+b^2)
    push_cast at this
    exact this
  have chk : ∀ x y : ZMod 2, x^2+x*y+y^2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha,hb⟩ := chk _ _ red
  obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb
  refine ⟨x^2+x*y+y^2, ?_⟩
  rw [hx,hy]
  norm_num
  ring

/-- A collision on a square grid produces a positive multiple of p
strictly below 3p. Parity rules out 2p. -/
lemma grid {p : ℕ} (odd : p%2 = 1) (r : ZMod p) (root : r^2+r+1 = 0) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (p:ℤ) := by
  let k := p.sqrt
  by_cases hsq : k*k = p
  · refine ⟨k,0,?_⟩
    simp [sq,← Nat.cast_mul,hsq]
  have small : (k:ℤ)^2 < (p:ℤ) := by
    rw [sq,← Nat.cast_mul]
    exact Int.ofNat_lt.mpr (lt_of_le_of_ne (Nat.sqrt_le p) hsq)
  let : NeZero p := ⟨by omega⟩
  let f : Fin (k+1) × Fin (k+1) → ZMod p := fun v => v.1.val - r*v.2.val
  have gap : Fintype.card (ZMod p) < Fintype.card (Fin (k+1) × Fin (k+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨⟨i,j⟩,⟨u,v⟩,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f gap
  let a : ℤ := (i.val:ℤ) - u.val
  let b : ℤ := (j.val:ℤ) - v.val
  have rel : (a:ZMod p) = r*b := by
    unfold a b
    push_cast
    dsimp only [f] at h
    linear_combination h
  have dvd : (p:ℤ) ∣ a^2+a*b+b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [rel]
    linear_combination (b:ZMod p)^2*root
  have ap : a^2 ≤ (k:ℤ)^2 := by
    have ar : -(k:ℤ) ≤ a ∧ a ≤ k := by unfold a; omega
    nlinarith [ar.1,ar.2]
  have bp : b^2 ≤ (k:ℤ)^2 := by
    have br : -(k:ℤ) ≤ b ∧ b ≤ k := by unfold b; omega
    nlinarith [br.1,br.2]
  have pos : 0 < a^2+a*b+b^2 := by
    by_contra! bad
    have az : a = 0 := by nlinarith [sq_nonneg (a+b),sq_nonneg b]
    have bz : b = 0 := by nlinarith
    exact ne (Prod.ext (Fin.ext (by change i.val = u.val; unfold a at az; omega)) (Fin.ext (by change j.val = v.val; unfold b at bz; omega)))
  have top : a^2+a*b+b^2 < 3*(p:ℤ) := by nlinarith [sq_nonneg (a-b)]
  obtain ⟨m,hm⟩ := dvd
  rw [hm] at pos top
  have mpos : 0 < m := by by_contra! hh; nlinarith
  have mlt : m < 3 := by by_contra! hh; nlinarith
  refine ⟨a,b,?_⟩
  rcases (by omega : m = 1 ∨ m = 2) with e|e
  · simpa [e] using hm
  · rw [e] at hm
    have := four_of_even a b (by omega)
    omega

lemma prime_norm {p : ℕ} (hp : p.Prime) (ok : p%3 ≠ 2) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (p:ℤ) := by
  by_cases he : p = 3
  · subst p; exact ⟨1,1,by norm_num⟩
  have odd : p%2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have nd : ¬3 ∣ p := fun h =>
    (hp.eq_one_or_self_of_dvd 3 h).elim (by omega) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
    omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 hd
  have nu : (u : ZMod p) ≠ 1 := by
    intro h
    have : u = 1 := Units.ext h
    simp [this] at hu
  have cube : (u : ZMod p)^3 = 1 := by
    have := pow_orderOf_eq_one u
    rw [hu] at this
    simpa using congrArg (fun x : (ZMod p)ˣ => x.val) this
  apply grid odd (u:ZMod p)
  apply (mul_eq_zero.mp (show ((u:ZMod p)-1)*((u:ZMod p)^2+u+1) = 0 by
    linear_combination cube)).resolve_left
  exact sub_ne_zero.mpr nu

lemma norm_mul (m n : ℕ)
    (hm : ∃ a b : ℤ, a^2+a*b+b^2 = (m:ℤ)) (hn : ∃ a b : ℤ, a^2+a*b+b^2 = (n:ℤ)) :
    ∃ a b : ℤ, a^2+a*b+b^2 = ((m*n:ℕ):ℤ) := by
  obtain ⟨a,b,hab⟩ := hm
  obtain ⟨c,d,hcd⟩ := hn
  refine ⟨a*c-b*d,a*d+b*c+b*d,?_⟩
  rw [Nat.cast_mul,← hab,← hcd]
  ring

theorem norm_of_parity (D : ℕ)
    (h : ∀ p : ℕ, p.Prime → p%3 = 2 → Even (D.factorization p)) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (D:ℤ) := by
  by_cases hd : D = 0
  · exact ⟨0,0,by simp [hd]⟩
  let P (m : ℕ) := ∃ a b : ℤ, a^2+a*b+b^2 = (m:ℤ)
  have unit : P 1 := ⟨1,0,by norm_num⟩
  change P D
  conv => arg 1; rw [Nat.prod_primeFactors_pow_factorization hd]
  refine Finset.prod_induction _ P norm_mul unit ?_
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  by_cases e : p%3 = 2
  · obtain ⟨j,hj⟩ := h p pp e
    rw [hj,pow_add]
    exact ⟨(p^j:ℕ),0,by simp [sq]⟩
  · have aux (k : ℕ) : P (p^k) := by
      induction k with
      | zero => simpa using unit
      | succ k ih =>
        rw [pow_succ]
        exact norm_mul _ _ ih (prime_norm pp e)
    exact aux _

lemma inert_zero {p : ℕ} [Fact p.Prime] (he : p%3 = 2)
    (a b : ZMod p) (h : a^2+a*b+b^2 = 0) : a = 0 ∧ b = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hb : b = 0
  · simp [hb] at h
    exact ⟨h,hb⟩
  let r := a/b
  have root : r^2+r+1 = 0 := by
    unfold r
    field_simp
    linear_combination h
  have r3 : r^3 = 1 := by linear_combination (r-1)*root
  have rn : r ≠ 0 := fun hh => by simp [hh] at r3
  have e := ZMod.pow_card_sub_one_eq_one rn
  rw [show p-1 = 3*(p/3)+1 by omega, pow_succ,pow_mul,r3,one_pow,one_mul] at e
  rw [e] at root
  have d : p ∣ 3 := by
    apply (ZMod.natCast_eq_zero_iff 3 p).mp
    norm_num at root ⊢
    exact root
  have := (Nat.dvd_prime Nat.prime_three).mp d
  have := hp.two_le
  omega

lemma parity_of_norm (D : ℕ) (norm : ∃ a b : ℤ, a^2+a*b+b^2 = (D:ℤ)) :
    ∀ p : ℕ, p.Prime → p%3 = 2 → Even (D.factorization p) := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro p hp he
    by_cases hd : D = 0
    · simp [hd]
    by_cases dv : p ∣ D
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨a,b,h⟩ := norm
      have red : (a:ZMod p)^2 + a*b + b^2 = 0 := by
        have co := congrArg (fun k : ℤ => (k:ZMod p)) h
        push_cast at co
        exact co.trans ((ZMod.natCast_eq_zero_iff _ _).mpr dv)
      obtain ⟨ha,hb⟩ := inert_zero he _ _ red
      obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
      obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
      let m := (u^2+u*v+v^2).toNat
      have nn : 0 ≤ u^2+u*v+v^2 := by nlinarith [sq_nonneg (u+v)]
      have mnorm : u^2+u*v+v^2 = (m:ℤ) := (Int.toNat_of_nonneg nn).symm
      have dm : D = p^2*m := by
        apply Int.ofNat_inj.mp
        push_cast
        rw [← h,hu,hv,← mnorm]
        ring
      have mn : m ≠ 0 := by intro e; simp [e] at dm; contradiction
      have smaller : m < D := by
        rw [dm]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero mn) (one_lt_pow₀ hp.one_lt (by decide))
      obtain ⟨t,ht⟩ := ih m smaller ⟨u,v,mnorm⟩ p hp he
      rw [dm,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) mn, Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,hp.factorization_self,ht]
      exact ⟨1+t,by simp; omega⟩
    · simp [Nat.factorization_eq_zero_of_not_dvd dv]

lemma gaps (a b : ℤ) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ u^2+u*v+v^2 = a^2+a*b+b^2 := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · exact ⟨a,b,ha,hb,rfl⟩
    · by_cases hc : 0 ≤ a+b
      · exact ⟨a+b,-b,hc,by omega,by ring⟩
      · exact ⟨-(a+b),a,by omega,ha,by ring⟩
  · by_cases hb : 0 ≤ b
    · by_cases hc : 0 ≤ a+b
      · exact ⟨a+b,-a,hc,by omega,by ring⟩
      · exact ⟨-(a+b),b,by omega,hb,by ring⟩
    · exact ⟨-a,-b,by omega,by omega,by ring⟩

lemma assemble (n s a b : ℤ) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (eq : s^2 + 2*(a^2+a*b+b^2) = 3*n) (cap : 645*n ≤ 296*s^2)
    (dvd : 3 ∣ s-(a+2*b)) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ s = (x:ℤ)+y+z ∧ n = (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 ∧
      148*((x:ℤ)-z)^2 ≤ 81*n := by
  obtain ⟨z,hz⟩ := dvd
  have pos : 0 ≤ z := by
    have h : (a+2*b)^2 ≤ s^2 := by nlinarith [sq_nonneg a,sq_nonneg s]
    by_contra! hneg
    have : s < a+2*b := by omega
    nlinarith
  let y := z+b
  let x := y+a
  have zy : z ≤ y := by unfold y; omega
  have yx : y ≤ x := by unfold x; omega
  have norm : n = x^2+y^2+z^2 := by
    unfold x y
    have he : s = a+2*b+3*z := by omega
    rw [he] at eq
    linarith only [eq]
  have width : 148*(x-z)^2 ≤ 81*n := by
    rw [show x-z = a+b by unfold x y; ring]
    nlinarith only [cap,eq,sq_nonneg (a-b)]
  refine ⟨x.toNat,y.toNat,z.toNat,by omega,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ x),Int.toNat_of_nonneg (by omega : 0 ≤ y),
    Int.toNat_of_nonneg pos]
  exact ⟨by unfold x y; omega,norm,width⟩

theorem cap_triple {n s D : ℕ} (eq : s^2+2*D = 3*n) (cap : 645*n ≤ 296*s^2)
    (norm : ∃ a b : ℤ, a^2+a*b+b^2 = (D:ℤ)) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ s = x+y+z ∧ n = x^2+y^2+z^2 ∧ 148*(x-z)^2 ≤ 81*n := by
  obtain ⟨u,v,huv⟩ := norm
  obtain ⟨a,b,ha,hb,hab⟩ := gaps u v
  have h : (s:ℤ)^2 + 2*(a^2+a*b+b^2) = 3*(n:ℤ) := by
    rw [hab,huv]
    exact_mod_cast eq
  have bound : 645*(n:ℤ) ≤ 296*(s:ℤ)^2 := by exact_mod_cast cap
  have div : 3 ∣ ((s:ℤ)-(a+2*b))*(s-(b+2*a)) := by
    refine ⟨(n:ℤ)-s*(a+b)+a*b,?_⟩
    linear_combination h
  have result : ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧
      (s:ℤ) = (x:ℤ)+y+z ∧ (n:ℤ) = (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 ∧ 148*((x:ℤ)-z)^2 ≤ 81*(n:ℤ) := by
    rcases Int.prime_three.dvd_mul.mp div with e|e
    · exact assemble _ _ _ _ (by positivity) ha hb h bound e
    · exact assemble _ _ _ _ (by positivity) hb ha (by linear_combination h) bound e
  obtain ⟨x,y,z,zy,yx,hs,he,hw⟩ := result
  refine ⟨x,y,z,zy,yx,by exact_mod_cast hs,by exact_mod_cast he,?_⟩
  rw [← Int.ofNat_le, Nat.cast_mul, Nat.cast_pow, Int.ofNat_sub (zy.trans yx)]
  exact_mod_cast hw

/-- Exact test on each fixed sum in the cap. The loss relative to the
target is only in restricting the sum, not in the valuation test. -/
theorem slice_iff {n s : ℕ} (cap : 645*n ≤ 296*s^2) :
    (∃ D : ℕ, s^2+2*D = 3*n ∧ ∀ p : ℕ, p.Prime → p%3 = 2 → Even (D.factorization p)) ↔
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ s = x+y+z ∧ n = x^2+y^2+z^2 ∧
      148*(x-z)^2 ≤ 81*n := by
  constructor
  · rintro ⟨D,eq,par⟩
    exact cap_triple eq cap (norm_of_parity D par)
  · rintro ⟨x,y,z,zy,yx,rfl,rfl,_⟩
    let D := (x-y)^2+(x-y)*(y-z)+(y-z)^2
    have h : (D:ℤ) = ((x:ℤ)-y)^2+((x:ℤ)-y)*((y:ℤ)-z)+((y:ℤ)-z)^2 := by
      unfold D
      push_cast [Int.ofNat_sub yx,Int.ofNat_sub zy]
      ring
    refine ⟨D,?_,parity_of_norm D ⟨(x:ℤ)-y,(y:ℤ)-z,h.symm⟩⟩
    apply Int.ofNat_inj.mp
    push_cast
    rw [h]
    ring

theorem from_slice {n s D : ℕ} (eq : s^2+2*D = 3*n) (cap : 645*n ≤ 296*s^2)
    (norm : ∃ a b : ℤ, a^2+a*b+b^2 = (D:ℤ)) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ n = x^2+y^2+z^2 ∧ 148*(x-z)^2 ≤ 81*n := by
  obtain ⟨x,y,z,hz,hy,_,h⟩ := cap_triple eq cap norm
  exact ⟨x,y,z,hz,hy,h⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a395008_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ n hn sf eight
  by_cases e₁ : n = 1387
  · subst n; exact ⟨35,9,9,by decide⟩
  by_cases e₂ : n = 3259
  · subst n; exact ⟨53,15,15,by decide⟩
  by_cases e₃ : n = 3397
  · subst n; exact ⟨54,16,15,by decide⟩
  by_cases ev : 2 ∣ n
  · obtain ⟨m,rfl⟩ := ev
    obtain ⟨t,D,eq,sz,par⟩ := h₁ m hn sf
    exact from_slice (s := 2*t) (by nlinarith) (by nlinarith) (norm_of_parity D par)
  by_cases one : n%4 = 1
  · obtain ⟨m,rfl⟩ : ∃ m, n = 4*m+1 := ⟨n/4,by omega⟩
    obtain ⟨t,D,eq,sz,par⟩ := h₂ m hn sf e₃
    exact from_slice (s := 2*t+1) (by nlinarith) (by nlinarith) (norm_of_parity D par)
  obtain ⟨m,rfl⟩ : ∃ m, n = 8*m+3 := ⟨n/8,by omega⟩
  obtain ⟨t,D,eq,sz,par⟩ := h₃ m hn sf e₁ e₂
  obtain ⟨a,b,h⟩ := norm_of_parity D par
  apply from_slice (s := 2*t+1) (D := 4*D) (by nlinarith) (by nlinarith)
  refine ⟨2*a,2*b,?_⟩
  push_cast
  linear_combination 4*h

end OMA.R_oeis_a395008_R1_H2_R1_H1_R2

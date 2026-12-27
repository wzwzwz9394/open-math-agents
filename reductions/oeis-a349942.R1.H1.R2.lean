import OMAReductions.R_oeis_a349942_R1

-- Reduction oeis-a349942.R1.H1.R2 of step oeis-a349942.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a349942_R1_H1_R2

open OMA.S_oeis_a349942

-- After removing powers of 16, use the two-square theorem on the
-- residual. The residue modulo 5 or cancellation of 25 gives the
-- required shape of the squares. The odd part is chosen to be 1
-- modulo 4. A failure after sieving to the cube root then requires
-- two distinct large primes congruent to 3 modulo 4. The two
-- estimates below compare survivors and such failures with the
-- same initial count. The exceptional values have direct witnesses.

-- For each quartic pair in the box, R is the remaining amount to
-- write as two squares. Truncated differences equal to zero are excluded.
-- Keep more than half the pairs when the cutoff for primes congruent
-- to three modulo four rises from the fourth root to the cube root.
def H1 : Prop :=
  ∀ n : ℕ, ¬ 16 ∣ n → n ∉ ({7,23,31,44,103,607,892} : Finset ℕ) →
    let W := Fin (n.sqrt.sqrt+1) × Fin ((25*n).sqrt.sqrt+1)
    let R (v : W) := 25*n - (25*v.1.val^4 + v.2.val^4)
    let sift (j : ℕ) := {v : W |
      (∃ k u : ℕ, R v = 2^k*u ∧ u%4=1) ∧
      ∀ p ∈ (R v).primeFactors, p%4=3 → R v < p^j}
    (sift 4).ncard < 2*(sift 3).ncard

-- Bound the number of pairs for which two distinct large primes
-- of this class occur, with a cofactor free of all primes of the class.
def H2 : Prop :=
  ∀ n : ℕ, ¬ 16 ∣ n → n ∉ ({303,511} : Finset ℕ) →
    let W := Fin (n.sqrt.sqrt+1) × Fin ((25*n).sqrt.sqrt+1)
    let R (v : W) := 25*n - (25*v.1.val^4 + v.2.val^4)
    let sift (j : ℕ) := {v : W |
      (∃ k u : ℕ, R v = 2^k*u ∧ u%4=1) ∧
      ∀ p ∈ (R v).primeFactors, p%4=3 → R v < p^j}
    let pairs := {v : W | ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p%4=3 ∧ q%4=3 ∧
      p<q ∧ R v<p^3 ∧ 0<t ∧ R v=p*q*t ∧ ∀ r ∈ t.primeFactors, r%4≠3}
    2*pairs.ncard ≤ (sift 4).ncard

lemma positive_iff (n : ℕ) : 0 < a n ↔
    ∃ x y z w : ℕ, 25*x^4+25*y^2+z^4+w^2 = 25*n := by
  let R := {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  let S := Set.Iic (25*n)
  have hs : S.Finite := Set.finite_Iic _
  have hf : R.Finite := by
    apply (hs.prod (hs.prod (hs.prod hs))).subset
    rintro ⟨x,y,z,w⟩ ⟨hd,he⟩
    change 25 ∣ z^4+w^2 at hd
    change x^4 + y^2 + (z^4 + w^2) / 25 = n at he
    have hw := Nat.mul_div_cancel' hd
    have h₁ := Nat.le_self_pow (by decide : 4 ≠ 0) x
    have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) y
    have h₃ := Nat.le_self_pow (by decide : 4 ≠ 0) z
    have h₄ := Nat.le_self_pow (by decide : 2 ≠ 0) w
    change x ≤ 25*n ∧ y ≤ 25*n ∧ z ≤ 25*n ∧ w ≤ 25*n
    omega
  change 0 < R.ncard ↔ _
  rw [Set.ncard_pos hf]
  constructor
  · rintro ⟨⟨x,y,z,w⟩,hd,he⟩
    change 25 ∣ z^4+w^2 at hd
    change x^4 + y^2 + (z^4 + w^2) / 25 = n at he
    have := Nat.mul_div_cancel' hd
    exact ⟨x,y,z,w,by omega⟩
  · rintro ⟨x,y,z,w,h⟩
    refine ⟨(x,y,z,w),?_⟩
    change 25 ∣ z^4+w^2 ∧ x^4+y^2+(z^4+w^2)/25=n
    omega

lemma scale16 {n : ℕ} (h : 0 < a n) : 0 < a (16*n) := by
  obtain ⟨x,y,z,w,h⟩ := (positive_iff n).mp h
  exact (positive_iff _).mpr ⟨2*x,4*y,2*z,4*w,by linarith⟩

lemma all_of_primitive (h : ∀ n, ¬ 16 ∣ n → 0 < a n) : ∀ n, 0 < a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact (positive_iff _).mpr ⟨0,0,0,0,by decide⟩
    by_cases hm : 16 ∣ n
    · obtain ⟨m,rfl⟩ := hm
      exact scale16 (ih m (by omega))
    exact h n hm

lemma cancel25 {n : ℕ} (h : ∃ r s : ℕ, 25*n = r^2+s^2) :
    ∃ r s : ℕ, n = r^2+s^2 := by
  rw [Nat.eq_sq_add_sq_iff] at h ⊢
  intro p hp h3
  obtain ⟨hpr,hpd,hn⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpr⟩
  have he := h p (Nat.mem_primeFactors.mpr
    ⟨hpr,dvd_mul_of_dvd_right hpd _,mul_ne_zero (by decide) hn⟩) h3
  have h5 : ¬ p ∣ 25 := by
    intro hd
    have hp5 := hpr.dvd_of_dvd_pow (show p ∣ 5^2 from hd)
    have hp1 := hpr.one_lt
    have hle := Nat.le_of_dvd (by decide) hp5
    interval_cases p <;> norm_num at *
  rwa [padicValNat.mul (by decide) hn, padicValNat.eq_zero_of_not_dvd h5,
    zero_add] at he

lemma force_five {z r s : ℕ} (h : 5 ∣ z^4+r^2+s^2) (hz : ¬ 5 ∣ z) :
    5 ∣ r ∨ 5 ∣ s := by
  have hf : ∀ x y w : Fin 5, (x.val^4+y.val^2+w.val^2)%5 = 0 →
      x.val ≠ 0 → y.val = 0 ∨ w.val = 0 := by decide
  have he := hf ⟨z%5,Nat.mod_lt _ (by decide)⟩ ⟨r%5,Nat.mod_lt _ (by decide)⟩
    ⟨s%5,Nat.mod_lt _ (by decide)⟩
  simp only at he
  have hh (u : ℕ) : u%5 ≡ u [MOD 5] := Nat.mod_mod _ _
  have hm := (((hh z).pow 4).add ((hh r).pow 2)).add ((hh s).pow 2)
  apply Or.imp Nat.dvd_of_mod_eq_zero Nat.dvd_of_mod_eq_zero
  exact he (hm.trans (show z^4 + r^2 + s^2 ≡ 0 [MOD 5] from Nat.mod_eq_zero_of_dvd h))
    (fun h' => hz (Nat.dvd_of_mod_eq_zero h'))

lemma arrange {n x z r s : ℕ} (he : 25*x^4+z^4+(r^2+s^2)=25*n) :
    0 < a n := by
  apply (positive_iff _).mpr
  by_cases hz : 5 ∣ z
  · obtain ⟨t,rfl⟩ := hz
    have ht : (5*t)^4 = 25*(25*t^4) := by ring
    rw [ht] at he
    have hd : 25 ∣ r^2+s^2 := by omega
    obtain ⟨m,hm⟩ := hd
    obtain ⟨b,d,hbd⟩ := cancel25 (n:=m) ⟨r,s,hm.symm⟩
    exact ⟨x,b,5*t,5*d,by rw [ht]; nlinarith⟩
  · rcases force_five (r:=r) (s:=s) (by omega) hz with hr | hs
    · obtain ⟨b,rfl⟩ := hr
      exact ⟨x,b,z,s,by linarith⟩
    · obtain ⟨b,rfl⟩ := hs
      exact ⟨x,b,z,r,by linarith⟩

lemma two_square_test (n : ℕ) : 0 < a n ↔
    ∃ x z m : ℕ, 25*x^4+z^4+m=25*n ∧
      ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m) := by
  constructor
  · intro h
    obtain ⟨x,y,z,w,he⟩ := (positive_iff _).mp h
    exact ⟨x,z,(5*y)^2+w^2,by linarith,Nat.eq_sq_add_sq_iff.mp ⟨_,_,rfl⟩⟩
  · rintro ⟨x,z,m,he,hm⟩
    obtain ⟨r,s,rfl⟩ := Nat.eq_sq_add_sq_iff.mpr hm
    exact arrange he

-- A prime that is 3 modulo 4 cannot divide a power of two.
lemma odd_prime_dvd {p u k : ℕ} (hp : p.Prime) (h3 : p%4 = 3)
    (hd : p ∣ 2^k*u) : p ∣ u := by
  rcases hp.dvd_mul.mp hd with h | h
  · have hle := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h)
    omega
  · exact h

lemma three_mod_four {j : ℕ} (h : j%4 = 3) :
    ∃ q : ℕ, q.Prime ∧ q%4 = 3 ∧ q ∣ j := by
  by_contra! he
  have hs : ∃ r s : ℕ, j = r^2+s^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq h3
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact (he q hp h3 hd).elim
  obtain ⟨r,s,rfl⟩ := hs
  have hm (n : ℕ) : n^2%4 = 0 ∨ n^2%4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt n (by decide : 0 < 4)
    interval_cases n%4 <;> decide
  rw [Nat.add_mod] at h
  have := hm r
  have := hm s
  omega

-- With the small prime divisors excluded, an obstruction consists
-- of two distinct large primes and a cofactor with no such divisors.
lemma two_obstructions {m : ℕ} (hm : ∃ k u : ℕ, m=2^k*u ∧ u%4=1)
    (hs : ∀ p ∈ m.primeFactors, p%4=3 → m < p^3)
    (hb : ¬ (∀ p ∈ m.primeFactors, p%4=3 → Even (padicValNat p m))) :
    ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p%4=3 ∧ q%4=3 ∧ p<q ∧ m<p^3 ∧
      m=p*q*t ∧ ∀ r ∈ t.primeFactors, r%4 ≠ 3 := by
  push Not at hb
  obtain ⟨p,hp,h3,ho⟩ := hb
  have hp3 := hs p hp h3
  obtain ⟨hp',hpd,hm0⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨k,u,hu,hu'⟩ := hm
  have hpdu := odd_prime_dvd hp' h3 (hu ▸ hpd : p ∣ 2^k*u)
  obtain ⟨v,hv⟩ := hpdu
  have hv' : v%4 = 3 := by
    rw [hv,Nat.mul_mod,h3] at hu'
    omega
  obtain ⟨q,hq,hq3,w,hw⟩ := three_mod_four hv'
  let t := 2^k*w
  have he : m = p*q*t := by rw [hu,hv,hw]; unfold t; ring
  have hq3' := hs q (Nat.mem_primeFactors.mpr
    ⟨hq,he ▸ (by exact dvd_mul_of_dvd_left (dvd_mul_left q p) t : q ∣ p*q*t),hm0⟩) hq3
  have ht : ∀ r ∈ t.primeFactors, r%4 ≠ 3 := by
    intro r hr hr3
    obtain ⟨hr',hrd,ht0⟩ := Nat.mem_primeFactors.mp hr
    have hrm : r ∣ m := by rw [he];exact dvd_mul_of_dvd_right hrd _
    have hr3' := hs r (Nat.mem_primeFactors.mpr ⟨hr',hrm,hm0⟩) hr3
    have hrt := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hrd
    let a := min p (min q r)
    have ha : a^3 ≤ m := by
      rw [he,pow_succ,sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by unfold a; omega) (by unfold a; omega))
        (by unfold a; omega)
    unfold a at ha
    simp only [min_def] at ha
    split_ifs at ha <;> omega
  rcases lt_trichotomy p q with hpq|hpq|hpq
  · exact ⟨p,q,t,hp',hq,h3,hq3,hpq,hp3,he,ht⟩
  · subst q
    have hpt : ¬ p ∣ t := by
      intro hd
      have ht0 : t ≠ 0 := by intro hz;rw [hz,mul_zero] at he; contradiction
      exact ht p (Nat.mem_primeFactors.mpr ⟨hp',hd,ht0⟩) h3
    have ht0 : t ≠ 0 := by intro hz;rw [hz,mul_zero] at he; contradiction
    have : Fact p.Prime := ⟨hp'⟩
    exfalso
    apply ho
    rw [he,←sq,padicValNat.mul (pow_ne_zero _ hp'.ne_zero) ht0,
      padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd hpt]
    decide
  · exact ⟨q,p,t,hq,hp',hq3,h3,hpq,hq3',by rw [mul_comm q p];exact he,ht⟩

-- Direct witnesses cover the small exceptional values of the two estimates.
lemma small_witnesses (n : ℕ) (hn : n ∈ ({7,23,31,44,103,303,511,607,892} : Finset ℕ)) :
    0 < a n := by
  apply (positive_iff _).mpr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,2,1,7,by decide⟩
  · exact ⟨1,3,1,18,by decide⟩
  · exact ⟨1,2,5,5,by decide⟩
  · exact ⟨1,3,5,15,by decide⟩
  · exact ⟨1,2,7,7,by decide⟩
  · exact ⟨3,14,5,5,by decide⟩
  · exact ⟨1,22,5,5,by decide⟩
  · exact ⟨1,1,11,22,by decide⟩
  · exact ⟨3,15,11,3,by decide⟩

lemma combine (h₁ : H1) (h₂ : H2) : ∀ n, 0 < a n := by
  apply all_of_primitive
  intro n hn
  by_cases he : n ∈ ({7,23,31,44,103,303,511,607,892} : Finset ℕ)
  · exact small_witnesses n he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  have hf := h₁ n hn (by simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
  have hb := h₂ n hn (by simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
  let W := Fin (n.sqrt.sqrt+1) × Fin ((25*n).sqrt.sqrt+1)
  let R (v : W) := 25*n - (25*v.1.val^4 + v.2.val^4)
  let sift (j : ℕ) := {v : W |
    (∃ k u : ℕ, R v = 2^k*u ∧ u%4=1) ∧
    ∀ p ∈ (R v).primeFactors, p%4=3 → R v < p^j}
  let pairs := {v : W | ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p%4=3 ∧ q%4=3 ∧
    p<q ∧ R v<p^3 ∧ 0<t ∧ R v=p*q*t ∧ ∀ r ∈ t.primeFactors, r%4≠3}
  change (sift 4).ncard < 2*(sift 3).ncard at hf
  change 2*pairs.ncard ≤ (sift 4).ncard at hb
  by_contra h
  have hsub : sift 3 ⊆ pairs := by
    rintro v ⟨hr,hp⟩
    have hpos : 0 < R v := by
      obtain ⟨k,u,hku,hu⟩ := hr
      rw [hku]
      exact Nat.mul_pos (by positivity) (by omega)
    have hbad : ¬ (∀ p ∈ (R v).primeFactors, p%4=3 → Even (padicValNat p (R v))) := by
      intro hval
      apply h
      apply (two_square_test _).mpr
      refine ⟨v.1.val,v.2.val,R v,?_,hval⟩
      unfold R at hpos ⊢
      omega
    obtain ⟨p,q,t,hp',hq',hp3,hq3,hpq,hp3',hm,ht⟩ := two_obstructions hr hp hbad
    exact ⟨p,q,t,hp',hq',hp3,hq3,hpq,hp3',by
      by_contra! htz
      rw [hm,show t=0 by omega,mul_zero] at hpos
      contradiction,hm,ht⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite pairs)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a349942_R1.H1 := by
  exact combine

end OMA.R_oeis_a349942_R1_H1_R2

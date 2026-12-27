import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R1_H2_R1

/-!
# Three terms in the far window

The prime hits force an adjacent pair of integers supported on {2,3} and
{2,3,5} respectively. At least one of the pair is a prime power. Lifting the
exponent bounds the smooth neighbour of that prime power.
-/

namespace FarWindow931

open Finset

private lemma val_four {p b k : ℕ} (hp : p.Prime) (hp' : p ≤ 5) (hb : 2 ≤ b)
    (hb' : b ≤ 5) (hpb : ¬p ∣ b) (hk : 0 < k) :
    padicValNat p (b^(4*k)-1) = padicValNat p (b^4-1) + padicValNat p k := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hp.eq_two_or_odd with rfl|ho
  · have a := padicValNat.pow_two_sub_one (n := 4) hb hpb (by decide) (by decide)
    have c := padicValNat.pow_two_sub_one (n := 4*k) hb hpb (by omega)
      ⟨2*k, by omega⟩
    rw [padicValNat.mul (by decide : 4 ≠ 0) hk.ne'] at c
    omega
  · have h : p ∣ b^4 - 1 := by
      have hp2 := hp.two_le
      interval_cases p <;> interval_cases b <;> norm_num at *
    rw [pow_mul]
    simpa only [one_pow] using
      (padicValNat.pow_sub_pow (Nat.odd_iff.mpr ho) (by exact one_lt_pow₀ hb (by decide)) h
        (fun d => hpb (hp.dvd_of_dvd_pow d)) hk.ne')

private lemma growth {k : ℕ} (hk : 15 ≤ k) : 624*k+1 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ]
    omega

private lemma fourth_dvd {x y : ℕ} (h : x = y+1 ∨ y = x+1) (hx : 1 ≤ x) :
    y ∣ x^4 - 1 := by
  rcases h with rfl|rfl
  · refine ⟨(y+2)*((y+1)^2+1), ?_⟩
    apply (Nat.sub_eq_iff_eq_add (show 1 ≤ (y+1)^4 by exact Nat.succ_le_iff.mpr (by positivity))).mpr
    ring
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    refine ⟨z*((z+1)^2+1), ?_⟩
    apply (Nat.sub_eq_iff_eq_add (show 1 ≤ (z+1)^4 by exact Nat.succ_le_iff.mpr (by positivity))).mpr
    simp only [Nat.succ_eq_add_one]
    ring

private lemma no_power {b k y : ℕ} (hb : 2 ≤ b) (hb' : b ≤ 5)
    (hy : 100000 ≤ y) (hs : ∀ p : ℕ, p.Prime → p ∣ y → p ≤ 5)
    (hadj : b^k = y+1 ∨ y = b^k+1) : False := by
  have hk : 0 < k := by
    by_contra! hk
    have e : k = 0 := by omega
    rw [e, pow_zero] at hadj
    omega
  have hb4 : 1 < b^4 := one_lt_pow₀ hb (by decide)
  have hpow : 1 < b^k := one_lt_pow₀ hb hk.ne'
  have hd := fourth_dvd hadj hpow.le
  rw [← pow_mul, mul_comm k 4] at hd
  have hv : y ∣ (b^4-1)*k := by
    apply (Nat.factorization_prime_le_iff_dvd (by omega) (by exact Nat.mul_ne_zero (by omega) hk.ne')).mp
    intro p hp
    by_cases hp' : p ∣ y
    · have hpb : ¬ p ∣ b := by
        intro d
        have d1 := dvd_pow d hk.ne'
        rcases hadj with h|h
        · have := Nat.dvd_sub d1 hp'
          rw [h, Nat.add_sub_cancel_left] at this
          exact hp.not_dvd_one this
        · have := Nat.dvd_sub hp' d1
          rw [h, Nat.add_sub_cancel_left] at this
          exact hp.not_dvd_one this
      have h4 : 1 < b^(4*k) := one_lt_pow₀ hb (by omega)
      have hle := (Nat.factorization_prime_le_iff_dvd (by omega) (by omega)).mpr hd p hp
      have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
        val_four hp (hs p hp hp') hb hb' hpb hk] at hle
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
        padicValNat.mul (by omega : b^4-1 ≠ 0) hk.ne']
      exact hle
    · rw [Nat.factorization_eq_zero_of_not_dvd hp']
      omega
  have hs' : y ≤ 624*k := (Nat.le_of_dvd (Nat.mul_pos (by omega) hk) hv).trans
    (Nat.mul_le_mul_right k (by have := Nat.pow_le_pow_left hb' 4; norm_num at this; omega))
  have := (growth (show 15 ≤ k by omega)).trans_le (Nat.pow_le_pow_left hb k)
  omega

private lemma pure {x b : ℕ} (hx : 100000 ≤ x) (hp : b.Prime) (hb : b ∣ x)
    (h : ∀ p : ℕ, p.Prime → p ∣ x → p = b) : x = b^(x.factorization b) := by
  have eq : x.primeFactors = {b} := by
    ext p
    simp only [Nat.mem_primeFactors, mem_singleton]
    refine ⟨fun h₁ => h _ h₁.1 h₁.2.1, ?_⟩
    rintro rfl
    exact ⟨hp, hb, by omega⟩
  have prod := Nat.prod_primeFactors_pow_factorization (show x ≠ 0 by omega)
  rw [eq, prod_singleton] at prod
  exact prod

private lemma smooth {x : ℕ} (hx : 100000 ≤ x)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 3)
    (ht : ∀ p : ℕ, p.Prime → p ∣ x+1 → p ≤ 5) : False := by
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
  by_cases h : ∀ q : ℕ, q.Prime → q ∣ x → q = p
  · have e := pure hx hp dp h
    exact no_power hp.two_le (by have := hs p hp dp; omega)
      (by omega : 100000 ≤ x+1) ht (Or.inr (congrArg (· + 1) e))
  push Not at h
  obtain ⟨q,hq,dq,ne⟩ := h
  have hp2 := hp.two_le
  have hp3 := hs p hp dp
  have hq2 := hq.two_le
  have hq3 := hs q hq dq
  have h5 : ∀ r : ℕ, r.Prime → r ∣ x+1 → r = 5 := by
    intro r hr dr
    have hne : ¬ r ∣ x := by
      intro d
      have := Nat.dvd_sub dr d
      rw [Nat.add_sub_cancel_left] at this
      exact hr.not_dvd_one this
    have hrp : r ≠ p := by rintro rfl; exact hne dp
    have hrq : r ≠ q := by rintro rfl; exact hne dq
    have hr4 : r ≠ 4 := by rintro rfl; norm_num at hr
    have hr2 := hr.two_le
    have hr5 := ht r hr dr
    omega
  obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd (show x+1 ≠ 1 by omega)
  have e := pure (by omega : 100000 ≤ x+1) hr dr (by rw [h5 r hr dr]; exact h5)
  exact no_power hr.two_le (ht r hr dr) hx
    (fun t h₁ h₂ => by have := hs t h₁ h₂; omega) (Or.inl e.symm)

end FarWindow931

open Finset FarWindow931

theorem OMA.solution :
    OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R1_H2_R1.H1 := by
  intro k l a b h h3
  subst l
  obtain ⟨_,hk,_,ha,hsep,hb,_,_,hcut,hit⟩ := h
  have small : ∀ i : ℕ, 1 ≤ i → i ≤ k → b+3 < 2*(a+i) →
      ∀ p : ℕ, p.Prime → p ∣ a+i → p ≤ 2*(a+i)-b-1 := by
    intro i hi hi' hib p hp dp
    obtain ⟨j,hj,dj,_⟩ := hit i (mem_Icc.mpr ⟨hi,hi'⟩) p hp dp
    obtain ⟨hj₁,hj₃⟩ := mem_Icc.mp hj
    have dj' := (Nat.dvd_sub_iff_left (by omega : a+i ≤ b+j) dp).mp dj
    have d := Nat.dvd_sub (dvd_mul_of_dvd_right dp 2) dj'
    have := Nat.le_of_dvd (by omega : 0 < 2*(a+i)-(b+j)) d
    omega
  have bounds : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ b + 3 < 2*(a+i) ∧ 2*(a+i) ≤ b+5 := by
    by_cases e : b+2 = 2*a
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
  obtain ⟨i,hi,hi',hib,hib'⟩ := bounds
  exfalso
  apply FarWindow931.smooth (x := a+i) (by omega)
  · intro p hp dp
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have := small i hi (by omega) hib p hp dp
    omega
  · intro p hp dp
    have h6 : p ≠ 6 := by rintro rfl; norm_num at hp
    rw [add_assoc a i 1] at dp
    have := small (i+1) (by omega) (by omega) (by omega) p hp dp
    omega

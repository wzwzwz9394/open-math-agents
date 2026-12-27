import OMAReductions.R_Erdos51_erdos_51_R2

-- Reduction Erdos51.erdos_51.R2.H2.R1 of step Erdos51.erdos_51.R2.H2
-- Credit: @winsid96

/-!
# Erdős 51 on the first attainable multiple of an odd number by a power of two

Given a positive totient, halve it as long as it remains a totient.
The least-preimage ratio at the end is at least half the initial one.
Indeed, to reverse any number of halvings, make the preimage even once
and double it for each level. The extra cost is at most a single doubling.

For odd n write S for its prime factors, r for n divided by their product,
and B for |S|+1. Then φ(n) = r ∏ (p-1) over S. Consider the integer sum
of floor(B/p) over S. It only sees the primes at most B. After division by B
it differs from the sum of reciprocals by less than one.

H1 asks for the elementary lower bound on the Euler product.
H2 asks for arbitrarily high normalized sums on *all* representations
of some first attainable value. It involves no totients or preimages.
The converse theorem necessary uses the upper bound on the Euler product
to show this arithmetic condition is necessary as well.

Source: https://www.erdosproblems.com/51
-/

namespace OMA.R_Erdos51_erdos_51_R2_H2_R1

open Finset
open scoped Nat Classical

/-- Integer lower bound on an Euler product from a finite sum. -/
def H1 : Prop :=
  ∀ (k : ℕ) (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
    k * (S.card + 1) ≤ ∑ p ∈ S, (S.card + 1) / p →
    2 ^ k * (∏ p ∈ S, (p - 1)) ≤ ∏ p ∈ S, p

/-- Seek a value at the first attainable level over its odd part.
The sum sees only primes at most the number of supporting primes plus one. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ a : ℕ, 0 < a ∧
    (∃ (S : Finset ℕ) (r : ℕ), (∀ p ∈ S, Nat.Prime p ∧ p ≠ 2) ∧
      r.primeFactors ⊆ S ∧ a = r * ∏ p ∈ S, (p - 1)) ∧
    ∀ (S : Finset ℕ) (r j : ℕ), (∀ p ∈ S, Nat.Prime p ∧ p ≠ 2) →
      r.primeFactors ⊆ S → a = 2 ^ j * (r * ∏ p ∈ S, (p - 1)) →
      j = 0 ∧ k * (S.card + 1) ≤ ∑ p ∈ S, (S.card + 1) / p

/-- Doubling the value at each step only requires an even preimage at
the start. A single preliminary doubling makes any odd input even. -/
lemma lift_even (j m : ℕ) (hm : Even m) : φ (2^j * m) = 2^j * φ m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, Nat.totient_two_mul_of_even (hm.mul_left _), ih, mul_assoc]

lemma lift_value (j m : ℕ) :
    ∃ n, φ n = 2^j * φ m ∧ n ≤ 2^j * (2*m) := by
  rcases Nat.even_or_odd m with h|h
  · exact ⟨_,lift_even j m h,Nat.mul_le_mul_left _ (by omega)⟩
  · exact ⟨2^j * (2*m),by rw [lift_even j _ (even_two.mul_right _),
      Nat.totient_two_mul_of_odd h],le_rfl⟩

lemma odd_source {n : ℕ} (hn : 0 < n) :
    ∃ m j : ℕ, Odd m ∧ φ n = 2^j * φ m ∧ 2^j * m ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with h|h
    · obtain ⟨t, rfl⟩ := h.two_dvd
      rcases Nat.even_or_odd t with he|ho
      · obtain ⟨m,j,hm,hv,hl⟩ := ih t (by omega) (by omega)
        refine ⟨m,j+1,hm,?_,?_⟩
        · rw [pow_succ',mul_assoc,Nat.totient_two_mul_of_even he,hv]
        · rw [pow_succ',mul_assoc]
          exact Nat.mul_le_mul_left _ hl
      · exact ⟨t,0,ho,by simp [Nat.totient_two_mul_of_odd ho],by simp; omega⟩
    · exact ⟨n,0,h,by simp,by simp⟩

/-- Choose the first attainable multiple of the odd part of a. -/
lemma first_level {a : ℕ} (ha : 0 < a) (hv : ∃ n, φ n = a) :
    ∃ b j : ℕ, 0 < b ∧ (∃ n, φ n = b) ∧ a = 2^j * b ∧ ¬ ∃ m, 2 * φ m = b := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : ∃ m, 2 * φ m = a
    · obtain ⟨m,hm⟩ := h
      obtain ⟨b,j,hb,he,eq,first⟩ := ih (φ m) (by omega) (by omega) ⟨m,rfl⟩
      exact ⟨b,j+1,hb,he,by rw [← hm,eq,pow_succ',mul_assoc],first⟩
    · exact ⟨a,0,ha,hv,by simp,h⟩

/-- At most a factor two is lost, regardless of how far we descend. -/
theorem layer {k a : ℕ} (ha : 0 < a) (hv : ∃ n, φ n = a)
    (h : ∀ n, φ n = a → 2*k*a ≤ n) :
    ∃ b, 0 < b ∧ (∃ n, φ n = b) ∧ (¬ ∃ m, 2 * φ m = b) ∧
      ∀ n, φ n = b → k*b ≤ n := by
  obtain ⟨b,j,hb,he,eq,first⟩ := first_level ha hv
  refine ⟨b,hb,he,first,?_⟩
  intro n hn
  obtain ⟨m,hm,hsize⟩ := lift_value j n
  have hh := (h m (by rw [hm,hn,← eq])).trans hsize
  rw [eq,show 2*k*(2^j*b) = 2^j*(2*(k*b)) by ring] at hh
  have := Nat.le_of_mul_le_mul_left hh (by positivity)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/392b6b2ccee8eb2b72a5a2de954f2312ebeee1a2/reductions/Erdos51.erdos_51.R3.lean
-- Credit: @Ethant35 for the prime support identities used in packet and the sequence argument in bridge.

/-- Recover the integer and its totient from the same support and multiplier. -/
lemma expand_support (S : Finset ℕ) (r : ℕ) (hr : 0 < r)
    (hs : ∀ p ∈ S, Nat.Prime p) (sub : r.primeFactors ⊆ S) :
    φ (r * ∏ p ∈ S, p) = r * ∏ p ∈ S, (p - 1) := by
  have hpos : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hs p hp).pos
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_mul hr.ne' hpos.ne',
    Nat.primeFactors_prod hs, union_eq_right.mpr sub, Nat.mul_div_cancel _ hpos]

lemma odd_support {n : ℕ} (hn : Odd n) :
    (∀ p ∈ n.primeFactors, Nat.Prime p ∧ p ≠ 2) ∧
    ∃ r : ℕ, r.primeFactors ⊆ n.primeFactors ∧ n = r * ∏ p ∈ n.primeFactors, p ∧
      φ n = r * ∏ p ∈ n.primeFactors, (p - 1) := by
  refine ⟨fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,?_⟩,
    n / ∏ p ∈ n.primeFactors, p, ?_, ?_, Nat.totient_eq_div_primeFactors_mul n⟩
  · rintro rfl
    exact hn.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  · exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd n)) (by obtain ⟨t,ht⟩ := hn; omega)
  · exact (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)).symm

/-- Rounding each reciprocal down loses less than one unit per prime. -/
lemma log_term_upper (p B : ℕ) (hp : Nat.Prime p) :
    (B : ℝ) * (Real.log p - Real.log (↑(p - 1 : ℕ))) ≤
      2 * ((↑(B / p : ℕ) : ℝ) + 1) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : (0 : ℝ) < p := by linarith
  have hm : (0 : ℝ) < p-1 := by linarith
  rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one,← Real.log_div hp'.ne' hm.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos hp' hm)
  have f : (B : ℝ) < p * ((↑(B / p : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ B hp.pos
  have g : (p : ℝ) / (p-1) - 1 ≤ 2 / (p : ℝ) := by
    field_simp
    linarith
  apply (mul_le_mul_of_nonneg_left (h.trans g) (Nat.cast_nonneg B)).trans
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hp').mpr
  linarith

theorem score_of_product (k : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p)
    (large : Real.exp (2 * ((k : ℝ) + 1)) * ↑(∏ p ∈ S, (p - 1)) ≤ ↑(∏ p ∈ S, p)) :
    k * (S.card + 1) ≤ ∑ p ∈ S, (S.card + 1) / p := by
  let B := S.card + 1
  have hpos : 0 < ∏ p ∈ S, (p - 1) :=
    prod_pos fun p hp => Nat.sub_pos_of_lt (hs p hp).one_lt
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr hpos)) large
  rw [Real.log_mul (Real.exp_pos _).ne' (Nat.cast_pos.mpr hpos).ne', Real.log_exp,
    Nat.cast_prod, Nat.cast_prod,
    Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hs p hp).one_lt)).ne'),
    Real.log_prod (fun p hp => (Nat.cast_pos.mpr (hs p hp).pos).ne')] at hlog
  have sum := sum_le_sum (s := S) (fun p hp => log_term_upper p B (hs p hp))
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul,
    mul_one, ← Nat.cast_sum] at sum
  have aux : 2 * ((k : ℝ) + 1) ≤ (∑ p ∈ S, Real.log p) -
      ∑ p ∈ S, Real.log (↑(p - 1 : ℕ)) := by linarith
  have bd := (mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg B)).trans sum
  have le : (k : ℝ) * B ≤ ↑(∑ p ∈ S, B / p) := by
    have eb : (B : ℝ) = (S.card : ℝ) + 1 := by simp [B]
    linarith
  exact_mod_cast le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/392b6b2ccee8eb2b72a5a2de954f2312ebeee1a2/reductions/Erdos51.erdos_51.R3.lean
-- Credit: @Ethant35 for the prime support identities used in packet and the sequence argument in bridge.
lemma bridge (h : ∀ k : ℕ, ∃ a : ℕ, 0 < a ∧ (∃ m, φ m = a) ∧
    ∀ n, φ n = a → k * a ≤ n) : OMA.R_Erdos51_erdos_51_R2.H2 := by
  let mf (a : ℕ) := if h : ∃ m, φ m = a then Nat.find h else 0
  have spec {a : ℕ} (he : ∃ m, φ m = a) : IsLeast (φ ⁻¹' {a}) (mf a) := by
    dsimp only [mf]
    rw [dif_pos he]
    exact ⟨Nat.find_spec he, fun n hn => Nat.find_min' he hn⟩
  let s (k : ℕ) := Nat.find (h k)
  have good (k : ℕ) : 0 < s k ∧ (∃ m, φ m = s k) ∧ k * s k ≤ mf (s k) := by
    obtain ⟨ha, he, hb⟩ := Nat.find_spec (h k)
    exact ⟨ha, he, hb _ (spec he).1⟩
  have mono : Monotone s := by
    intro i j hij
    obtain ⟨ha, he, hb⟩ := Nat.find_spec (h j)
    exact Nat.find_min' (h i) ⟨ha, he, fun n hn => (Nat.mul_le_mul_right _ hij).trans (hb n hn)⟩
  refine ⟨Set.range s, fun a => mf a, ?_, ?_, ?_⟩
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    let k := 1 + ∑ a ∈ range (N + 1), mf a
    refine ⟨s k, ⟨k, rfl⟩, ?_⟩
    by_contra! hle
    have hmem : s k ∈ range (N + 1) := mem_range.mpr (by omega)
    have hsum : mf (s k) ≤ ∑ a ∈ range (N + 1), mf a :=
      single_le_sum (fun _ _ => Nat.zero_le _) hmem
    have hk : k ≤ mf (s k) :=
      (Nat.le_mul_of_pos_right k (good k).1).trans (good k).2.2
    omega
  · rintro ⟨a, k, rfl⟩
    exact spec (good k).2.1
  · intro K
    refine ⟨s K,?_⟩
    rintro ⟨a,j,rfl⟩ hle
    change s K ≤ s j at hle
    change K * s j ≤ mf (s j)
    rcases le_total K j with hj | hj
    · exact le_trans (Nat.mul_le_mul_right _ hj) (good j).2.2
    · rw [le_antisymm (mono hj) hle]
      exact (good K).2.2

/-- Every sufficiently large least-preimage ratio gives a witness to
the finite-support condition, with all lower dyadic levels excluded. -/
theorem necessary (h : OMA.R_Erdos51_erdos_51_R2.H2) : H2 := by
  intro k
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.exp (2 * ((k : ℝ) + 1)))
  obtain ⟨A,n,hA,least,lim⟩ := h
  obtain ⟨N,hN⟩ := lim (2*K)
  obtain ⟨a,ha,big⟩ := hA.exists_gt N
  have hn := least ⟨a,ha⟩
  have alln (m : ℕ) (e : φ m = a) : 2*K*a ≤ m :=
    (hN ⟨a,ha⟩ big.le).trans (hn.2 e)
  obtain ⟨b,hb,⟨x,hx⟩,base,allb⟩ :=
    layer (Nat.zero_lt_of_lt big) ⟨_,hn.1⟩ alln
  have zero (j t : ℕ) (he : b = 2^j * φ t) : j = 0 := by
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨m,hm,_⟩ := lift_value j t
      exact False.elim (base ⟨m,by rw [hm,he,pow_succ',mul_assoc]⟩)
  refine ⟨b,hb,?_,?_⟩
  · have xp : 0 < x := Nat.totient_pos.mp (by omega)
    obtain ⟨t,j,ht,e,_⟩ := odd_source xp
    have z := zero j t (hx.symm.trans e)
    obtain ⟨hs,r,sub,_,eq⟩ := odd_support ht
    refine ⟨_,r,hs,sub,?_⟩
    rw [← hx,e,z,pow_zero,one_mul,eq]
  · intro S r j hs sub eq
    have pr : 0 < r := by
      by_contra! bad
      rw [show r = 0 by omega,zero_mul,mul_zero] at eq
      omega
    have hp : ∀ p ∈ S, Nat.Prime p := fun p h => (hs p h).1
    have et := expand_support S r pr hp sub
    have z := zero j (r * ∏ p ∈ S, p) (by rw [et]; exact eq)
    refine ⟨z,score_of_product k S hp ?_⟩
    rw [z,pow_zero,one_mul] at eq
    have q := allb _ (et.trans eq.symm)
    rw [eq,mul_left_comm] at q
    have bound := Nat.le_of_mul_le_mul_left q pr
    apply (mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg _)).trans
    exact_mod_cast bound

theorem main : H1 → H2 → OMA.R_Erdos51_erdos_51_R2.H2 := by
  intro lower core
  apply bridge
  intro k
  obtain ⟨a,ha,⟨S,r,hs,sub,eq⟩,allS⟩ := core k
  have hr : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega,zero_mul] at eq
    omega
  refine ⟨a,ha,⟨_,(expand_support S r hr (fun p hp => (hs p hp).1) sub).trans eq.symm⟩,?_⟩
  intro n hn
  have pos : 0 < n := Nat.totient_pos.mp (by omega)
  obtain ⟨m,j,hm,em,le⟩ := odd_source pos
  obtain ⟨ht,t,st,mt,et⟩ := odd_support hm
  have e : a = 2^j * (t * ∏ p ∈ m.primeFactors, (p - 1)) := by rw [← hn,em,et]
  obtain ⟨z,score⟩ := allS _ t j ht st e
  have h := lower k _ (fun p hp => (ht p hp).1) score
  rw [z,pow_zero,one_mul] at le e
  apply le_trans _ (mt.ge.trans le)
  rw [e,mul_left_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)).trans h)

end OMA.R_Erdos51_erdos_51_R2_H2_R1

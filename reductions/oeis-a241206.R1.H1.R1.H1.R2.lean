import OMAReductions.R_oeis_a241206_R1_H1_R1
import Mathlib

/-!
# A quantitative obstruction to covering the one-eight row

Credit: @Antimony67. The parent prime alternatives are by @ordinarybob.
Source: https://oeis.org/A241206

For k+1 digits, consider the k−1 numbers with a single eight strictly
between two nines. To eliminate this entire row by trial primes, even
after deleting all primes dividing 10^h−1, many prime witnesses remain
necessary. The proof adapts the exponential-sum argument for the
Crittenden–Vanden Eynden theorem on covers by progressions. See also
Zhi-Wei Sun, Covering the integers by arithmetic sequences, Acta Arith.
72 (1995). A position beyond the row supplies a common nonzero value.
-/

namespace OMA.R_oeis_a241206_R1_H1_R1_H1_R2

open Finset
open OMA.R_oeis_a241206_R1_H1_R1

/-- Successive cancellation instead of a Vandermonde determinant. No
distinctness or nonvanishing assumptions on the exponential bases. -/
lemma exp_zero {I : Type} (z : I → ℂ) (s : Finset I) (a : I → ℂ)
    (h : ∀ n : ℕ, n < s.card → ∑ i ∈ s, a i * z i ^ n = 0) :
    ∀ n : ℕ, ∑ i ∈ s, a i * z i ^ n = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => intro; simp
  | @insert b s hb ih =>
    let c := fun i => a i * (z i - z b)
    let F (n : ℕ) := ∑ i ∈ insert b s, a i * z i ^ n
    have hdiff (n : ℕ) : F (n+1) - z b * F n = ∑ i ∈ s, c i * z i ^ n := by
      unfold F
      rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_insert hb]
      rw [show a b * z b^(n+1) - z b * (a b * z b^n) = 0 by rw [pow_succ]; ring, zero_add]
      apply Finset.sum_congr rfl
      intro i _
      unfold c
      rw [pow_succ]
      ring
    rw [Finset.card_insert_of_notMem hb] at h
    have hc : ∀ n : ℕ, ∑ i ∈ s, c i * z i ^ n = 0 := by
      apply ih
      intro n hn
      rw [← hdiff]
      have h₁ : F (n+1) = 0 := h _ (by omega)
      have h₂ : F n = 0 := h _ (by omega)
      rw [h₁,h₂,mul_zero,sub_zero]
    intro n
    change F n = 0
    induction n with
    | zero => exact h 0 (by omega)
    | succ n h₀ =>
      have he := hdiff n
      rw [hc,h₀,mul_zero,sub_zero] at he
      exact he

lemma exp_product (S : Finset ℕ) (a z c : ℕ → ℂ) :
    ∃ (I : Type) (_ : Fintype I) (u v : I → ℂ), Fintype.card I = 2^S.card ∧
      ∀ n : ℕ, ∏ p ∈ S, (a p * z p ^ n - c p) = ∑ i, u i * v i ^ n := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,by simp,by intro; simp⟩
  | @insert p S hp ih =>
    obtain ⟨I,fi,u,v,hu,he⟩ := ih
    refine ⟨I ⊕ I,inferInstance,Sum.elim (fun i => a p * u i) (fun i => -c p * u i),
      Sum.elim (fun i => z p * v i) v,?_,?_⟩
    · rw [Fintype.card_sum,hu,Finset.card_insert_of_notMem hp,pow_succ]
      omega
    · intro n
      rw [Finset.prod_insert hp,he,Fintype.sum_sum_type,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Sum.elim_inl,Sum.elim_inr,mul_pow]
      ring

/-- For a fixed family of trial primes, encode every forbidden exponent
by one linear factor in a root of unity. -/
lemma witness_root (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    ∃ z c : ℂ, z^n ≠ c ∧ ∀ j : ℕ, 0 < j → j < n →
      p ∣ 10^n - (1+10^j) → z^j = c := by
  let : Fact p.Prime := ⟨hp⟩
  have he (j : ℕ) (hj : j < n) (hd : p ∣ 10^n - (1+10^j)) :
      (10 : ZMod p)^n = 1 + (10 : ZMod p)^j := by
    have hl := Nat.pow_lt_pow_right (show 1 < 10 by decide) hj
    have hh := (ZMod.natCast_eq_zero_iff _ p).2 hd
    rw [Nat.cast_sub (by omega : 1+10^j ≤ 10^n),sub_eq_zero] at hh
    push_cast at hh
    exact hh
  by_cases hx : ∃ j : ℕ, 0 < j ∧ j < n ∧ p ∣ 10^n - (1+10^j)
  · obtain ⟨b,hb,hbn,hpb⟩ := hx
    have hb' := he b hbn hpb
    have hz : (10 : ZMod p) ≠ 0 := by
      intro h
      rw [h,zero_pow hn.ne',zero_pow hb.ne',add_zero] at hb'
      exact zero_ne_one hb'
    have hu : IsOfFinOrder (10 : ZMod p) := (isUnit_iff_ne_zero.mpr hz).isOfFinOrder
    let m := orderOf (10 : ZMod p)
    let z := Complex.exp (2 * Real.pi * Complex.I / m)
    have hzm : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hu.orderOf_pos.ne'
    have hz' := hzm.isOfFinOrder hu.orderOf_pos.ne'
    have hiff (i l : ℕ) : z^i = z^l ↔ (10 : ZMod p)^i = (10 : ZMod p)^l := by
      rw [hz'.pow_eq_pow_iff_modEq,hu.pow_eq_pow_iff_modEq,hzm.eq_orderOf.symm]
    refine ⟨z,z^b,?_,?_⟩
    · intro h
      rw [(hiff n b).mp h] at hb'
      exact one_ne_zero (add_right_cancel (hb'.symm.trans (zero_add _).symm))
    · intro j _ hj hpd
      exact (hiff j b).mpr (add_left_cancel ((he j hj hpd).symm.trans hb'))
  · refine ⟨1,0,by simp,?_⟩
    exact fun j hj hjn hd => (hx ⟨j,hj,hjn,hd⟩).elim


set_option maxHeartbeats 600000 in
/-- Any arithmetic progression of covered positions must stop short of
a full exponential window if it points to the forbidden position n. -/
theorem interval_barrier {n a h b : ℕ} (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (hn : 0 < n) (hab : a + h*b = n)
    (hc : ∀ i < 2^S.card, 0 < a+h*i ∧ a+h*i < n ∧
      ∃ p ∈ S, p ∣ 10^n - (1+10^(a+h*i))) : False := by
  classical
  choose! z c hne hh using fun p (hP : p ∈ S) => witness_root p n (hp p hP) hn
  obtain ⟨I,fi,u,v,hi,he⟩ := exp_product S (fun p => z p ^ a) (fun p => z p ^ h) c
  have hzero (i : ℕ) (hi' : i < (Finset.univ : Finset I).card) : ∑ j, u j * v j ^ i = 0 := by
    rw [Finset.card_univ,hi] at hi'
    obtain ⟨ha,hx,p,hp',hd⟩ := hc i hi'
    rw [← he]
    apply Finset.prod_eq_zero hp'
    rw [← pow_mul,← pow_add,hh p hp' _ ha hx hd,sub_self]
  have h := exp_zero v Finset.univ u hzero b
  rw [← he] at h
  obtain ⟨p,hp',he'⟩ := Finset.prod_eq_zero_iff.mp h
  rw [← pow_mul,← pow_add,hab,sub_eq_zero] at he'
  exact hne p hp' he'

theorem uncovered {n a L : ℕ} (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (ha : 1 ≤ a) (hl : 2^S.card ≤ L) (hn : a+L ≤ n) :
    ∃ j : ℕ, a ≤ j ∧ j < a+L ∧ ∀ p ∈ S, ¬p ∣ 10^n - (1+10^j) := by
  by_contra! h
  apply interval_barrier (n := n) (a := a) (h := 1) (b := n-a) S hp (by omega) (by omega)
  intro i hi
  simp only [one_mul]
  exact ⟨by omega, by omega,h (a+i) (by omega) (by omega)⟩

lemma irrelevant {n j p h : ℕ} (hp : p.Prime) (hj : j < n)
    (hd : p ∣ 10^n - (1+10^j)) (hh : h ∣ n-j) : ¬p ∣ 10^h-1 := by
  intro h1
  let : Fact p.Prime := ⟨hp⟩
  have hl := Nat.pow_lt_pow_right (show 1 < 10 by decide) hj
  have h₁ := (ZMod.natCast_eq_zero_iff _ p).2 hd
  have h₂ := (ZMod.natCast_eq_zero_iff _ p).2 h1
  rw [Nat.cast_sub (by omega : 1+10^j ≤ 10^n),sub_eq_zero] at h₁
  rw [Nat.cast_sub (show 1 ≤ 10^h by exact Nat.one_le_pow _ _ (by decide)),sub_eq_zero] at h₂
  push_cast at h₁ h₂
  obtain ⟨b,hb⟩ := hh
  rw [show n=j+h*b by omega,pow_add,pow_mul,h₂,one_pow,mul_one] at h₁
  exact one_ne_zero (add_right_cancel (h₁.symm.trans (zero_add _).symm))

set_option maxHeartbeats 500000 in
/-- A cover must remain large after removing all primes annihilating
10^h−1. For example, h = 2 removes 3 and 11 entirely. -/
theorem all_scales {k : ℕ} (hk : 2 ≤ k) (S : Finset ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p)
    (hc : ∀ j : ℕ, 1 ≤ j → j < k → ∃ p ∈ S, p ∣ 10^(k+1) - (1+10^j)) :
    k ≤ 2^S.card ∧
    ∀ h : ℕ, 2 ≤ h → k < h * 2^(S.filter (fun p => ¬p ∣ 10^h-1)).card := by
  constructor
  · by_contra! hh
    obtain ⟨j,hj,hu,hp'⟩ := uncovered (n := k+1) (a := 1) (L := k-1)
      S hp le_rfl (by omega) (by omega)
    obtain ⟨p,hps,hd⟩ := hc j hj (by omega)
    exact hp' p hps hd
  · intro h hh
    by_contra! hle
    let T := S.filter (fun p => ¬p ∣ 10^h-1)
    let b := 2^T.card
    let a := k+1-h*b
    change h*b ≤ k at hle
    have ha : 1 ≤ a := by unfold a; omega
    have he : a+h*b = k+1 := by unfold a; omega
    refine interval_barrier T (fun p hpt => hp _ (Finset.mem_filter.mp hpt).1) (by omega) he ?_
    intro i hi
    have hi' : h*i+h ≤ h*b := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left h hi
    have hj : a+h*i < k := by omega
    obtain ⟨p,hps,hd⟩ := hc (a+h*i) (by omega) hj
    have hm : h ∣ k+1-(a+h*i) := by
      refine ⟨b-i,?_⟩
      rw [Nat.mul_sub]
      omega
    exact ⟨by omega,by omega,p,
      Finset.mem_filter.mpr ⟨hps,irrelevant (hp p hps) (by omega) hd hm⟩,hd⟩


/-- Delete superfluous primes, preserving coverage. Each retained
prime has a position where it is the only witness from this set. -/
lemma minimal_cover {k : ℕ} (N : ℕ → ℕ) (S : Finset ℕ)
    (hc : ∀ j : ℕ, 1 ≤ j → j < k → ∃ p ∈ S, p ∣ N j) :
    ∃ T ⊆ S, (∀ j : ℕ, 1 ≤ j → j < k → ∃ p ∈ T, p ∣ N j) ∧
      (∀ p ∈ T, ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ p ∣ N j ∧
        ∀ q ∈ T, q ∣ N j → q=p) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ p ∈ S, ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ p ∣ N j ∧ ∀ q ∈ S, q ∣ N j → q=p
    · exact ⟨S,Finset.Subset.refl _,hc,h⟩
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    have h' : ∀ j : ℕ, 1 ≤ j → j < k → ∃ q ∈ S.erase p, q ∣ N j := by
      intro j hj hk
      obtain ⟨q,hq,hq'⟩ := hc j hj hk
      by_cases he : q=p
      · subst q
        obtain ⟨r,hr,hr',hne⟩ := hd j hj hk hq'
        exact ⟨r,Finset.mem_erase.mpr ⟨hne,hr⟩,hr'⟩
      · exact ⟨q,Finset.mem_erase.mpr ⟨he,hq⟩,hq'⟩
    obtain ⟨T,hT,hc',ht⟩ := ih _ (Finset.erase_ssubset hp) h'
    exact ⟨T,Finset.Subset.trans hT (Finset.erase_subset _ _),hc',ht⟩

lemma value_large {k j d : ℕ} (hk : 2 ≤ k) (hj : j<k) (hd : d ≤ 8) :
    5 < 10^k ∧ 10^k < 10^(k+1) - (1+d*10^j) := by
  have h := (value_properties (k := k) hj hd).2.2
  have := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ k by omega)
  omega

lemma prime_options {k j d : ℕ} (hk : 2 ≤ k) (hj : j < k) (h₁ : 1 ≤ d) (h₂ : d ≤ 8)
    (hp : (10^(k+1)-(1+d*10^j)).Prime) :
    (d=1 ∨ d=2 ∨ d=4 ∨ d=5 ∨ d=7 ∨ d=8) ∧ (j=0 → d=2 ∨ d=8) := by
  let q := 10^(k+1)-(1+d*10^j)
  have hq : 5 < q := (value_large hk hj h₂).1.trans (value_large hk hj h₂).2
  have hval : q + (1+d*10^j) = 10^(k+1) := Nat.sub_add_cancel (by unfold q at hq; omega)
  have ht (p : ℕ) (hl : 1 < p) (hu : p ≤ 5) : ¬ p ∣ q := by
    intro hh
    rcases hp.eq_one_or_self_of_dvd p hh with he|he <;> change p = _ at he <;>
      unfold q at * <;> omega
  have h3 := ht 3 (by decide) (by decide)
  have hmod : (10:ℕ)^(k+1) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  constructor
  · interval_cases d <;>
      norm_num at hval ⊢ <;> omega
  · intro h
    have h2 := ht 2 (by decide) (by decide)
    have h5 := ht 5 (by decide) (by decide)
    have h2' : 2 ∣ 10^(k+1) := dvd_pow (by decide) (by omega)
    have h5' : 5 ∣ 10^(k+1) := dvd_pow (by decide) (by omega)
    rw [h,pow_zero,mul_one] at hval
    interval_cases d <;> omega

lemma no_rivals {k : ℕ} (_hk : 2 ≤ k) (h : 3 ∣ k) :
    ∀ a : ℕ, (a=1 ∨ a=7) → ¬ (Nat.ofDigits 10 (List.replicate k a ++ [9])).Prime := by
  intro a _ hp
  let r := Nat.ofDigits 10 (List.replicate k a ++ [9])
  have he : r ≡ k*a+9 [MOD 3] := by
    have h' := Nat.ofDigits_modEq' 10 1 3 (by decide) (List.replicate k a ++ [9])
    rw [Nat.ofDigits_one,List.sum_append,List.sum_replicate] at h'
    simpa only [r,smul_eq_mul,List.sum_singleton] using h'
  have hd : 3 ∣ r := Nat.modEq_zero_iff_dvd.mp
    (he.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_mul_of_dvd_left h a) (by decide))))
  have hbig : 3 < r := by
    have hpow := Nat.one_le_pow k 10 (by decide)
    simp [r,Nat.ofDigits_append,Nat.ofDigits_cons]
    omega
  have hf := hp.eq_one_or_self_of_dvd 3 hd
  change 3 = 1 ∨ 3 = r at hf
  omega


lemma active_prime {p k j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hl : j < k)
    (hd : p ∣ 10^(k+1)-(1+10^j)) : ¬ p ∣ 10 ∧ ¬ p ∣ 10^(k+1)-1 := by
  have hlt := Nat.pow_lt_pow_right (by decide : 1 < 10) (show j < k+1 by omega)
  have he : 10^(k+1) = (10^(k+1)-(1+10^j)) + (1+10^j) := by omega
  have hn : ¬ p ∣ 10 := by
    intro h
    have h₁ := dvd_pow h (by omega : k+1 ≠ 0)
    have h₂ := dvd_pow h (by omega : j ≠ 0)
    have h₃ : p ∣ 1 + 10^j := (Nat.dvd_add_iff_right hd).mpr (by rw [← he]; exact h₁)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left h₂).mpr h₃)
  refine ⟨hn,?_⟩
  intro h'
  have h₂ : p ∣ 10^j := by
    apply (Nat.dvd_add_iff_right hd).mpr
    have e : ∀ a b : ℕ, a + (1+b) - 1 = a+b := by intros; omega
    rw [← e (10^(k+1)-(1+10^j)) (10^j),← he]
    exact h'
  exact hn (hp.dvd_of_dvd_pow h₂)


/-- A digit-counted application with a moving cutoff. Every sufficiently
long interval of interior positions has an integer whose least prime
factor is larger than B. Only active trial primes are charged. -/
theorem rough_candidate (k B a L : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) (hl : a+L ≤ k)
    (h : 2^((Finset.range (B+1)).filter
      (fun p => Nat.Prime p ∧ ¬p ∣ 10 ∧ ¬p ∣ 10^(k+1)-1)).card ≤ L) :
    ∃ j : ℕ, a ≤ j ∧ j < a+L ∧
      let r := 10^(k+1)-(1+10^j)
      B < r.minFac ∧ (Nat.digits 10 r).length = k+1 ∧ k ≤ (Nat.digits 10 r).count 9 := by
  let S := (Finset.range (B+1)).filter
    (fun p => Nat.Prime p ∧ ¬p ∣ 10 ∧ ¬p ∣ 10^(k+1)-1)
  have hp (p) (hps : p ∈ S) : Nat.Prime p := (Finset.mem_filter.mp hps).2.1
  obtain ⟨j,hj,hu,hn⟩ := uncovered (n := k+1) S hp ha h (by omega)
  have hjk : j < k := by omega
  let r := 10^(k+1)-(1+10^j)
  have hbound : 5 < r := by
    have h' := value_large hk hjk (show (1:ℕ) ≤ 8 by decide)
    simpa [r] using h'.1.trans h'.2
  have hprime := Nat.minFac_prime (show r ≠ 1 by omega)
  have hact := active_prime (k := k) (j := j) hprime (by omega) hjk (Nat.minFac_dvd r)
  have hval := value_properties hjk (show (1:ℕ) ≤ 8 by decide)
  refine ⟨j,hj,hu,?_,?_⟩
  · change B < r.minFac
    by_contra! hle
    exact hn _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),hprime,hact⟩)
      (Nat.minFac_dvd r)
  · simpa only [one_mul] using And.intro hval.1 hval.2.1


/-- For k divisible by three both rivals are composite by digit sum. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → 3 ∣ k →
    ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ p^2 < 10^(k+1) ∧ ¬p ∣ 10 ∧ ¬p ∣ 10^(k+1)-1) →
    (∀ j : ℕ, 1 ≤ j → j < k → ∃ p ∈ S, p ∣ 10^(k+1)-(1+10^j)) →
    (∀ p ∈ S, ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ p ∣ 10^(k+1)-(1+10^j) ∧
      ∀ q ∈ S, q ∣ 10^(k+1)-(1+10^j) → q=p) →
    k ≤ 2^S.card →
    (∀ h : ℕ, 2 ≤ h → h ≤ k → k < h * 2^(S.filter (fun p => ¬p ∣ 10^h-1)).card) →
    ∃ j d : ℕ, j < k ∧ (d=2 ∨ d=4 ∨ d=5 ∨ d=7 ∨ d=8) ∧ (j=0 → d=2 ∨ d=8) ∧
      (∀ p ∈ S, ¬p ∣ 10^(k+1)-(1+d*10^j)) ∧ (10^(k+1)-(1+d*10^j)).Prime

/-- For other lengths retain the two rival exclusions. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ¬3 ∣ k →
    (∀ a : ℕ, (a=1 ∨ a=7) → ¬ (Nat.ofDigits 10 (List.replicate k a ++ [9])).Prime) →
    ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ p^2 < 10^(k+1) ∧ ¬p ∣ 10 ∧ ¬p ∣ 10^(k+1)-1) →
    (∀ j : ℕ, 1 ≤ j → j < k → ∃ p ∈ S, p ∣ 10^(k+1)-(1+10^j)) →
    (∀ p ∈ S, ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ p ∣ 10^(k+1)-(1+10^j) ∧
      ∀ q ∈ S, q ∣ 10^(k+1)-(1+10^j) → q=p) →
    k ≤ 2^S.card →
    (∀ h : ℕ, 2 ≤ h → h ≤ k → k < h * 2^(S.filter (fun p => ¬p ∣ 10^h-1)).card) →
    ∃ j d : ℕ, j < k ∧ (d=2 ∨ d=4 ∨ d=5 ∨ d=7 ∨ d=8) ∧ (j=0 → d=2 ∨ d=8) ∧
      (∀ p ∈ S, ¬p ∣ 10^(k+1)-(1+d*10^j)) ∧ (10^(k+1)-(1+d*10^j)).Prime

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_oeis_a241206_R1_H1_R1.H1 := by
  classical
  intro h₁ h₂ k hk hr
  let N (j : ℕ) := 10^(k+1)-(1+10^j)
  by_cases h : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ (N j).Prime
  · obtain ⟨j,_,hj,hp⟩ := h
    exact ⟨j,1,hj,by decide,by decide,by simpa [N] using hp⟩
  push Not at h
  let S := (Finset.Ico 1 k).image (fun j => (N j).minFac)
  have hlarge (j : ℕ) (hj : j<k) : 5 < N j := by
    have := value_large hk hj (show 1 ≤ 8 by decide)
    simpa [N] using this.1.trans this.2
  have hc (j : ℕ) (hj : 1 ≤ j) (hl : j < k) : ∃ p ∈ S, p ∣ N j :=
    ⟨(N j).minFac,Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨hj,hl⟩),Nat.minFac_dvd _⟩
  have hp (p) (hs : p ∈ S) :
      Nat.Prime p ∧ p^2 < 10^(k+1) ∧ ¬p ∣ 10 ∧ ¬p ∣ 10^(k+1)-1 := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
    have hn := hlarge j hu
    have hq := Nat.minFac_prime (show N j ≠ 1 by omega)
    refine ⟨hq,?_,active_prime hq hl hu (Nat.minFac_dvd _)⟩
    have hlt : N j < 10^(k+1) := by unfold N; exact Nat.sub_lt (by positivity) (by positivity)
    exact (Nat.minFac_sq_le_self (show 0 < N j by omega) (h j hl hu)).trans_lt hlt
  obtain ⟨T,ht,hc',hpriv⟩ := minimal_cover (k := k) N S hc
  obtain ⟨hc₁,hc₂⟩ := all_scales hk T (fun p hpt => (hp p (ht hpt)).1) hc'
  have htest : ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ p^2 < 10^(k+1) ∧ ¬p ∣ 10 ∧ ¬p ∣ 10^(k+1)-1) →
      (∀ j : ℕ, 1 ≤ j → j < k → ∃ p ∈ S, p ∣ 10^(k+1)-(1+10^j)) →
      (∀ p ∈ S, ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ p ∣ 10^(k+1)-(1+10^j) ∧
        ∀ q ∈ S, q ∣ 10^(k+1)-(1+10^j) → q=p) →
      k ≤ 2^S.card →
      (∀ h : ℕ, 2 ≤ h → h ≤ k → k < h * 2^(S.filter (fun p => ¬p ∣ 10^h-1)).card) →
      ∃ j d : ℕ, j < k ∧ (d=2 ∨ d=4 ∨ d=5 ∨ d=7 ∨ d=8) ∧ (j=0 → d=2 ∨ d=8) ∧
        (∀ p ∈ S, ¬p ∣ 10^(k+1)-(1+d*10^j)) ∧ (10^(k+1)-(1+d*10^j)).Prime := by
    by_cases h3 : 3 ∣ k
    · exact h₁ k hk h3
    · exact h₂ k hk h3 hr
  obtain ⟨j,d,hj,hd,_,_,hpr⟩ := htest T (fun p hpt => hp p (ht hpt)) hc' hpriv hc₁
    (fun r hlo _ => hc₂ r hlo)
  exact ⟨j,d,hj,by omega,by omega,hpr⟩

set_option maxHeartbeats 600000 in
/-- A prime in the original step cannot be covered by any prime in
this size range. The units and digit-sum restrictions leave five deficits. -/
theorem needed (h : OMA.R_oeis_a241206_R1_H1_R1.H1) (k : ℕ) (hk : 2 ≤ k)
    (hr : ∀ a : ℕ, (a=1 ∨ a=7) → ¬ (Nat.ofDigits 10 (List.replicate k a ++ [9])).Prime) :
    ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ p^2 < 10^(k+1) ∧ ¬p ∣ 10 ∧ ¬p ∣ 10^(k+1)-1) →
    (∀ j : ℕ, 1 ≤ j → j < k → ∃ p ∈ S, p ∣ 10^(k+1)-(1+10^j)) →
    (∀ p ∈ S, ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ p ∣ 10^(k+1)-(1+10^j) ∧
      ∀ q ∈ S, q ∣ 10^(k+1)-(1+10^j) → q=p) →
    k ≤ 2^S.card →
    (∀ h : ℕ, 2 ≤ h → h ≤ k → k < h * 2^(S.filter (fun p => ¬p ∣ 10^h-1)).card) →
    ∃ j d : ℕ, j < k ∧ (d=2 ∨ d=4 ∨ d=5 ∨ d=7 ∨ d=8) ∧ (j=0 → d=2 ∨ d=8) ∧
      (∀ p ∈ S, ¬p ∣ 10^(k+1)-(1+d*10^j)) ∧ (10^(k+1)-(1+d*10^j)).Prime := by
  intro S hp hc _ _ _
  obtain ⟨j,d,hj,hl,hu,hprime⟩ := h k hk hr
  have hh (p : ℕ) (hs : p ∈ S) : ¬p ∣ 10^(k+1)-(1+d*10^j) := by
    intro hd
    obtain ⟨hpr,hsmall,_⟩ := hp p hs
    have he := (hprime.eq_one_or_self_of_dvd p hd).resolve_left hpr.ne_one
    have hlarge := (value_large hk hj hu).2
    have ht : 10^(k+1) ≤ (10^k)^2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have ht' : p^2 < (10^k)^2 := hsmall.trans_le ht
    exact ht'.not_ge (Nat.pow_le_pow_left (by omega : 10^k ≤ p) _)
  obtain ⟨hopt,hunit⟩ := prime_options hk hj hl hu hprime
  have hd : d ≠ 1 := by
    rintro rfl
    have hj' : 1 ≤ j := by by_contra! he; have := hunit (by omega); omega
    obtain ⟨p,hp',hd⟩ := hc j hj' hj
    exact hh p hp' (by simpa using hd)
  exact ⟨j,d,hj,by omega,hunit,hh,hprime⟩

theorem exact_cover :
    OMA.R_oeis_a241206_R1_H1_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨fun k hk h3 => needed h k hk (no_rivals hk h3),fun k hk _ hr => needed h k hk hr⟩
  · exact fun ⟨h₁,h₂⟩ => main h₁ h₂

end OMA.R_oeis_a241206_R1_H1_R1_H1_R2

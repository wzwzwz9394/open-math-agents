import OMAReductions.R_arxiv_2511_19744_R1_H1_R2_H1_R1
import Mathlib

/-!
McKean, Toda primes (arXiv:2511.19744), Definition 1.1 and Conjecture 1.3.
We work with the fixed multiple D in the parent step.

A minimal counterexample D*m with a unique surviving prime r forces
m squarefree and r-1 already dividing 4*D. Thus it suffices to omit just
one of a finite list of initial primes when building arbitrarily large
sets of primes closed under the factors needed for p-1. We separate 23,
which comes from 11, from all the other initial primes.

The reverse implication uses extension by one prime. Neither unboundedness
assertion is assumed to be settled.

Credit: @kumagi
-/

namespace OMA.R_arxiv_2511_19744_R1_H1_R2_H1_R1_H2_R1

open Finset OMA.S_arxiv_2511_19744
open OMA.R_arxiv_2511_19744_R1

/-- Unbounded sets avoiding 23. -/
def H1 : Prop :=
  let D := 12464256429376445516116368541773655215163858895811109291292172472484716205909702347017803484690330462719175896283407850160689060140822464760046180854778314559914946820058240874998205
  ∀ B : ℕ, ∃ s : Finset ℕ, B < s.card ∧
    ∀ p ∈ s, p.Prime ∧ Odd p ∧ ¬ p ∣ D ∧ p ≠ 23 ∧
      p-1 ∣ 4*(D*∏ a ∈ s, a)

/-- Omitting any one other initial prime. Only r ≤ 4*D+1 need be considered. -/
def H2 : Prop :=
  let D := 12464256429376445516116368541773655215163858895811109291292172472484716205909702347017803484690330462719175896283407850160689060140822464760046180854778314559914946820058240874998205
  ∀ r : ℕ, r.Prime → Odd r → ¬ r ∣ D → r-1 ∣ 4*D → r ≠ 23 →
    ∀ B : ℕ, ∃ s : Finset ℕ, B < s.card ∧
      ∀ p ∈ s, p.Prime ∧ Odd p ∧ ¬ p ∣ D ∧ p ≠ r ∧
        p-1 ∣ 4*(D*∏ a ∈ s, a)

lemma absent {n p : ℕ} (h : IsTodaPrime n p) : ¬ p ∣ n := by
  obtain ⟨hp,_,hd,hc⟩ := h
  intro he
  have hv : p ∣ (p-1)*(4*n/(p-1)) := by
    rw [Nat.mul_div_cancel' hd]
    exact dvd_mul_of_dvd_right he _
  have hne : ¬ p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega) (by have := hp.two_le; omega)
  exact (hp.coprime_iff_not_dvd.mp hc) ((hp.dvd_mul.mp hv).resolve_left hne)

/-- Primes no smaller than p cannot be needed to cover p-1. -/
lemma discard_large {p a : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ t ∈ s, t.Prime ∧ p ≤ t)
    (hd : p-1 ∣ a * ∏ t ∈ s, t) : p-1 ∣ a := by
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | @insert t s ht ih =>
    obtain ⟨htp,hle⟩ := hs t (mem_insert_self _ _)
    have hne : ¬ t ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega) (by have := hp.two_le; omega)
    apply ih (fun b hb => hs b (mem_insert_of_mem hb))
    apply (htp.coprime_iff_not_dvd.mpr hne).symm.dvd_of_dvd_mul_right
    rw [prod_insert ht,mul_comm t,← mul_assoc] at hd
    exact hd

lemma first_missing {D m r : ℕ} (hm : 0 < m)
    (sets : ∀ B : ℕ, ∃ s : Finset ℕ, B < s.card ∧
      ∀ p ∈ s, p.Prime ∧ Odd p ∧ ¬ p ∣ D ∧ p ≠ r ∧ p-1 ∣ 4*(D*∏ a ∈ s, a)) :
    ∃ p, p ≠ r ∧ IsTodaPrime (D*m) p := by
  obtain ⟨s,hcard,hs⟩ := sets m.primeFactors.card
  obtain ⟨q,hqs,hqm⟩ := exists_mem_notMem_of_card_lt_card hcard
  have he : (s.filter (fun t => ¬ t ∣ m)).Nonempty := by
    exact ⟨q,mem_filter.mpr ⟨hqs,fun h => hqm (Nat.mem_primeFactors.mpr ⟨(hs q hqs).1,h,hm.ne'⟩)⟩⟩
  obtain ⟨p,hp,hmin⟩ := exists_min_image _ (fun t => t) he
  obtain ⟨hps,hpm⟩ := mem_filter.mp hp
  obtain ⟨hpp,ho,hpd,hpr,hd⟩ := hs p hps
  refine ⟨p,hpr,isTodaPrime_of hpp ho ?_ (fun h => (hpp.dvd_mul.mp h).elim hpd hpm)⟩
  have hdiv : (∏ t ∈ s with t ∣ m, t) ∣ m := by
    apply prod_primes_dvd
    · exact fun t ht => (hs t (mem_filter.mp ht).1).1.prime
    · exact fun t ht => (mem_filter.mp ht).2
  apply dvd_trans _ (Nat.mul_dvd_mul_left 4 (Nat.mul_dvd_mul_left D hdiv))
  apply discard_large hpp (s.filter (fun t => ¬ t ∣ m))
  · exact fun t ht => ⟨(hs t (mem_filter.mp ht).1).1, hmin t ht⟩
  · rw [mul_assoc,mul_assoc,prod_filter_mul_prod_filter_not]
    exact hd


lemma lift_or_removed {a t p : ℕ} (ht : t.Prime) (hp : IsTodaPrime a p)
    (hne : p ≠ t) : IsTodaPrime (a*t) p := by
  apply isTodaPrime_of hp.1 hp.2.1
  · rw [← mul_assoc]
    exact dvd_mul_of_dvd_left hp.2.2.1 _
  · intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp.1 ht).mp
      ((hp.1.dvd_mul.mp hd).resolve_left (absent hp)))

/-- If at most one witness remains after multiplication by t, the pair
before multiplication must consist precisely of t and the survivor. -/
lemma forced_pair {a t r : ℕ} (ht : t.Prime)
    (all : ∀ p, IsTodaPrime (a*t) p → p = r)
    (pair : ∃ p q, p ≠ q ∧ IsTodaPrime a p ∧ IsTodaPrime a q) :
    IsTodaPrime a t ∧ IsTodaPrime a r := by
  obtain ⟨p,q,hne,hp,hq⟩ := pair
  by_cases h : p = t
  · subst p
    exact ⟨hp, (all q (lift_or_removed ht hq (Ne.symm hne))) ▸ hq⟩
  · have hpr := all p (lift_or_removed ht hp h)
    have hqt : q = t := by
      by_contra hh
      exact hne (hpr.trans (all q (lift_or_removed ht hq hh)).symm)
    exact ⟨hqt ▸ hq,hpr ▸ hp⟩

lemma initial_survivor {D m r : ℕ} (hm : 0 < m)
    (hr : IsTodaPrime (D*m) r)
    (all : ∀ p, IsTodaPrime (D*m) p → p = r)
    (prev : ∀ b, b < m → 0 < b →
      ∃ p q, p ≠ q ∧ IsTodaPrime (D*b) p ∧ IsTodaPrime (D*b) q) :
    IsTodaPrime D r := by
  have force : ∀ t : ℕ, t.Prime → t ∣ m →
      IsTodaPrime (D*(m/t)) t ∧ IsTodaPrime (D*(m/t)) r := by
    intro t ht htm
    apply forced_pair ht
    · rw [mul_assoc,Nat.div_mul_cancel htm]
      exact all
    · exact prev _ (Nat.div_lt_self hm ht.one_lt) (Nat.div_pos (Nat.le_of_dvd hm htm) ht.pos)
  have hsq : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro t ht ht₂
    have hd : t ∣ m := dvd_trans (dvd_mul_right t t) ht₂
    have hdt : t ∣ m/t := by
      apply Nat.dvd_of_mul_dvd_mul_left ht.pos
      rw [Nat.mul_div_cancel' hd]
      exact ht₂
    exact absent (force t ht hd).1 (dvd_mul_of_dvd_right hdt D)
  obtain ⟨k,hk⟩ := hr.2.2.1
  have hpos : 0 < r-1 := by have := hr.1.two_le; omega
  have hmk : m ∣ k := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    apply prod_primes_dvd
    · exact fun t ht => (Nat.prime_of_mem_primeFactors ht).prime
    · intro t ht
      have hd := Nat.dvd_of_mem_primeFactors ht
      obtain ⟨j,hj⟩ := (force t (Nat.prime_of_mem_primeFactors ht) hd).2.2.2.1
      have he : (r-1)*k = (r-1)*(j*t) := by
        rw [← hk,← mul_assoc (r-1),← hj,mul_assoc,mul_assoc,Nat.div_mul_cancel hd]
      rw [Nat.eq_of_mul_eq_mul_left hpos he]
      exact dvd_mul_left _ _
  apply isTodaPrime_of hr.1 hr.2.1
  · obtain ⟨j,hj⟩ := hmk
    refine ⟨j,Nat.eq_of_mul_eq_mul_right hm ?_⟩
    rw [mul_assoc,hk,hj,mul_comm m, mul_assoc]
  · exact fun hd => absent hr (dvd_mul_of_dvd_left hd _)


/-- For any forbidden prime (even a non-initial one), the two-witness
property lets us extend an admissible set indefinitely. -/
lemma extend_sets {D : ℕ} (r : ℕ)
    (pair : ∀ m, 0 < m → ∃ p q, p ≠ q ∧ IsTodaPrime (D*m) p ∧ IsTodaPrime (D*m) q) :
    ∀ B : ℕ, ∃ s : Finset ℕ, B < s.card ∧
      ∀ p ∈ s, p.Prime ∧ Odd p ∧ ¬ p ∣ D ∧ p ≠ r ∧ p-1 ∣ 4*(D*∏ a ∈ s, a) := by
  suffices h : ∀ B : ℕ, ∃ s : Finset ℕ, s.card = B ∧
      ∀ p ∈ s, p.Prime ∧ Odd p ∧ ¬ p ∣ D ∧ p ≠ r ∧ p-1 ∣ 4*(D*∏ a ∈ s, a) by
    intro B
    obtain ⟨s,hs,hp⟩ := h (B+1)
    exact ⟨s,by omega,hp⟩
  intro B
  induction B with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ B ih =>
    obtain ⟨s,hc,hs⟩ := ih
    have hpos : 0 < ∏ a ∈ s, a := prod_pos (fun t ht => (hs t ht).1.pos)
    obtain ⟨p,hpr,hp⟩ : ∃ p, p ≠ r ∧ IsTodaPrime (D*∏ a ∈ s, a) p := by
      obtain ⟨p,q,hne,hp,hq⟩ := pair _ hpos
      by_cases he : p = r
      · exact ⟨q,by subst p; exact Ne.symm hne,hq⟩
      · exact ⟨p,he,hp⟩
    have hps : p ∉ s := fun he =>
      absent hp (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun a => a) he) D)
    have hd : 4*(D*∏ a ∈ s, a) ∣ 4*(D*∏ a ∈ insert p s, a) :=
      Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _
        (prod_dvd_prod_of_subset _ _ _ (subset_insert _ _)))
    refine ⟨insert p s, by rw [card_insert_of_notMem hps,hc],?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨hp.1,hp.2.1,fun h => absent hp (dvd_mul_of_dvd_left h _),hpr,
        hp.2.2.1.trans hd⟩
    · obtain ⟨htp,ho,hnd,hne,htd⟩ := hs t ht
      exact ⟨htp,ho,hnd,hne,htd.trans hd⟩

lemma two_of_avoidance {D : ℕ}
    (one : ∀ m, 0 < m → ∃ p, IsTodaPrime (D*m) p)
    (avoid : ∀ r, IsTodaPrime D r → ∀ m, 0 < m →
      ∃ p, p ≠ r ∧ IsTodaPrime (D*m) p) (m : ℕ) (hm : 0 < m) :
    ∃ p q, p ≠ q ∧ IsTodaPrime (D*m) p ∧ IsTodaPrime (D*m) q := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨r,hr⟩ := one m hm
    by_contra h
    have he : ∀ p, IsTodaPrime (D*m) p → p = r :=
      fun p hp => Classical.byContradiction fun hne => h ⟨p,r,hne,hp,hr⟩
    have hinit := initial_survivor hm hr he ih
    obtain ⟨p,hne,hp⟩ := avoid r hinit m hm
    exact hne (he p hp)



set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma initial_table :
    let D : ℕ := 12464256429376445516116368541773655215163858895811109291292172472484716205909702347017803484690330462719175896283407850160689060140822464760046180854778314559914946820058240874998205
    ∃ s : Finset ℕ, s.card = 201 ∧ ∀ p ∈ s, 100000 ≤ p ∧ IsTodaPrime D p := by
  intro D
  let xs : List ℕ :=
    [100069, 100109, 100699, 101363, 101531, 102071, 102181, 102611, 102859, 103687,
     104021, 104087, 104147, 104597, 104677, 104911, 105727, 106019, 106373, 106531,
     106627, 106877, 107069, 107269, 107971, 108139, 108191, 108287, 108439, 108863,
     108877, 108959, 109453, 109741, 110597, 110819, 110821, 111143, 111973, 112061,
     112181, 112621, 112927, 113027, 114143, 114973, 115133, 115631, 115693, 115781,
     115859, 115987, 116447, 116639, 116707, 116747, 116923, 117563, 118343, 118669,
     118843, 119627, 119771, 120181, 120319, 120661, 120847, 121291, 121453, 121507,
     121661, 121949, 122611, 122827, 122839, 123077, 123091, 123547, 123631, 124909,
     124991, 126229, 127037, 127507, 127541, 127717, 128239, 128399, 128837, 129221,
     129443, 129919, 130621, 131143, 131363, 132199, 132287, 132371, 132637, 132749,
     133069, 133109, 133303, 133981, 134333, 134707, 135043, 135463, 135533, 135787,
     135799, 135979, 136111, 136277, 136397, 136519, 137983, 139021, 139091, 139439,
     139831, 140053, 140171, 140477, 141371, 141461, 142231, 142711, 142871, 143053,
     144887, 145069, 145267, 145391, 145471, 145949, 146011, 146309, 146383, 146407,
     146581, 146941, 147397, 147743, 148517, 148781, 148891, 149143, 149627, 152791,
     153133, 154087, 155171, 155893, 156059, 157669, 157747, 158047, 158341, 158357,
     158573, 158791, 158843, 159853, 160603, 161071, 161573, 162007, 163061, 163573,
     164011, 164191, 164231, 164581, 164831, 166027, 166781, 166909, 167099, 167269,
     167443, 168253, 168323, 168533, 168991, 169243, 170413, 170509, 170539, 170927,
     171679, 172259, 172853, 173141, 173183, 173189, 173263, 173291, 173671, 173933,
     174469]
  have hp : ∀ p ∈ xs, Nat.Prime p := by
    norm_num (config := {maxSteps := 500000}) [xs,List.forall_mem_cons]
  have hv : (xs.all fun p => decide (100000 ≤ p ∧ Odd p ∧ p-1 ∣ 4*D ∧ ¬ p ∣ D)) = true := by
    decide +kernel
  refine ⟨xs.toFinset,?_,?_⟩
  · rw [List.toFinset_card_of_nodup (by decide +kernel : xs.Nodup)]
    rfl
  · intro p ht
    have h := List.mem_toFinset.mp ht
    obtain ⟨hl,ho,hd,hn⟩ := of_decide_eq_true (List.all_eq_true.mp hv p h)
    exact ⟨hl,isTodaPrime_of (hp p h) ho hd hn⟩

/-- A uniform bound, with no assumption on either unbounded set. -/
theorem bounded :
    let D : ℕ := 12464256429376445516116368541773655215163858895811109291292172472484716205909702347017803484690330462719175896283407850160689060140822464760046180854778314559914946820058240874998205
    ∀ m : ℕ, 0 < m → (m < 10^1000 ∨ m.primeFactors.card < 200) →
      ∃ p q, p ≠ q ∧ IsTodaPrime (D*m) p ∧ IsTodaPrime (D*m) q := by
  intro D m hm hb
  obtain ⟨s,hsize,hs⟩ := initial_table
  have avoid : ∀ r : ℕ, ∃ p, p ≠ r ∧ IsTodaPrime (D*m) p := by
    intro r
    by_contra h
    have hcard : 200 ≤ (s.erase r).card := by
      by_cases hr : r ∈ s
      · rw [card_erase_of_mem hr,hsize]
      · rw [erase_eq_of_notMem hr,hsize]; decide
    have ha : ∀ p ∈ s.erase r, 100000 ≤ p ∧ p.Prime ∧ p ∣ m := by
      intro p hp
      obtain ⟨hne,hps⟩ := mem_erase.mp hp
      obtain ⟨hl,hp'⟩ := hs p hps
      refine ⟨hl,hp'.1,?_⟩
      by_contra hn
      apply h
      refine ⟨p,hne,isTodaPrime_of hp'.1 hp'.2.1 ?_ ?_⟩
      · rw [← mul_assoc]
        exact dvd_mul_of_dvd_left hp'.2.2.1 _
      · exact fun hv => (hp'.1.dvd_mul.mp hv).elim (absent hp') hn
    rcases hb with hsmall|hfew
    · apply (not_le_of_gt hsmall)
      calc
        10^1000 = (100000:ℕ)^200 := by decide +kernel
        _ ≤ (100000:ℕ)^(s.erase r).card := Nat.pow_le_pow_right (by decide) hcard
        _ = ∏ _p ∈ s.erase r, (100000:ℕ) := by rw [prod_const]
        _ ≤ ∏ p ∈ s.erase r, p := prod_le_prod (by intros; omega) (fun p hp => (ha p hp).1)
        _ ≤ m := Nat.le_of_dvd hm (prod_primes_dvd m (fun p hp => (ha p hp).2.1.prime)
          (fun p hp => (ha p hp).2.2))
    · have hsub : s.erase r ⊆ m.primeFactors := fun p hp =>
        Nat.mem_primeFactors.mpr ⟨(ha p hp).2.1,(ha p hp).2.2,hm.ne'⟩
      exact (not_le_of_gt hfew) (hcard.trans (card_le_card hsub))
  obtain ⟨q,_,hq⟩ := avoid 0
  obtain ⟨p,hne,hp⟩ := avoid q
  exact ⟨p,q,hne,hp,hq⟩

theorem converse (h : OMA.R_arxiv_2511_19744_R1_H1_R2_H1_R1.H2) : H1 ∧ H2 := by
  let D : ℕ := 12464256429376445516116368541773655215163858895811109291292172472484716205909702347017803484690330462719175896283407850160689060140822464760046180854778314559914946820058240874998205
  have hD : 300 < D := by decide
  have pair : ∀ m, 0 < m → ∃ p q, p ≠ q ∧ IsTodaPrime (D*m) p ∧ IsTodaPrime (D*m) q :=
    fun m hm => h _ (lt_of_lt_of_le hD (Nat.le_mul_of_pos_right D hm)) (dvd_mul_right _ _)
  exact ⟨extend_sets 23 pair, fun r _ _ _ _ _ => extend_sets r pair⟩

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H1_R2_H1_R1.H2 := by
  intro h₁ h₂ n hn hd
  let D : ℕ := 12464256429376445516116368541773655215163858895811109291292172472484716205909702347017803484690330462719175896283407850160689060140822464760046180854778314559914946820058240874998205
  obtain ⟨m,rfl⟩ : D ∣ n := hd
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hn; omega)
  apply two_of_avoidance _ _ m hm
  · intro a ha
    obtain ⟨p,_,hp⟩ := first_missing (D := D) (r := 23) ha h₁
    exact ⟨p,hp⟩
  · intro r hr a ha
    apply first_missing ha
    by_cases he : r = 23
    · subst r; exact h₁
    · exact h₂ r hr.1 hr.2.1 (absent hr) hr.2.2.1 he

end OMA.R_arxiv_2511_19744_R1_H1_R2_H1_R1_H2_R1

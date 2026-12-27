import OMAReductions.R_oeis_a399375_R1_H2_R1

namespace TreePower

open OMA.S_oeis_a399375

private theorem next_prime_spec (n : ℕ) : n < nextPrime n ∧ (nextPrime n).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (n + 1))

private theorem next_prime_le {n p : ℕ} (hnp : n < p) (hp : p.Prime) : nextPrime n ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes (n + 1)) ⟨hnp, hp⟩

private theorem next_prime_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : nextPrime p = nextPrime q) : p = q := by
  apply le_antisymm
  · by_contra! hqp
    exact (not_le_of_gt (next_prime_spec p).1) (h ▸ next_prime_le hqp hp)
  · by_contra! hpq
    exact (not_le_of_gt (next_prime_spec q).1) (h ▸ next_prime_le hpq hq)

private theorem shift_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    A003961 (p ^ e) = nextPrime p ^ e := by
  simp [A003961, hp.primeFactorsList_pow, List.prod_replicate]

theorem shift_odd (n : ℕ) : Odd (A003961 n) := by
  suffices ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → Odd (l.map nextPrime).prod from
    this n.primeFactorsList (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    intro hl
    have hp := hl p (by simp)
    have hp' : Odd (nextPrime p) :=
      (next_prime_spec p).2.odd_iff.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt hp.two_le (next_prime_spec p).1))
    exact hp'.mul (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)))

theorem shift_back {n q e : ℕ} (hn : n ≠ 0) (hq : q.Prime) (he : 0 < e)
    (h : A003961 n = q ^ e) : ∃ p : ℕ, p.Prime ∧ n = p ^ e := by
  have hperm : (n.primeFactorsList.map nextPrime).Perm (q ^ e).primeFactorsList :=
    Nat.primeFactorsList_unique h (by
      rintro _ hx
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
      exact (next_prime_spec x).2)
  have hmap : n.primeFactorsList.map nextPrime = List.replicate e q := by
    rw [hq.primeFactorsList_pow, List.perm_replicate] at hperm
    exact hperm
  have hmem : q ∈ n.primeFactorsList.map nextPrime := by
    rw [hmap]
    exact List.mem_replicate.mpr ⟨he.ne', rfl⟩
  obtain ⟨p, hp, hshift⟩ := List.mem_map.mp hmem
  have hp' := Nat.prime_of_mem_primeFactorsList hp
  have hlen : n.primeFactorsList.length = e := by
    simpa using congrArg List.length hmap
  have hlist : n.primeFactorsList = List.replicate e p := by
    rw [← hlen]
    apply List.eq_replicate_of_mem
    intro r hr
    apply next_prime_inj (Nat.prime_of_mem_primeFactorsList hr) hp'
    rw [hshift]
    apply List.eq_of_mem_replicate
    rw [← hmap]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  exact ⟨p, hp', by rw [← Nat.prod_primeFactorsList hn, hlist, List.prod_replicate]⟩

theorem comparable_power {p e i m : ℕ} (hp : p.Prime) (he : 0 < e) (hm : 0 < m)
    (h : (A003961^[i]) (p ^ e) = m ∨ (A003961^[i]) m = p ^ e) :
    ∃ q : ℕ, q.Prime ∧ m = q ^ e := by
  rcases h with h | h
  · clear hm
    subst m
    induction i with
    | zero => exact ⟨p, hp, rfl⟩
    | succ i ih =>
      obtain ⟨q, hq, hi⟩ := ih
      exact ⟨nextPrime q, (next_prime_spec q).2, by
        rw [Function.iterate_succ_apply', hi, shift_prime_pow hq]⟩
  · induction i generalizing m with
    | zero => exact ⟨p, hp, h⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply] at h
      obtain ⟨q, hq, hqpow⟩ := ih (shift_odd m).pos h
      exact shift_back hm.ne' hq he hqpow

end TreePower

namespace TreePower

theorem odd_pow_add_one_ne (p e r : ℕ) (hp : 3 ≤ p) (hpOdd : Odd p)
    (he : 3 ≤ e) (heOdd : Odd e) :
    p ^ e + 1 ≠ (2 ^ (e - 1) + 1) * 2 ^ r := by
  let Q := (p ^ e + 1) / (p + 1)
  have hDiv : p + 1 ∣ p ^ e + 1 := by
    simpa using (heOdd.nat_add_dvd_pow_add_pow (x := p) (y := 1))
  have hFactor : (p + 1) * Q = p ^ e + 1 := Nat.mul_div_cancel' hDiv
  have hSquare : p ^ 2 ≡ 1 [MOD (p + 1) * 2] := by
    obtain ⟨k, hk⟩ := hpOdd.exists_bit1
    have h : p ^ 2 = 1 + ((p + 1) * 2) * k := by rw [hk]; ring
    rw [h]
    exact (Nat.modEq_zero_iff_dvd.mpr ⟨k, rfl⟩).add_left 1
  have hMod : p ^ e + 1 ≡ p + 1 [MOD (p + 1) * 2] := by
    obtain ⟨k, hk⟩ := heOdd.exists_bit1
    rw [hk, pow_succ, pow_mul]
    simpa only [one_pow, one_mul] using
      (((hSquare.pow k).mul (Nat.ModEq.refl p)).add_right 1)
  have hQOdd : Odd Q := by
    have h : (p + 1) * Q ≡ (p + 1) * 1 [MOD (p + 1) * 2] := by
      simpa only [hFactor, mul_one] using hMod
    exact Nat.odd_iff.mpr (h.mul_left_cancel' (Nat.succ_ne_zero p))
  intro hEq
  have hQDvd : Q ∣ p ^ e + 1 := ⟨p + 1, by rw [mul_comm, hFactor]⟩
  rw [hEq] at hQDvd
  have hSmallDvd : Q ∣ 2 ^ (e - 1) + 1 :=
    (hQOdd.coprime_two_right.pow_right r).dvd_of_dvd_mul_right hQDvd
  have hLarge : (p + 1) * (2 ^ (e - 1) + 1) < p ^ e + 1 := by
    let t := e - 3
    have he₁ : e - 1 = 2 + t := by dsimp [t]; omega
    have he₃ : e = 3 + t := by dsimp [t]; omega
    have ht : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
    have hc : 9 * p ≤ p ^ 3 := by
      simpa [pow_succ, mul_assoc] using
        Nat.mul_le_mul_right p (Nat.pow_le_pow_left hp 2)
    have hFive : 5 * (p + 1) ≤ p ^ 3 := by omega
    rw [he₁, he₃]
    simp only [pow_add]
    calc
      (p + 1) * (2 ^ 2 * 2 ^ t + 1) ≤ (p + 1) * (5 * 2 ^ t) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = (5 * (p + 1)) * 2 ^ t := by ac_rfl
      _ ≤ p ^ 3 * p ^ t :=
        Nat.mul_le_mul hFive (Nat.pow_le_pow_left (by omega) t)
      _ < p ^ 3 * p ^ t + 1 := Nat.lt_succ_self _
  have hQGt : 2 ^ (e - 1) + 1 < Q := by
    rw [← hFactor] at hLarge
    exact lt_of_not_ge fun h => (not_le_of_gt hLarge) (Nat.mul_le_mul_left _ h)
  exact (not_le_of_gt hQGt) (Nat.le_of_dvd (Nat.succ_pos _) hSmallDvd)

end TreePower
namespace TreePower
open OMA.S_oeis_a399375

private theorem left_tree {k : ℕ} (hk : 1 < k) (h : k%2=0) :
    A163511 k = 2*A163511 (k/2) := by rw [A163511]; simp [show ¬ k≤1 by omega,h]
private theorem right_tree {k : ℕ} (hk : 1 < k) (h : k%2≠0) :
    A163511 k = A003961 (A163511 (k/2)) := by rw [A163511]; simp [show ¬ k≤1 by omega,h]

theorem tree_pos (k : ℕ) : 0 < A163511 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k≤1
    · rw [A163511,if_pos h]; omega
    by_cases hb : k%2=0
    · rw [left_tree (by omega) hb]; exact Nat.mul_pos (by decide) (ih _ (by omega))
    · rw [right_tree (by omega) hb]; unfold A003961
      apply List.prod_pos; intro p hp
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      exact (Nat.find_spec (Nat.exists_infinite_primes (q+1))).2.pos

private theorem pure_address (hodd : ∀ m, Odd (A003961 m)) {k e : ℕ} (hk : 0<k)
    (h : A163511 k=2^e) : k*2=2^e := by
  induction k using Nat.strong_induction_on generalizing e with
  | h k ih =>
    by_cases h1 : k=1
    · subst k; simpa [A163511] using h
    have hk' : 1<k := by omega
    by_cases hb : k%2=0
    · rw [left_tree hk' hb] at h
      cases e with
      | zero => simp at h
      | succ e =>
        rw [pow_succ] at h ⊢
        have he := ih (k/2) (by omega) (e:=e) (by omega) (by omega)
        omega
    · rw [right_tree hk' hb] at h
      cases e with
      | zero =>
        simp only [pow_zero] at h
        -- A shift can equal one only if its input has no prime factors.
        have htree : ∀ j : ℕ, 0<j → 1<A163511 j := by
          intro j
          induction j using Nat.strong_induction_on with
          | h j ij =>
            intro hj
            by_cases hj1 : j=1
            · subst j; rw [A163511, if_pos (le_refl 1)]; decide
            by_cases hjb : j%2=0
            · rw [left_tree (by omega) hjb]; have := tree_pos (j/2); omega
            · rw [right_tree (by omega) hjb]
              have hm := ij (j/2) (by omega) (by omega)
              unfold A003961
              have hne : (A163511 (j/2)).primeFactorsList ≠ [] := by
                intro hz; have := Nat.prod_primeFactorsList (show A163511 (j/2) ≠ 0 by omega); rw [hz] at this; simp at this; omega
              cases hf : (A163511 (j/2)).primeFactorsList with
              | nil => contradiction
              | cons q l =>
                simp only [List.map_cons,List.prod_cons]
                exact one_lt_mul_of_lt_of_le ((Nat.find_spec (Nat.exists_infinite_primes (q+1))).2.one_lt) (by
                  change 0 < (l.map nextPrime).prod
                  apply List.prod_pos; intro a ha; obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
                  exact (Nat.find_spec (Nat.exists_infinite_primes (b+1))).2.pos)
        have := htree k hk; rw [right_tree hk' hb,h] at this; omega
      | succ e =>
        obtain ⟨t,ht⟩ := hodd (A163511 (k/2)); rw [h,pow_succ] at ht; omega

theorem address (hodd : ∀ m, Odd (A003961 m))
    (hback : ∀ {n q e : ℕ}, n≠0 → q.Prime → 0<e → A003961 n=q^e → ∃ p : ℕ,p.Prime ∧ n=p^e)
    {k q e : ℕ} (hk : 0<k) (hq : q.Prime) (he : 0<e) (h : A163511 k=q^e) :
    ∃ r : ℕ, k+1=(2^(e-1)+1)*2^r := by
  induction k using Nat.strong_induction_on generalizing q with
  | h k ih =>
    by_cases hb : k%2=0 ∨ k=1
    · have hd : 2 ∣ q^e := by
        rw [←h]; rcases hb with hb | rfl
        · rw [left_tree (by omega) hb]; exact dvd_mul_right _ _
        · rw [A163511, if_pos (le_refl 1)]
      have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow hd)
      subst q
      have hm := pure_address hodd hk h
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
      refine ⟨0,?_⟩; simp only [pow_succ] at hm; simp; omega
    · have hk' : 1<k := by omega
      rw [right_tree hk' (by tauto)] at h
      obtain ⟨p,hp,hm⟩ := hback (tree_pos (k/2)).ne' hq he h
      obtain ⟨r,hr⟩ := ih (k/2) (by omega) (by omega) hp hm
      refine ⟨r+1,?_⟩; rw [pow_succ _ r,←Nat.mul_assoc,←hr]; omega
end TreePower
open OMA.S_oeis_a399375 TreePower

theorem OMA.solution : OMA.R_oeis_a399375_R1_H2_R1.H1 := by
  intro p e hp hpo he heo
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨t,ht⟩ := hpo; omega
  have hpe : 0 < p^e := pow_pos hp.pos _
  have impossible (i : ℕ) (hi : A003961^[i] (p^e) = A163511 (p^e) ∨
      A003961^[i] (A163511 (p^e)) = p^e) : False := by
    obtain ⟨q,hq,ht⟩ := comparable_power hp (by omega) (tree_pos _) hi
    obtain ⟨r,hr⟩ := address shift_odd (fun hn hq he h => shift_back hn hq he h) hpe hq (by omega) ht
    exact odd_pow_add_one_ne p e r hp3 hpo he heo hr
  exact ⟨fun i hi => impossible i (.inl hi), fun i hi => impossible i (.inr hi)⟩

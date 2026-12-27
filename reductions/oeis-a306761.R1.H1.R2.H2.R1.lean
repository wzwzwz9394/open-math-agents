import OMAReductions.R_oeis_a306761_R1_H1_R2

-- Reduction oeis-a306761.R1.H1.R2.H2.R1 of step oeis-a306761.R1.H1.R2.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a306761_R1_H1_R2_H2_R1

open OMA.R_oeis_a306761_R1_H1_R2
open OMA.S_oeis_a306761

/- The parent resolves the small range through 12. Here the kernel checks
four explicit even witnesses and every possible smaller odd support
through 16. For larger n replace each division by a sum of residues of
successive decimal prefixes. The two regimes below separate the roles
of 3 in the prime support. -/

def H1 : Prop :=
  ∀ n k : ℕ, 17 ≤ n → Odd k → k.primeFactors.card = n →
    (∀ p ∈ k.primeFactors, p % 18 = 1) → 18^n * n.factorial < k →
    (∀ p ∈ k.primeFactors, 9 * (∑ i ∈ Finset.range ((Nat.digits 10 k).length+1),
        (k / 10^i) % p) = (p-1) * (Nat.digits 10 k).sum) →
    ∃ t ∈ S n, t < k

def H2 : Prop :=
  ∀ n k : ℕ, 17 ≤ n → Odd k → k.primeFactors.card = n → 27 ∣ k →
    (5 ∣ k → (Nat.digits 10 k).sum =
      9 * ((Nat.digits 10 k).filter (fun d => decide (5 ≤ d))).length) →
    (∀ p ∈ k.primeFactors, 9 * (∑ i ∈ Finset.range ((Nat.digits 10 k).length+1),
        (k / 10^i) % p) = (p-1) * (Nat.digits 10 k).sum) →
    ∃ t ∈ S n, t < k

/- For each witness, a set of n−2 small primes gives a bound on the
largest prime after removing 3. Search the remaining primes in order.
At each leaf the multiplier is unrestricted, allowing repeated powers.
A branch with r primes still to choose and current product v has lower
bound v*p^r, where p is the next available prime. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a306761.R1.H1.R2.lean#L118-L126 (via LTS Wiki)
theorem witness_factors39 {k n : ℕ} (ps : List ℕ)
    (h : ps.prod = k ∧ (∀ p ∈ ps, Nat.Prime p) ∧ ps.toFinset.card = n ∧
        ∀ p ∈ ps, (Nat.digits 10 (k / p)).sum = (Nat.digits 10 k).sum) :
    k ∈ S n := by
  obtain ⟨hk, hps, hn, hd⟩ := h
  have heq : k.primeFactors = ps.toFinset :=
    List.toFinset_eq_of_perm _ _ (Nat.primeFactorsList_unique hk hps).symm
  simp only [S, Set.mem_ofPred_eq, heq, List.mem_toFinset]
  exact ⟨hn, hd⟩

theorem witness13 : 231801840681981570 ∈ S 13 := by
  apply witness_factors39 [2,3,3,3,5,7,11,13,19,23,29,67,73,101,137]
  decide +kernel

theorem witness14 : 88014241587160398510 ∈ S 14 := by
  apply witness_factors39 [2,3,3,3,5,7,11,13,17,29,37,41,47,53,67,2609]
  decide +kernel

theorem witness15 : 4667279105132147584080 ∈ S 15 := by
  apply witness_factors39 [2,2,2,2,3,3,3,5,7,11,13,17,19,29,37,41,43,107,137,241]
  decide +kernel

theorem witness16 : 31588615984202305258230 ∈ S 16 := by
  apply witness_factors39 [2,3,3,3,5,7,11,13,17,19,23,29,41,47,59,67,229,311]
  decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a306761.R1.H1.R2.lean#L24-L77 (via LTS Wiki)
-- Adapted from @dchaplinsky's support_cases,
-- reductions/oeis-a306761.R1.H1.R2.lean, lines 24–63.
theorem odd_support39 {k n : ℕ} (hn : 1 < n) (hk : k ∈ S n) (ho : Odd k) (h3 : 3 ∣ k) :
    ∃ s : Finset ℕ, s.card = n-1 ∧ (∀ p ∈ s, p.Prime ∧ 5 ≤ p) ∧
      (27 * ∏ p ∈ s, p) ∣ k ∧ 3 ∈ k.primeFactors ∧ s ⊆ k.primeFactors ∧
      (k = 27 * ∏ p ∈ s, p ∨
        (∃ j : ℕ, 3 ≤ j ∧ Odd j ∧ k = (27 * ∏ p ∈ s, p) * j)) := by
  obtain ⟨hcard, heq⟩ := hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hn.not_ge
    rw [← hcard]
    simp
  have hm := Nat.prime_three.mem_primeFactors h3 hk0
  have h27 : 27 ∣ k := by
    have hh := Nat.modEq_nine_digits_sum (k / 3)
    rw [heq 3 hm] at hh
    have hmod := hh.trans (Nat.modEq_nine_digits_sum k).symm
    unfold Nat.ModEq at hmod
    omega
  let s := k.primeFactors.erase 3
  have hsub : s ⊆ k.primeFactors := Finset.erase_subset _ _
  have hprod : (∏ p ∈ s, p) ∣ k :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd k)
  have hcop : Nat.Coprime 27 (∏ p ∈ s, p) := by
    change Nat.Coprime (3^3) (∏ p ∈ s, p)
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact (Nat.coprime_primes Nat.prime_three (Nat.prime_of_mem_primeFactors (hsub hp))).mpr
      (Finset.mem_erase.mp hp).1.symm
  have hdvd := hcop.mul_dvd_of_dvd_of_dvd h27 hprod
  refine ⟨s, ?_, ?_, hdvd, hm, hsub, ?_⟩
  · exact (Finset.card_erase_of_mem hm).trans (by rw [hcard])
  · intro p hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp (hsub hp)
    refine ⟨hpr, ?_⟩
    have hl := hpr.two_le
    have hne := (Finset.mem_erase.mp hp).1
    have hodd := Nat.odd_iff.mp (ho.of_dvd_nat hd)
    omega
  · obtain ⟨j, hj⟩ := hdvd
    have hjodd : Odd j := (Nat.odd_mul.mp (hj ▸ ho)).2
    by_cases h : j = 1
    · exact Or.inl (by simpa only [h, mul_one] using hj)
    · refine Or.inr ⟨j, ?_, hjodd, hj⟩
      rw [Nat.odd_iff] at hjodd
      omega

theorem pure39 {s : Finset ℕ} {k : ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p)
    (h : k = 27 * ∏ p ∈ s, p) :
    Squarefree (k / 27) ∧ ¬ 3 ∣ k / 27 := by
  rw [h, Nat.mul_div_cancel_left _ (by decide : 0 < 27)]
  constructor
  · refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p hp => (hs p hp).1.squarefree)
    intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp).1 (hs q hq).1).mpr hne)
  · apply Nat.prime_three.coprime_iff_not_dvd.mp
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hpr, hge⟩ := hs p hp
    exact (Nat.coprime_primes Nat.prime_three hpr).mpr (by omega)
private theorem progression_product39 (P : Finset ℕ)
    (hP : ∀ p ∈ P, 1 < p ∧ p % 18 = 1) :
    (∏ i ∈ Finset.range P.card, (18 * (i+1) + 1)) ≤ ∏ p ∈ P, p := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert p P hlt ih =>
    have hnp : p ∉ P := fun hp => lt_irrefl p (hlt p hp)
    obtain ⟨hp, hr⟩ := hP p (Finset.mem_insert_self _ _)
    have hP' : ∀ q ∈ P, 1 < q ∧ q % 18 = 1 :=
      fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hsize : P.card ≤ (Finset.range (p/18 - 1)).card := by
      apply Finset.card_le_card_of_injOn (fun q => q/18 - 1)
      · intro q hq
        have := hlt q hq
        obtain ⟨hq1, hqr⟩ := hP' q hq
        apply Finset.mem_range.mpr
        dsimp only
        omega
      · intro q hq r hr' he
        obtain ⟨hq1, hqr⟩ := hP' q hq
        obtain ⟨hr1, hrr⟩ := hP' r hr'
        dsimp only at he
        omega
    rw [Finset.card_range] at hsize
    rw [Finset.card_insert_of_notMem hnp, Finset.prod_range_succ,
      Finset.prod_insert hnp, mul_comm p]
    exact Nat.mul_le_mul (ih hP') (by omega)

-- The congruence argument follows @dchaplinsky's support_cases in
-- reductions/oeis-a306761.R1.H1.R2.lean, lines 34–37 and 64–77.
theorem no_three {k n : ℕ} (hn : 1 < n) (hk : k ∈ S n) (ho : Odd k) (h3 : ¬ 3 ∣ k) :
    (∀ p ∈ k.primeFactors, p % 18 = 1) ∧
    (∏ i ∈ Finset.range n, (18 * (i+1) + 1)) ≤ k := by
  obtain ⟨hcard, heq⟩ := hk
  have hk0 : 0 < k := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    apply hn.not_ge
    rw [← hcard]
    simp
  have hcop : Nat.Coprime 9 k :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2
  have hres (p : ℕ) (hp : p ∈ k.primeFactors) : p % 18 = 1 := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hmod : k / p ≡ k [MOD 9] := by
      have hh := Nat.modEq_nine_digits_sum (k / p)
      rw [heq p hp] at hh
      exact hh.trans (Nat.modEq_nine_digits_sum k).symm
    have hp1 : p ≡ 1 [MOD 9] := by
      apply Nat.ModEq.cancel_right_of_coprime hcop
      rw [one_mul]
      exact (hmod.symm.mul_left p).trans (by rw [Nat.mul_div_cancel' hd])
    have hodd := Nat.odd_iff.mp (ho.of_dvd_nat hd)
    unfold Nat.ModEq at hp1
    omega
  refine ⟨hres, ?_⟩
  rw [← hcard]
  exact (progression_product39 k.primeFactors
    (fun p hp => ⟨(Nat.prime_of_mem_primeFactors hp).one_lt, hres p hp⟩)).trans
    (Nat.le_of_dvd hk0 (Nat.prod_primeFactors_dvd k))

theorem no_three_factorial {k n : ℕ} (hn : 1 < n) (hk : k ∈ S n) (ho : Odd k)
    (h3 : ¬ 3 ∣ k) : 18^n * n.factorial < k := by
  refine lt_of_lt_of_le ?_ (no_three hn hk ho h3).2
  calc
    _ = ∏ i ∈ Finset.range n, 18*(i+1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        Finset.prod_range_add_one_eq_factorial]
    _ < _ := Finset.prod_lt_prod_of_nonempty (fun _ _ => by positivity)
      (fun _ _ => Nat.lt_succ_self _) ⟨0, Finset.mem_range.mpr (by omega)⟩

private theorem prefix_floor39 (d n : ℕ) (hn : n < 10^d) :
    (Nat.digits 10 n).sum + 9 * (∑ i ∈ Finset.range (d+1), n / 10^i) = 10*n := by
  induction d generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this]
  | succ d ih =>
    by_cases hz : n = 0
    · simp [hz]
    have h : n/10 < 10^d := by
      rwa [Nat.div_lt_iff_lt_mul (by decide : 0 < 10), ← pow_succ]
    have hi := ih (n/10) h
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz, List.sum_cons,
      Finset.sum_range_succ', pow_zero, Nat.div_one]
    simp only [pow_succ' 10, ← Nat.div_div_eq_div_mul]
    omega

theorem prefix_identity39 (p k : ℕ) (hd : p ∣ k) :
    (Nat.digits 10 k).sum +
      9 * (∑ i ∈ Finset.range ((Nat.digits 10 k).length + 1), (k / 10^i) % p) =
      p * (Nat.digits 10 (k / p)).sum := by
  let d := (Nat.digits 10 k).length
  have hk : k < 10^d := Nat.lt_base_pow_length_digits (by decide)
  have h1 := prefix_floor39 d k hk
  have h2 := congrArg (p * ·) (prefix_floor39 d (k/p) ((Nat.div_le_self k p).trans_lt hk))
  have hs : (∑ i ∈ Finset.range (d+1), k / 10^i) =
      p * (∑ i ∈ Finset.range (d+1), k / p / 10^i) +
      (∑ i ∈ Finset.range (d+1), (k / 10^i) % p) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.div_div_eq_div_mul, mul_comm p (10^i), ← Nat.div_div_eq_div_mul,
      Nat.div_add_mod]
  rw [hs] at h1
  rw [mul_left_comm p 10, Nat.mul_div_cancel' hd] at h2
  change (Nat.digits 10 k).sum + 9 * (∑ i ∈ Finset.range (d+1), (k / 10^i) % p) =
    p * (Nat.digits 10 (k / p)).sum
  linarith only [h1, h2]

theorem prefix_sum39 (p k : ℕ) (hp : 0 < p) (hd : p ∣ k) :
    (Nat.digits 10 (k / p)).sum = (Nat.digits 10 k).sum ↔
    9 * (∑ i ∈ Finset.range ((Nat.digits 10 k).length + 1), (k / 10^i) % p) =
      (p-1) * (Nat.digits 10 k).sum := by
  rw [← Nat.mul_right_inj hp.ne', ← prefix_identity39 p k hd, Nat.sub_mul, one_mul]
  have := Nat.le_mul_of_pos_left (Nat.digits 10 k).sum hp
  omega

-- The incoming carry is at most one, so doubling a digit produces
-- an outgoing carry exactly when the original digit is at least five.
private theorem double_digits39 (k c : ℕ) (hc : c ≤ 1) :
    (Nat.digits 10 (2*k+c)).sum +
      9 * ((Nat.digits 10 k).filter (fun d => decide (5 ≤ d))).length =
      2 * (Nat.digits 10 k).sum + c := by
  induction k using Nat.strong_induction_on generalizing c with
  | h k ih =>
    by_cases hz : k = 0
    · subst k
      interval_cases c <;> decide +kernel
    have hlt : k/10 < k := Nat.div_lt_self (by omega) (by decide)
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : 2*k+c ≠ 0),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz]
    simp only [List.sum_cons, List.filter_cons, decide_eq_true_eq]
    by_cases hd : 5 ≤ k % 10
    · rw [if_pos hd, List.length_cons,
        show (2*k+c)/10 = 2*(k/10)+1 by omega]
      have := ih (k/10) hlt 1 le_rfl
      omega
    · rw [if_neg hd, show (2*k+c)/10 = 2*(k/10)+0 by omega]
      have := ih (k/10) hlt 0 (by decide)
      omega

theorem five39 (k : ℕ) (h5 : 5 ∣ k)
    (h : (Nat.digits 10 (k/5)).sum = (Nat.digits 10 k).sum) :
    (Nat.digits 10 k).sum =
      9 * ((Nat.digits 10 k).filter (fun d => decide (5 ≤ d))).length := by
  by_cases hz : k = 0
  · simp [hz]
  have hmul : 2*k = 10*(k/5) := by omega
  have hd := double_digits39 k 0 (by decide)
  rw [Nat.add_zero, hmul, Nat.digits_base_mul (by decide : 1 < 10)
    (by omega : 0 < k/5), List.sum_cons, zero_add, h] at hd
  omega

theorem support_cap {s : Finset ℕ} {k w n : ℕ} (hc : s.card = n-1)
    (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) (hd : (27 * ∏ p ∈ s, p) ∣ k)
    (hk : 0 < k) (hlt : k < w) (t : Finset ℕ) (u B q : ℕ) (hq : q ∉ s)
    (cert : 0 < u ∧ t.card = n-2 ∧ (∀ p ∈ t, p ≤ u) ∧
      (∀ i : Fin u, i.val.Prime → 5 ≤ i.val → i.val ≠ q → i.val ∈ t) ∧
      w ≤ 27 * (B * ∏ p ∈ t, p)) :
    ∀ p ∈ s, p < B := by
  intro p hp
  obtain ⟨hu,ht,hcap,hsmall,hval⟩ := cert
  have hcard : (s.erase p).card = t.card := by
    rw [Finset.card_erase_of_mem hp, hc, ht]
    omega
  have hout : ∀ r ∈ s.erase p, r ∉ t → u ≤ r := by
    intro r hr hrt
    have hrs := (Finset.mem_erase.mp hr).2
    obtain ⟨hpr, hl⟩ := hs r hrs
    have hrq : r ≠ q := by rintro rfl; exact hq hrs
    exact le_of_not_gt (fun h => hrt (hsmall ⟨r, h⟩ hpr hl hrq))
  have hmin : (∏ q ∈ t, q) ≤ ∏ q ∈ s.erase p, q := by
    rcases product_gap (s.erase p) t u u hcard le_rfl hcap hout with he | hh
    · rw [he]
    · exact Nat.le_of_mul_le_mul_left hh hu
  have hbound := Nat.le_of_dvd hk hd
  rw [← Finset.mul_prod_erase s (fun q => q) hp] at hbound
  by_contra! h
  exact hlt.not_ge (hval.trans ((Nat.mul_le_mul_left 27 (Nat.mul_le_mul h hmin)).trans hbound))


private theorem fast39_recip (x d L W K : ℕ) (hx : x < W) (hd : 0 < d)
    (hl : L ≤ K % (L*W) * d) (hu : (K % (L*W) * d - L)*W < L) :
    x*K / L % W = x / d := by
  let a := K % (L*W)
  let e := a*d - L
  have he : a*d = L + e := (Nat.add_sub_of_le hl).symm
  have herr : x*e < L := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left e hx.le).trans_lt hu
  have hv : x*a / L = x / d := by
    apply Nat.div_eq_of_lt_le
    · apply Nat.le_of_mul_le_mul_right _ hd
      calc
        x/d * L * d = x/d * d * L := by ring
        _ ≤ x * L := Nat.mul_le_mul_right _ (Nat.div_mul_le_self x d)
        _ ≤ x * (a*d) := Nat.mul_le_mul_left _ hl
        _ = _ := by ring
    · apply Nat.lt_of_mul_lt_mul_right (a := d)
      calc
        x*a*d = x*L + x*e := by rw [mul_assoc, he, mul_add]
        _ < (x+1)*L := by rw [add_mul, one_mul]; exact Nat.add_lt_add_left herr _
        _ ≤ d*(x/d+1)*L := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ x hd)
        _ = _ := by ring
  calc
    x*K / L % W = x*a / L % W := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x*a)]
      exact congrArg (· / L) (Nat.mul_mod_mod x K (L*W)).symm
    _ = x / d := by rw [hv, Nat.mod_eq_of_lt ((Nat.div_le_self x d).trans_lt hx)]

private theorem fast39_fold (b n k : ℕ) (hb : 1 ≤ b) (hn : n < b^k) :
    n ≡ ∑ i ∈ Finset.range k, n / b^i % b [MOD b-1] := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, Nat.ModEq]
  | succ k ih =>
    have h : n/b < b^k := by
      rwa [Nat.div_lt_iff_lt_mul hb, ← pow_succ]
    have h1 : b ≡ 1 [MOD b-1] := ((Nat.modEq_iff_dvd' hb).mpr (dvd_refl _)).symm
    have h2 := h1.mul (ih (n/b) h)
    rw [one_mul] at h2
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one]
    simp only [pow_succ' b, ← Nat.div_div_eq_div_mul]
    have ht := h2.add (Nat.ModEq.refl (n%b))
    rw [Nat.div_add_mod] at ht
    exact ht

private theorem fast39_block (x K M i : ℕ) (hx : x < 2^80)
    (hm : M / 2^(240*i) % 2^240 = 2^80-1)
    (hl : let L := 2^160 * 2^(240*i)
          L ≤ K % (L*2^80) * 10^(i+1) ∧ (K % (L*2^80) * 10^(i+1) - L) * 2^80 < L) :
    (((x*K) >>> 160) &&& M) / (2^240)^i % 2^240 = x / 10^(i+1) := by
  rw [← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow, hm,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (show (2:ℕ)^80 ∣ 2^240 from
      pow_dvd_pow _ (by decide)), Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  exact fast39_recip x (10^(i+1)) (2^160 * 2^(240*i)) (2^80) K hx
    (by positivity) hl.1 hl.2

private theorem fast39_packed {x : ℕ} (h : x < 10^24) (K M : ℕ)
    (hm : M < (2^240)^23)
    (hc : ∀ i : Fin 23,
      M / 2^(240*i.val) % 2^240 = 2^80-1 ∧
      (let L := 2^160 * 2^(240*i.val)
       L ≤ K % (L*2^80) * 10^(i.val+1) ∧
       (K % (L*2^80) * 10^(i.val+1) - L) * 2^80 < L)) :
    (((x*K) >>> 160) &&& M) % (2^240-1) =
      ∑ i ∈ Finset.range 23, x / 10^(i+1) := by
  let v := ((x*K) >>> 160) &&& M
  have hv : v < (2^240)^23 := Nat.and_le_right.trans_lt hm
  have hx : x < 2^80 := h.trans (by decide)
  have he : (∑ i ∈ Finset.range 23, v / (2^240)^i % 2^240) =
      ∑ i ∈ Finset.range 23, x / 10^(i+1) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hc' := hc ⟨i, Finset.mem_range.mp hi⟩
    exact fast39_block x K M i hx hc'.1 hc'.2
  have hsum : (∑ i ∈ Finset.range 23, x / 10^(i+1)) < 2^240-1 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range 23, 10^24 :=
        Finset.sum_le_sum (fun _ _ => (Nat.div_le_self x _).trans h.le)
      _ < _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; decide
  have hr := fast39_fold (2^240) v 23 (by decide) hv
  rw [he, Nat.ModEq, Nat.mod_eq_of_lt hsum] at hr
  exact hr

private theorem fast39_final {x y : ℕ} (h : x < 10^24)
    (hy : y = ∑ i ∈ Finset.range 23, x / 10^(i+1)) :
    x - 9*y = (Nat.digits 10 x).sum := by
  have ht := prefix_floor39 24 x h
  rw [Finset.sum_range_succ', pow_zero, Nat.div_one,
    Finset.sum_range_succ _ 23, Nat.div_eq_of_lt h, add_zero, ← hy] at ht
  omega

/-- Multiply once by 23 fixed-point reciprocals, spaced 240 bits apart.
The mask keeps the 80 quotient bits of each block after the 160-bit shift.
Reduction modulo 2^240-1 adds the blocks. -/
theorem fast39_eq {x : ℕ} (h : x < 10^24) :
    x - 9*((((x * 0xc16d9a0095928a2775b710000000000000000000000000000000000000078e480405d7b9658a9926400000000000000000000000000000000000004b8ed0283a6d3df769fb7e10000000000000000000000000000000000002f394219248446baa23d2ec8000000000000000000000000000000000001d83c94fb6d2ac34a5663d3c8000000000000000000000000000000000012725dd1d243aba0e75fe645cd0000000000000000000000000000000000b877aa3236a4b44909befeb9fb000000000000000000000000000000000734aca5f6226f0ada6175f343cd00000000000000000000000000000000480ebe7b9d58566c87ce9b80a5fc00000000000000000000000000000002d09370d42573603d4e1213067bcf0000000000000000000000000000001c25c268497681c2650cb4be40d60e00000000000000000000000000000119799812dea11197f27f0f6e885c8c00000000000000000000000000000afebff0bcb24aafef78f69a51539d7500000000000000000000000000006df37f675ef6eadf5ab9a2072d44268e00000000000000000000000000044b82fa09b5a52cb98b405447c4a98188000000000000000000000000002af31dc4611873bf3f70834acdae9f0f5000000000000000000000000001ad7f29abcaf485787a6520ec08d236991a00000000000000000000000010c6f7a0b5ed8d36b4c7f34938583621fafd000000000000000000000000a7c5ac471b4784230fcf80dc33721d53cdde0000000000000000000000068db8bac710cb295e9e1b089a027525460aa700000000000000000000004189374bc6a7ef9db22d0e5604189374bc6a7f00000000000000000000028f5c28f5c28f5c28f5c28f5c28f5c28f5c28f600000000000000000000199999999999999999999999999999999999999a) >>> 160) &&& 0xffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff) % 1766847064778384329583297500742918515827483896875618958121606201292619775) = (Nat.digits 10 x).sum := by
  apply fast39_final h
  exact fast39_packed h 0xc16d9a0095928a2775b710000000000000000000000000000000000000078e480405d7b9658a9926400000000000000000000000000000000000004b8ed0283a6d3df769fb7e10000000000000000000000000000000000002f394219248446baa23d2ec8000000000000000000000000000000000001d83c94fb6d2ac34a5663d3c8000000000000000000000000000000000012725dd1d243aba0e75fe645cd0000000000000000000000000000000000b877aa3236a4b44909befeb9fb000000000000000000000000000000000734aca5f6226f0ada6175f343cd00000000000000000000000000000000480ebe7b9d58566c87ce9b80a5fc00000000000000000000000000000002d09370d42573603d4e1213067bcf0000000000000000000000000000001c25c268497681c2650cb4be40d60e00000000000000000000000000000119799812dea11197f27f0f6e885c8c00000000000000000000000000000afebff0bcb24aafef78f69a51539d7500000000000000000000000000006df37f675ef6eadf5ab9a2072d44268e00000000000000000000000000044b82fa09b5a52cb98b405447c4a98188000000000000000000000000002af31dc4611873bf3f70834acdae9f0f5000000000000000000000000001ad7f29abcaf485787a6520ec08d236991a00000000000000000000000010c6f7a0b5ed8d36b4c7f34938583621fafd000000000000000000000000a7c5ac471b4784230fcf80dc33721d53cdde0000000000000000000000068db8bac710cb295e9e1b089a027525460aa700000000000000000000004189374bc6a7ef9db22d0e5604189374bc6a7f00000000000000000000028f5c28f5c28f5c28f5c28f5c28f5c28f5c28f600000000000000000000199999999999999999999999999999999999999a 0xffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff (by decide +kernel) (by decide +kernel)

theorem sound39 {n k w : ℕ} (D j : ℕ) (hD : 0 < D) (hj : D ≤ j) (hw : w ≤ 10^24) (hk : k ∈ S n)
    (hk0 : 0 < k) (hlt : k < w) (ds : ℕ → ℕ)
    (hds : ∀ x, x < 10^24 → ds x = (Nat.digits 10 x).sum)
    (l : List ℕ) (hord : l.Pairwise (· < ·)) (s : Finset ℕ) (hs : ∀ p ∈ s, p ∈ l)
    (hsub : s ⊆ k.primeFactors) (b : ℕ) (hd : k = (b * ∏ p ∈ s, p)*j)
    (ps : List ℕ) (hp : ∀ p ∈ ps, p ∈ k.primeFactors) :
    let leaf := fun (v : ℕ) (qs : List ℕ) => (List.range ((w-1)/v - (D-1))).all (fun i =>
      let y := v*(i+D)
      Bool.not (qs.all (fun p => ds (y/p) == ds y)))
    let step := fun (p : ℕ) (next : ℕ → ℕ → List ℕ → Bool) (r v : ℕ) (qs : List ℕ) =>
      if r = 0 then leaf v qs
      else if w ≤ v*p^r*D then true
      else next (r-1) (v*p) (p::qs) && next r v qs
    l.foldr step (fun r v qs => if r = 0 then leaf v qs else true) s.card b ps = false := by
  intro leaf step
  have terminal (v : ℕ) (qs : List ℕ) (hdv : k = v*j)
      (hq : ∀ p ∈ qs, p ∈ k.primeFactors) : leaf v qs = false := by
    have hv : 0 < v := Nat.pos_of_mul_pos_right (hdv ▸ hk0 : 0 < v*j)
    have hm : k/v = j := by rw [hdv, Nat.mul_div_cancel_left _ hv]
    have hm' : k/v ≤ (w-1)/v := Nat.div_le_div_right (by omega)
    have hsize := hlt.trans_le hw
    have ht : (qs.all (fun p => ds (k/p) == ds k)) = true := by
      apply List.all_eq_true.mpr
      intro p h
      apply beq_iff_eq.mpr
      rw [hds _ ((Nat.div_le_self _ _).trans_lt hsize), hds k hsize]
      exact hk.2 p (hq p h)
    apply Bool.eq_false_iff.mpr
    intro hall
    have bad := List.all_eq_true.mp hall (j-D) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel hj, ← hdv, ht, Bool.not_true] at bad
    contradiction
  induction l generalizing s b ps with
  | nil =>
    have hempty := Finset.eq_empty_iff_forall_notMem.mpr
      (show ∀ p, p ∉ s from fun p h => List.not_mem_nil (hs p h))
    subst s
    simp only [Finset.prod_empty, mul_one] at hd
    exact terminal b ps hd hp
  | cons p l ih =>
    obtain ⟨hl, hord'⟩ := List.pairwise_cons.mp hord
    by_cases hz : s.card = 0
    · have h := Finset.card_eq_zero.mp hz
      subst s
      simp only [Finset.prod_empty, mul_one] at hd
      exact terminal b ps hd hp
    have hmin : p^s.card ≤ ∏ q ∈ s, q := by
      apply Finset.pow_card_le_prod
      intro q hq
      rcases List.mem_cons.mp (hs q hq) with rfl | hq'
      · exact le_rfl
      · exact (hl q hq').le
    have hbound := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left b hmin) hj) (hd ▸ hlt : (b * ∏ p ∈ s, p)*j < w)
    rw [List.foldr_cons]
    dsimp only [step]
    rw [if_neg hz, if_neg (not_le_of_gt hbound)]
    by_cases hps : p ∈ s
    · have htail : ∀ q ∈ s.erase p, q ∈ l := by
        intro q hq
        obtain ⟨hne, hq'⟩ := Finset.mem_erase.mp hq
        exact (List.mem_cons.mp (hs q hq')).resolve_left hne
      have hd' : k = ((b*p) * ∏ q ∈ s.erase p, q)*j := by
        rw [mul_assoc b p, Finset.mul_prod_erase s (fun q => q) hps]
        exact hd
      have hp' : ∀ q ∈ p :: ps, q ∈ k.primeFactors := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hsub hps
        · exact hp q hq'
      have hh := ih hord' (s.erase p) htail ((Finset.erase_subset _ _).trans hsub)
        (b*p) hd' (p::ps) hp'
      rw [Finset.card_erase_of_mem hps] at hh
      exact (Bool.and_eq_false_iff.mpr (.inl hh))
    · have htail : ∀ q ∈ s, q ∈ l := by
        intro q hq
        exact (List.mem_cons.mp (hs q hq)).resolve_left (fun h => hps (h ▸ hq))
      exact Bool.and_eq_false_iff.mpr (.inr (ih hord' s htail hsub b hd ps hp))

theorem certified39 {n k w j : ℕ} (D : ℕ) (hD : 0 < D) (hj : D ≤ j)
    (hw : w ≤ 10^24) (hk : k ∈ S n) (hk0 : 0 < k) (hlt : k < w)
    (s : Finset ℕ) (hc : s.card = n-1) (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p)
    (hd : k = (27 * ∏ p ∈ s, p)*j) (h3 : 3 ∈ k.primeFactors)
    (hsub : s ⊆ k.primeFactors) (q : ℕ) (hq : q ∉ s)
    (t : Finset ℕ) (u B : ℕ) (l : List ℕ)
    (cap : 0 < u ∧ t.card = n-2 ∧ (∀ p ∈ t, p ≤ u) ∧
      (∀ i : Fin u, i.val.Prime → 5 ≤ i.val → i.val ≠ q → i.val ∈ t) ∧
      (w-1)/D + 1 ≤ 27 * (B * ∏ p ∈ t, p))
    (pool : l.Pairwise (· < ·) ∧
      ∀ i : Fin B, i.val.Prime → 5 ≤ i.val → i.val ≠ q → i.val ∈ l)
    (ds : ℕ → ℕ) (hds : ∀ x, x < 10^24 → ds x = (Nat.digits 10 x).sum)
    (checked : 
    let leaf := fun (v : ℕ) (qs : List ℕ) => (List.range ((w-1)/v - (D-1))).all (fun i =>
      let y := v*(i+D)
      Bool.not (qs.all (fun p => ds (y/p) == ds y)))
    let step := fun (p : ℕ) (next : ℕ → ℕ → List ℕ → Bool) (r v : ℕ) (qs : List ℕ) =>
      if r = 0 then leaf v qs
      else if w ≤ v*p^r*D then true
      else next (r-1) (v*p) (p::qs) && next r v qs
    l.foldr step (fun r v qs => if r = 0 then leaf v qs else true) (n-1) 27 [3] = true) : False := by
  have hp : 0 < 27 * ∏ p ∈ s, p := Nat.pos_of_mul_pos_right (hd ▸ hk0)
  have hc' : (27 * ∏ p ∈ s, p) < (w-1)/D + 1 := by
    apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le hD]
    exact (Nat.mul_le_mul_left _ hj).trans (by rw [← hd]; omega)
  have hb := support_cap hc hs (dvd_refl _) hp hc' t u B q hq cap
  have hl (p : ℕ) (h : p ∈ s) : p ∈ l :=
    pool.2 ⟨p,hb p h⟩ (hs p h).1 (hs p h).2 (fun e => hq (e ▸ h))
  have bad := sound39 D j hD hj hw hk hk0 hlt ds hds l pool.1 s hl hsub 27 hd [3]
    (by simpa using h3)
  dsimp only at bad checked
  rw [hc] at bad
  exact Bool.noConfusion (checked.symm.trans bad)
-- 1 chunks, 682 cases, 682 largest
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem finite13 :
    let ds := fun x : ℕ => x - 9*((((x * 0xc16d9a0095928a2775b710000000000000000000000000000000000000078e480405d7b9658a9926400000000000000000000000000000000000004b8ed0283a6d3df769fb7e10000000000000000000000000000000000002f394219248446baa23d2ec8000000000000000000000000000000000001d83c94fb6d2ac34a5663d3c8000000000000000000000000000000000012725dd1d243aba0e75fe645cd0000000000000000000000000000000000b877aa3236a4b44909befeb9fb000000000000000000000000000000000734aca5f6226f0ada6175f343cd00000000000000000000000000000000480ebe7b9d58566c87ce9b80a5fc00000000000000000000000000000002d09370d42573603d4e1213067bcf0000000000000000000000000000001c25c268497681c2650cb4be40d60e00000000000000000000000000000119799812dea11197f27f0f6e885c8c00000000000000000000000000000afebff0bcb24aafef78f69a51539d7500000000000000000000000000006df37f675ef6eadf5ab9a2072d44268e00000000000000000000000000044b82fa09b5a52cb98b405447c4a98188000000000000000000000000002af31dc4611873bf3f70834acdae9f0f5000000000000000000000000001ad7f29abcaf485787a6520ec08d236991a00000000000000000000000010c6f7a0b5ed8d36b4c7f34938583621fafd000000000000000000000000a7c5ac471b4784230fcf80dc33721d53cdde0000000000000000000000068db8bac710cb295e9e1b089a027525460aa700000000000000000000004189374bc6a7ef9db22d0e5604189374bc6a7f00000000000000000000028f5c28f5c28f5c28f5c28f5c28f5c28f5c28f600000000000000000000199999999999999999999999999999999999999a) >>> 160) &&& 0xffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff) % 1766847064778384329583297500742918515827483896875618958121606201292619775)
    let l : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]
    let w : ℕ := 231801840681981570
    let D : ℕ := 1
    let leaf := fun (v : ℕ) (qs : List ℕ) => (List.range ((w-1)/v - (D-1))).all (fun i =>
      let y := v*(i+D)
      Bool.not (qs.all (fun p => ds (y/p) == ds y)))
    let step := fun (p : ℕ) (next : ℕ → ℕ → List ℕ → Bool) (r v : ℕ) (qs : List ℕ) =>
      if r = 0 then leaf v qs
      else if w ≤ v*p^r*D then true
      else next (r-1) (v*p) (p::qs) && next r v qs
    l.foldr step (fun r v qs => if r = 0 then leaf v qs else true) 12 27 [3] = true := by
  intro ds l w D leaf step
  exact (by decide +kernel)
-- 25 chunks, 345020 cases, 25951 largest
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem finite14 :
    let ds := fun x : ℕ => x - 9*((((x * 0xc16d9a0095928a2775b710000000000000000000000000000000000000078e480405d7b9658a9926400000000000000000000000000000000000004b8ed0283a6d3df769fb7e10000000000000000000000000000000000002f394219248446baa23d2ec8000000000000000000000000000000000001d83c94fb6d2ac34a5663d3c8000000000000000000000000000000000012725dd1d243aba0e75fe645cd0000000000000000000000000000000000b877aa3236a4b44909befeb9fb000000000000000000000000000000000734aca5f6226f0ada6175f343cd00000000000000000000000000000000480ebe7b9d58566c87ce9b80a5fc00000000000000000000000000000002d09370d42573603d4e1213067bcf0000000000000000000000000000001c25c268497681c2650cb4be40d60e00000000000000000000000000000119799812dea11197f27f0f6e885c8c00000000000000000000000000000afebff0bcb24aafef78f69a51539d7500000000000000000000000000006df37f675ef6eadf5ab9a2072d44268e00000000000000000000000000044b82fa09b5a52cb98b405447c4a98188000000000000000000000000002af31dc4611873bf3f70834acdae9f0f5000000000000000000000000001ad7f29abcaf485787a6520ec08d236991a00000000000000000000000010c6f7a0b5ed8d36b4c7f34938583621fafd000000000000000000000000a7c5ac471b4784230fcf80dc33721d53cdde0000000000000000000000068db8bac710cb295e9e1b089a027525460aa700000000000000000000004189374bc6a7ef9db22d0e5604189374bc6a7f00000000000000000000028f5c28f5c28f5c28f5c28f5c28f5c28f5c28f600000000000000000000199999999999999999999999999999999999999a) >>> 160) &&& 0xffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff) % 1766847064778384329583297500742918515827483896875618958121606201292619775)
    let l : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493]
    let w : ℕ := 88014241587160398510
    let D : ℕ := 1
    let leaf := fun (v : ℕ) (qs : List ℕ) => (List.range ((w-1)/v - (D-1))).all (fun i =>
      let y := v*(i+D)
      Bool.not (qs.all (fun p => ds (y/p) == ds y)))
    let step := fun (p : ℕ) (next : ℕ → ℕ → List ℕ → Bool) (r v : ℕ) (qs : List ℕ) =>
      if r = 0 then leaf v qs
      else if w ≤ v*p^r*D then true
      else next (r-1) (v*p) (p::qs) && next r v qs
    l.foldr step (fun r v qs => if r = 0 then leaf v qs else true) 13 27 [3] = true := by
  intro ds l w D leaf step
  exact (by rw [List.foldr_cons]; dsimp only [step]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩)⟩)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩)⟩)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩)
-- 42 chunks, 580094 cases, 25945 largest
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem finite15 :
    let ds := fun x : ℕ => x - 9*((((x * 0xc16d9a0095928a2775b710000000000000000000000000000000000000078e480405d7b9658a9926400000000000000000000000000000000000004b8ed0283a6d3df769fb7e10000000000000000000000000000000000002f394219248446baa23d2ec8000000000000000000000000000000000001d83c94fb6d2ac34a5663d3c8000000000000000000000000000000000012725dd1d243aba0e75fe645cd0000000000000000000000000000000000b877aa3236a4b44909befeb9fb000000000000000000000000000000000734aca5f6226f0ada6175f343cd00000000000000000000000000000000480ebe7b9d58566c87ce9b80a5fc00000000000000000000000000000002d09370d42573603d4e1213067bcf0000000000000000000000000000001c25c268497681c2650cb4be40d60e00000000000000000000000000000119799812dea11197f27f0f6e885c8c00000000000000000000000000000afebff0bcb24aafef78f69a51539d7500000000000000000000000000006df37f675ef6eadf5ab9a2072d44268e00000000000000000000000000044b82fa09b5a52cb98b405447c4a98188000000000000000000000000002af31dc4611873bf3f70834acdae9f0f5000000000000000000000000001ad7f29abcaf485787a6520ec08d236991a00000000000000000000000010c6f7a0b5ed8d36b4c7f34938583621fafd000000000000000000000000a7c5ac471b4784230fcf80dc33721d53cdde0000000000000000000000068db8bac710cb295e9e1b089a027525460aa700000000000000000000004189374bc6a7ef9db22d0e5604189374bc6a7f00000000000000000000028f5c28f5c28f5c28f5c28f5c28f5c28f5c28f600000000000000000000199999999999999999999999999999999999999a) >>> 160) &&& 0xffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff) % 1766847064778384329583297500742918515827483896875618958121606201292619775)
    let l : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669]
    let w : ℕ := 4667279105132147584080
    let D : ℕ := 1
    let leaf := fun (v : ℕ) (qs : List ℕ) => (List.range ((w-1)/v - (D-1))).all (fun i =>
      let y := v*(i+D)
      Bool.not (qs.all (fun p => ds (y/p) == ds y)))
    let step := fun (p : ℕ) (next : ℕ → ℕ → List ℕ → Bool) (r v : ℕ) (qs : List ℕ) =>
      if r = 0 then leaf v qs
      else if w ≤ v*p^r*D then true
      else next (r-1) (v*p) (p::qs) && next r v qs
    l.foldr step (fun r v qs => if r = 0 then leaf v qs else true) 14 27 [3] = true := by
  intro ds l w D leaf step
  exact (by rw [List.foldr_cons]; dsimp only [step]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩)⟩)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩)⟩)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩)⟩)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩)⟩),
      (by decide +kernel)⟩)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩)⟩),
      (by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by rw [List.foldr_cons]; rw [if_neg (by decide), if_neg (by decide)]; exact Bool.and_eq_true_iff.mpr ⟨(by decide +kernel),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩),
      (by decide +kernel)⟩)
-- 1 chunks, 1371 cases, 1371 largest
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem finite16 :
    let ds := fun x : ℕ => x - 9*((((x * 0xc16d9a0095928a2775b710000000000000000000000000000000000000078e480405d7b9658a9926400000000000000000000000000000000000004b8ed0283a6d3df769fb7e10000000000000000000000000000000000002f394219248446baa23d2ec8000000000000000000000000000000000001d83c94fb6d2ac34a5663d3c8000000000000000000000000000000000012725dd1d243aba0e75fe645cd0000000000000000000000000000000000b877aa3236a4b44909befeb9fb000000000000000000000000000000000734aca5f6226f0ada6175f343cd00000000000000000000000000000000480ebe7b9d58566c87ce9b80a5fc00000000000000000000000000000002d09370d42573603d4e1213067bcf0000000000000000000000000000001c25c268497681c2650cb4be40d60e00000000000000000000000000000119799812dea11197f27f0f6e885c8c00000000000000000000000000000afebff0bcb24aafef78f69a51539d7500000000000000000000000000006df37f675ef6eadf5ab9a2072d44268e00000000000000000000000000044b82fa09b5a52cb98b405447c4a98188000000000000000000000000002af31dc4611873bf3f70834acdae9f0f5000000000000000000000000001ad7f29abcaf485787a6520ec08d236991a00000000000000000000000010c6f7a0b5ed8d36b4c7f34938583621fafd000000000000000000000000a7c5ac471b4784230fcf80dc33721d53cdde0000000000000000000000068db8bac710cb295e9e1b089a027525460aa700000000000000000000004189374bc6a7ef9db22d0e5604189374bc6a7f00000000000000000000028f5c28f5c28f5c28f5c28f5c28f5c28f5c28f600000000000000000000199999999999999999999999999999999999999a) >>> 160) &&& 0xffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff) % 1766847064778384329583297500742918515827483896875618958121606201292619775)
    let l : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]
    let w : ℕ := 31588615984202305258230
    let D : ℕ := 1
    let leaf := fun (v : ℕ) (qs : List ℕ) => (List.range ((w-1)/v - (D-1))).all (fun i =>
      let y := v*(i+D)
      Bool.not (qs.all (fun p => ds (y/p) == ds y)))
    let step := fun (p : ℕ) (next : ℕ → ℕ → List ℕ → Bool) (r v : ℕ) (qs : List ℕ) =>
      if r = 0 then leaf v qs
      else if w ≤ v*p^r*D then true
      else next (r-1) (v*p) (p::qs) && next r v qs
    l.foldr step (fun r v qs => if r = 0 then leaf v qs else true) 15 27 [3] = true := by
  intro ds l w D leaf step
  exact (by decide +kernel)

/- Only coverage of primes is required. The sieve need not prove
primality of each retained entry. -/
private theorem trial_divisors39 (l : List ℕ) (B : ℕ)
    (test : (l == (List.range B).filter (fun p => decide (5 ≤ p) &&
      [2,3,5,7,11,13,17,19,23,29,31,37,41].all
        (fun (q : ℕ) => p == q || p % q != 0))) = true) :
    l.Pairwise (· < ·) ∧ ∀ i : Fin B, i.val.Prime → 5 ≤ i.val → i.val ≠ 0 → i.val ∈ l := by
  rw [eq_of_beq test]
  refine ⟨List.pairwise_lt_range.filter _, ?_⟩
  intro p hp h5 _
  refine List.mem_filter.mpr ⟨List.mem_range.mpr p.isLt,
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true h5,List.all_eq_true.mpr ?_⟩⟩
  intro q hq
  have hn : q ≠ 1 := by
    intro e
    subst q
    simp at hq
  apply Bool.or_eq_true_iff.mpr
  by_cases h : q ∣ p.val
  · exact Or.inl (beq_iff_eq.mpr (((Nat.dvd_prime hp).mp h).resolve_left hn).symm)
  · exact Or.inr (bne_iff_ne.mpr (fun he => h (Nat.dvd_of_mod_eq_zero he)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem candidate13 {k : ℕ} (hk : k ∈ S 13) (ho : Odd k) :
    231801840681981570 < k := by
  have hk0 := Nat.pos_of_ne_zero (show k ≠ 0 from fun e => by subst k; simp at ho)
  rcases lt_or_ge 231801840681981570 k with h|h
  · exact h
  have hl : k < 231801840681981570 := by rw [Nat.odd_iff] at ho; omega
  have h3 : 3 ∣ k := by
    by_contra h3
    have := no_three_factorial (by decide) hk ho h3
    exact (by decide : ¬18^13 * Nat.factorial 13 < 231801840681981570) (this.trans hl)
  obtain ⟨s,hc,hs,⟨j,hj⟩,h3',hsub,_⟩ := odd_support39 (by decide) hk ho h3
  have h0 : 0 ∉ s := fun h => (by decide : ¬5 ≤ 0) (hs 0 h).2
  have hpos : 1 ≤ j := Nat.pos_of_mul_pos_left (hj ▸ hk0)
  let ds := fun x : ℕ => x - 9*((((x * 0xc16d9a0095928a2775b710000000000000000000000000000000000000078e480405d7b9658a9926400000000000000000000000000000000000004b8ed0283a6d3df769fb7e10000000000000000000000000000000000002f394219248446baa23d2ec8000000000000000000000000000000000001d83c94fb6d2ac34a5663d3c8000000000000000000000000000000000012725dd1d243aba0e75fe645cd0000000000000000000000000000000000b877aa3236a4b44909befeb9fb000000000000000000000000000000000734aca5f6226f0ada6175f343cd00000000000000000000000000000000480ebe7b9d58566c87ce9b80a5fc00000000000000000000000000000002d09370d42573603d4e1213067bcf0000000000000000000000000000001c25c268497681c2650cb4be40d60e00000000000000000000000000000119799812dea11197f27f0f6e885c8c00000000000000000000000000000afebff0bcb24aafef78f69a51539d7500000000000000000000000000006df37f675ef6eadf5ab9a2072d44268e00000000000000000000000000044b82fa09b5a52cb98b405447c4a98188000000000000000000000000002af31dc4611873bf3f70834acdae9f0f5000000000000000000000000001ad7f29abcaf485787a6520ec08d236991a00000000000000000000000010c6f7a0b5ed8d36b4c7f34938583621fafd000000000000000000000000a7c5ac471b4784230fcf80dc33721d53cdde0000000000000000000000068db8bac710cb295e9e1b089a027525460aa700000000000000000000004189374bc6a7ef9db22d0e5604189374bc6a7f00000000000000000000028f5c28f5c28f5c28f5c28f5c28f5c28f5c28f600000000000000000000199999999999999999999999999999999999999a) >>> 160) &&& 0xffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff) % 1766847064778384329583297500742918515827483896875618958121606201292619775)
  let pool : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]
  exact (certified39 1 (by decide) hpos (by decide) hk hk0 hl s hc hs hj h3' hsub
    0 h0 {5,7,11,13,17,19,23,29,31,37,41} 41 170 pool (by decide +kernel) (trial_divisors39 pool 170 (by decide +kernel))
    ds (fun x hx => fast39_eq hx) finite13).elim

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem candidate14 {k : ℕ} (hk : k ∈ S 14) (ho : Odd k) :
    88014241587160398510 < k := by
  have hk0 := Nat.pos_of_ne_zero (show k ≠ 0 from fun e => by subst k; simp at ho)
  rcases lt_or_ge 88014241587160398510 k with h|h
  · exact h
  have hl : k < 88014241587160398510 := by rw [Nat.odd_iff] at ho; omega
  have h3 : 3 ∣ k := by
    by_contra h3
    have := no_three_factorial (by decide) hk ho h3
    exact (by decide : ¬18^14 * Nat.factorial 14 < 88014241587160398510) (this.trans hl)
  obtain ⟨s,hc,hs,⟨j,hj⟩,h3',hsub,_⟩ := odd_support39 (by decide) hk ho h3
  have h0 : 0 ∉ s := fun h => (by decide : ¬5 ≤ 0) (hs 0 h).2
  have hpos : 1 ≤ j := Nat.pos_of_mul_pos_left (hj ▸ hk0)
  let ds := fun x : ℕ => x - 9*((((x * 0xc16d9a0095928a2775b710000000000000000000000000000000000000078e480405d7b9658a9926400000000000000000000000000000000000004b8ed0283a6d3df769fb7e10000000000000000000000000000000000002f394219248446baa23d2ec8000000000000000000000000000000000001d83c94fb6d2ac34a5663d3c8000000000000000000000000000000000012725dd1d243aba0e75fe645cd0000000000000000000000000000000000b877aa3236a4b44909befeb9fb000000000000000000000000000000000734aca5f6226f0ada6175f343cd00000000000000000000000000000000480ebe7b9d58566c87ce9b80a5fc00000000000000000000000000000002d09370d42573603d4e1213067bcf0000000000000000000000000000001c25c268497681c2650cb4be40d60e00000000000000000000000000000119799812dea11197f27f0f6e885c8c00000000000000000000000000000afebff0bcb24aafef78f69a51539d7500000000000000000000000000006df37f675ef6eadf5ab9a2072d44268e00000000000000000000000000044b82fa09b5a52cb98b405447c4a98188000000000000000000000000002af31dc4611873bf3f70834acdae9f0f5000000000000000000000000001ad7f29abcaf485787a6520ec08d236991a00000000000000000000000010c6f7a0b5ed8d36b4c7f34938583621fafd000000000000000000000000a7c5ac471b4784230fcf80dc33721d53cdde0000000000000000000000068db8bac710cb295e9e1b089a027525460aa700000000000000000000004189374bc6a7ef9db22d0e5604189374bc6a7f00000000000000000000028f5c28f5c28f5c28f5c28f5c28f5c28f5c28f600000000000000000000199999999999999999999999999999999999999a) >>> 160) &&& 0xffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff) % 1766847064778384329583297500742918515827483896875618958121606201292619775)
  let pool : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493]
  exact (certified39 1 (by decide) hpos (by decide) hk hk0 hl s hc hs hj h3' hsub
    0 h0 {5,7,11,13,17,19,23,29,31,37,41,43} 43 1495 pool (by decide +kernel) (trial_divisors39 pool 1495 (by decide +kernel))
    ds (fun x hx => fast39_eq hx) finite14).elim

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem candidate15 {k : ℕ} (hk : k ∈ S 15) (ho : Odd k) :
    4667279105132147584080 < k := by
  have hk0 := Nat.pos_of_ne_zero (show k ≠ 0 from fun e => by subst k; simp at ho)
  rcases lt_or_ge 4667279105132147584080 k with h|h
  · exact h
  have hl : k < 4667279105132147584080 := by rw [Nat.odd_iff] at ho; omega
  have h3 : 3 ∣ k := by
    by_contra h3
    have := no_three_factorial (by decide) hk ho h3
    exact (by decide : ¬18^15 * Nat.factorial 15 < 4667279105132147584080) (this.trans hl)
  obtain ⟨s,hc,hs,⟨j,hj⟩,h3',hsub,_⟩ := odd_support39 (by decide) hk ho h3
  have h0 : 0 ∉ s := fun h => (by decide : ¬5 ≤ 0) (hs 0 h).2
  have hpos : 1 ≤ j := Nat.pos_of_mul_pos_left (hj ▸ hk0)
  let ds := fun x : ℕ => x - 9*((((x * 0xc16d9a0095928a2775b710000000000000000000000000000000000000078e480405d7b9658a9926400000000000000000000000000000000000004b8ed0283a6d3df769fb7e10000000000000000000000000000000000002f394219248446baa23d2ec8000000000000000000000000000000000001d83c94fb6d2ac34a5663d3c8000000000000000000000000000000000012725dd1d243aba0e75fe645cd0000000000000000000000000000000000b877aa3236a4b44909befeb9fb000000000000000000000000000000000734aca5f6226f0ada6175f343cd00000000000000000000000000000000480ebe7b9d58566c87ce9b80a5fc00000000000000000000000000000002d09370d42573603d4e1213067bcf0000000000000000000000000000001c25c268497681c2650cb4be40d60e00000000000000000000000000000119799812dea11197f27f0f6e885c8c00000000000000000000000000000afebff0bcb24aafef78f69a51539d7500000000000000000000000000006df37f675ef6eadf5ab9a2072d44268e00000000000000000000000000044b82fa09b5a52cb98b405447c4a98188000000000000000000000000002af31dc4611873bf3f70834acdae9f0f5000000000000000000000000001ad7f29abcaf485787a6520ec08d236991a00000000000000000000000010c6f7a0b5ed8d36b4c7f34938583621fafd000000000000000000000000a7c5ac471b4784230fcf80dc33721d53cdde0000000000000000000000068db8bac710cb295e9e1b089a027525460aa700000000000000000000004189374bc6a7ef9db22d0e5604189374bc6a7f00000000000000000000028f5c28f5c28f5c28f5c28f5c28f5c28f5c28f600000000000000000000199999999999999999999999999999999999999a) >>> 160) &&& 0xffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff) % 1766847064778384329583297500742918515827483896875618958121606201292619775)
  let pool : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669]
  exact (certified39 1 (by decide) hpos (by decide) hk hk0 hl s hc hs hj h3' hsub
    0 h0 {5,7,11,13,17,19,23,29,31,37,41,43,47} 47 1687 pool (by decide +kernel) (trial_divisors39 pool 1687 (by decide +kernel))
    ds (fun x hx => fast39_eq hx) finite15).elim

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem candidate16 {k : ℕ} (hk : k ∈ S 16) (ho : Odd k) :
    31588615984202305258230 < k := by
  have hk0 := Nat.pos_of_ne_zero (show k ≠ 0 from fun e => by subst k; simp at ho)
  rcases lt_or_ge 31588615984202305258230 k with h|h
  · exact h
  have hl : k < 31588615984202305258230 := by rw [Nat.odd_iff] at ho; omega
  have h3 : 3 ∣ k := by
    by_contra h3
    have := no_three_factorial (by decide) hk ho h3
    exact (by decide : ¬18^16 * Nat.factorial 16 < 31588615984202305258230) (this.trans hl)
  obtain ⟨s,hc,hs,⟨j,hj⟩,h3',hsub,_⟩ := odd_support39 (by decide) hk ho h3
  have h0 : 0 ∉ s := fun h => (by decide : ¬5 ≤ 0) (hs 0 h).2
  have hpos : 1 ≤ j := Nat.pos_of_mul_pos_left (hj ▸ hk0)
  let ds := fun x : ℕ => x - 9*((((x * 0xc16d9a0095928a2775b710000000000000000000000000000000000000078e480405d7b9658a9926400000000000000000000000000000000000004b8ed0283a6d3df769fb7e10000000000000000000000000000000000002f394219248446baa23d2ec8000000000000000000000000000000000001d83c94fb6d2ac34a5663d3c8000000000000000000000000000000000012725dd1d243aba0e75fe645cd0000000000000000000000000000000000b877aa3236a4b44909befeb9fb000000000000000000000000000000000734aca5f6226f0ada6175f343cd00000000000000000000000000000000480ebe7b9d58566c87ce9b80a5fc00000000000000000000000000000002d09370d42573603d4e1213067bcf0000000000000000000000000000001c25c268497681c2650cb4be40d60e00000000000000000000000000000119799812dea11197f27f0f6e885c8c00000000000000000000000000000afebff0bcb24aafef78f69a51539d7500000000000000000000000000006df37f675ef6eadf5ab9a2072d44268e00000000000000000000000000044b82fa09b5a52cb98b405447c4a98188000000000000000000000000002af31dc4611873bf3f70834acdae9f0f5000000000000000000000000001ad7f29abcaf485787a6520ec08d236991a00000000000000000000000010c6f7a0b5ed8d36b4c7f34938583621fafd000000000000000000000000a7c5ac471b4784230fcf80dc33721d53cdde0000000000000000000000068db8bac710cb295e9e1b089a027525460aa700000000000000000000004189374bc6a7ef9db22d0e5604189374bc6a7f00000000000000000000028f5c28f5c28f5c28f5c28f5c28f5c28f5c28f600000000000000000000199999999999999999999999999999999999999a) >>> 160) &&& 0xffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffff) % 1766847064778384329583297500742918515827483896875618958121606201292619775)
  let pool : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]
  exact (certified39 1 (by decide) hpos (by decide) hk hk0 hl s hc hs hj h3' hsub
    0 h0 {5,7,11,13,17,19,23,29,31,37,41,43,47,53} 53 216 pool (by decide +kernel) (trial_divisors39 pool 216 (by decide +kernel))
    ds (fun x hx => fast39_eq hx) finite16).elim

theorem through16 {n k : ℕ} (hn : 13 ≤ n) (hu : n ≤ 16) (hk : k ∈ S n) (ho : Odd k) :
    ∃ t ∈ S n, t < k := by
  interval_cases n
  · exact ⟨_, witness13, candidate13 hk ho⟩
  · exact ⟨_, witness14, candidate14 hk ho⟩
  · exact ⟨_, witness15, candidate15 hk ho⟩
  · exact ⟨_, witness16, candidate16 hk ho⟩
theorem main : H1 → H2 → OMA.R_oeis_a306761_R1_H1_R2.H2 := by
  intro hfree hthree n k hn hk ho
  by_cases hu : n ≤ 16
  · exact through16 hn hu hk ho
  have hpre (p : ℕ) (hp : p ∈ k.primeFactors) :=
    (prefix_sum39 p k (Nat.pos_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)).mp (hk.2 p hp)
  by_cases h3 : 3 ∣ k
  · obtain ⟨s,_,_,hd,_⟩ := odd_support39 (by omega) hk ho h3
    have h27 := dvd_trans (dvd_mul_right 27 _) hd
    refine hthree n k (by omega) ho hk.1 h27 ?_ hpre
    intro h5
    have hk0 : k ≠ 0 := by intro e; subst k; simp at ho
    exact five39 k h5 (hk.2 5 ((show Nat.Prime 5 by decide).mem_primeFactors h5 hk0))
  · exact hfree n k (by omega) ho hk.1 (no_three (by omega) hk ho h3).1
      (no_three_factorial (by omega) hk ho h3) hpre

end OMA.R_oeis_a306761_R1_H1_R2_H2_R1

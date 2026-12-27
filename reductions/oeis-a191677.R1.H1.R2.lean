import OMAReductions.R_oeis_a191677_R1

/-!
Reduction oeis-a191677.R1.H1.R2 of step oeis-a191677.R1.H1 (Giuga's conjecture for 3 ∣ n).
Proved here (pure Lean/Mathlib, axioms within [propext, Classical.choice, Quot.sound]):
* Every odd composite multiple of 3 satisfying both Giuga conditions
  `(p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)` for all primes p ∣ n is squarefree and satisfies n % 9 = 3.
* No prime factor p satisfies p ≡ 1 (mod 3) (else 3 ∣ p - 1 ∣ n - 1 contradicts 3 ∣ n), so every
  prime factor p ≠ 3 satisfies p ≡ 5 (mod 6).
* Since n / 3 ≡ 1 (mod 3) and each other prime factor is ≡ 2 (mod 3), the number of distinct
  prime factors `n.primeFactors.card` is odd.
* The Giuga sum congruence `n ∣ (∑ p ∈ n.primeFactors, n / p) - 1` holds, forcing
  `1 < ∑ p ∈ n.primeFactors, (1 : ℚ) / p`.
* Splits by whether 5 ∣ n, applying the exact reciprocal-sum comparison against all eligible
  primes ≤ 1000 (using `M = 100000` integer upper bounds):
  - H1 (5 ∣ n): also n % 25 = 5, every p ∉ {3, 5} satisfies p % 30 ∈ {17, 23, 29}, and ω(n) ≥ 67.
  - H2 (¬ 5 ∣ n): every p ≠ 3 satisfies p ≥ 11 and p % 6 = 5, and ω(n) ≥ 87.
-/

namespace OMA.R_oeis_a191677_R1_H1_R2

private abbrev isGiugaCarmichael (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

private def sievePrime (x : ℕ) : Bool :=
  x > 1 && [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].all (fun d => d == x || x % d != 0)

private lemma sievePrime_of_prime {x : ℕ} (hx : x.Prime) : sievePrime x = true := by
  unfold sievePrime
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  refine ⟨hx.one_lt, fun d hd => ?_⟩
  by_cases hdx : d = x
  · exact Or.inl hdx
  · right
    intro hmod
    have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero hmod
    have hge2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    rcases hx.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private def primesA : List ℕ :=
  [17, 23, 29, 47, 53, 59, 83, 89, 107, 113, 137, 149, 167, 173, 179, 197, 227, 233, 239, 257, 263, 269, 293, 317, 347, 353, 359, 383, 389, 419, 443, 449, 467, 479, 503, 509, 557, 563, 569, 587, 593, 599, 617, 647, 653, 659, 677, 683, 719, 743, 773, 797, 809, 827, 839, 857, 863, 887, 929, 947, 953, 977, 983]

private def primesB : List ℕ :=
  [11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599, 617, 641, 647, 653, 659, 677, 683, 701, 719, 743, 761, 773, 797, 809, 821, 827, 839, 857, 863, 881, 887, 911, 929, 941, 947, 953, 971, 977, 983]

private def checkBin (P : ℕ → Bool) (L : List ℕ) : ℕ → ℕ → Bool
  | 0, a => !P a || L.contains a
  | d + 1, a => checkBin P L d a && checkBin P L d (a + 2 ^ d)

private lemma checkBin_sound (P : ℕ → Bool) (L : List ℕ) :
    ∀ d a, checkBin P L d a = true → ∀ x, a ≤ x → x < a + 2 ^ d → P x = true → x ∈ L := by
  intro d
  induction d with
  | zero =>
    intro a h x hlo hhi hpx
    have hxa : x = a := by omega
    subst hxa
    simp only [checkBin, hpx, Bool.not_true, Bool.false_or, List.contains_eq_mem,
      decide_eq_true_eq] at h
    exact h
  | succ d ih =>
    intro a h x hlo hhi hpx
    simp only [checkBin, Bool.and_eq_true] at h
    by_cases hmid : x < a + 2 ^ d
    · exact ih a h.1 x hlo hmid hpx
    · exact ih (a + 2 ^ d) h.2 x (by omega) (by rw [Nat.pow_succ] at hhi; omega) hpx

private def predA (x : ℕ) : Bool :=
  decide (x ≤ 1000) && sievePrime x && (x % 30 == 17 || x % 30 == 23 || x % 30 == 29)

private def predB (x : ℕ) : Bool :=
  decide (x ≤ 1000) && sievePrime x && (decide (11 ≤ x) && (x % 6 == 5))

private lemma checkBinA : checkBin predA primesA 10 0 = true := by decide
private lemma checkBinB : checkBin predB primesB 10 0 = true := by decide

private lemma primesA_mem_of_prime_le {p : ℕ} (hp : p.Prime) (hle : p ≤ 1000)
    (hmod : p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) : p ∈ primesA := by
  have hpx : predA p = true := by
    simp [predA, hle, sievePrime_of_prime hp]
    tauto
  exact checkBin_sound predA primesA 10 0 checkBinA p (Nat.zero_le p) (by omega) hpx

private lemma primesB_mem_of_prime_le {p : ℕ} (hp : p.Prime) (hle : p ≤ 1000)
    (hge : 11 ≤ p) (hmod : p % 6 = 5) : p ∈ primesB := by
  have hpx : predB p = true := by
    simp [predB, hle, hge, hmod, sievePrime_of_prime hp]
  exact checkBin_sound predB primesB 10 0 checkBinB p (Nat.zero_le p) (by omega) hpx

private lemma primesA_le : ∀ q ∈ primesA, 1 ≤ q ∧ q ≤ 1000 := by decide
private lemma primesB_le : ∀ q ∈ primesB, 1 ≤ q ∧ q ≤ 1000 := by decide
private lemma primesA_nodup : primesA.Nodup := by decide
private lemma primesB_nodup : primesB.Nodup := by decide

private lemma sum_inv_le_of_cover {S L : Finset ℕ} {B : ℕ}
    (hB : 0 < B)
    (hcover : ∀ p ∈ S, p ≤ B → p ∈ L)
    (hLle : ∀ q ∈ L, 1 ≤ q ∧ q ≤ B)
    (hcard : S.card ≤ L.card) :
    ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ≤ ∑ q ∈ L, (1 : ℚ) / (q : ℚ) := by
  classical
  have hU_gt : ∀ p ∈ S \ L, B < p := by
    intro p hp
    simp only [Finset.mem_sdiff] at hp
    by_contra hle
    exact hp.2 (hcover p hp.1 (by omega))
  have hcard_UV : (S \ L).card ≤ (L \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S L
    have h2 := Finset.card_sdiff_add_card_inter L S
    rw [Finset.inter_comm] at h2
    omega
  have hsum_U : ∑ p ∈ S \ L, (1 : ℚ) / (p : ℚ) ≤ ((S \ L).card : ℚ) * ((1 : ℚ) / (B : ℚ)) := by
    calc ∑ p ∈ S \ L, (1 : ℚ) / (p : ℚ)
        ≤ ∑ _p ∈ S \ L, (1 : ℚ) / (B : ℚ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hgt : B < p := hU_gt p hp
          have hB' : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
          have hle' : (B : ℚ) ≤ (p : ℚ) := by exact_mod_cast hgt.le
          exact one_div_le_one_div_of_le hB' hle'
      _ = ((S \ L).card : ℚ) * ((1 : ℚ) / (B : ℚ)) := by simp
  have hsum_V : ((L \ S).card : ℚ) * ((1 : ℚ) / (B : ℚ)) ≤ ∑ q ∈ L \ S, (1 : ℚ) / (q : ℚ) := by
    calc ((L \ S).card : ℚ) * ((1 : ℚ) / (B : ℚ))
        = ∑ _q ∈ L \ S, (1 : ℚ) / (B : ℚ) := by simp
      _ ≤ ∑ q ∈ L \ S, (1 : ℚ) / (q : ℚ) := by
          apply Finset.sum_le_sum
          intro q hq
          have hmem := (Finset.mem_sdiff.1 hq).1
          obtain ⟨hq1, hqB⟩ := hLle q hmem
          have hq' : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
          have hle' : (q : ℚ) ≤ (B : ℚ) := by exact_mod_cast hqB
          exact one_div_le_one_div_of_le hq' hle'
  have hUV : ∑ p ∈ S \ L, (1 : ℚ) / (p : ℚ) ≤ ∑ q ∈ L \ S, (1 : ℚ) / (q : ℚ) := by
    have hcard_q : ((S \ L).card : ℚ) ≤ ((L \ S).card : ℚ) := by exact_mod_cast hcard_UV
    have hpos_q : (0 : ℚ) ≤ (1 : ℚ) / (B : ℚ) := by positivity
    calc ∑ p ∈ S \ L, (1 : ℚ) / (p : ℚ)
        ≤ ((S \ L).card : ℚ) * ((1 : ℚ) / (B : ℚ)) := hsum_U
      _ ≤ ((L \ S).card : ℚ) * ((1 : ℚ) / (B : ℚ)) := mul_le_mul_of_nonneg_right hcard_q hpos_q
      _ ≤ ∑ q ∈ L \ S, (1 : ℚ) / (q : ℚ) := hsum_V
  have hs_split := Finset.sum_sdiff (s₁ := S ∩ L) (s₂ := S) (f := fun x : ℕ => (1 : ℚ) / (x : ℚ)) Finset.inter_subset_left
  have hl_split := Finset.sum_sdiff (s₁ := S ∩ L) (s₂ := L) (f := fun x : ℕ => (1 : ℚ) / (x : ℚ)) Finset.inter_subset_right
  have hsd1 : S \ (S ∩ L) = S \ L := by ext x; simp
  have hsd2 : L \ (S ∩ L) = L \ S := by ext x; simp
  rw [hsd1] at hs_split
  rw [hsd2] at hl_split
  linarith

private lemma inv_le_ceil_div (p : ℕ) (hp : 1 ≤ p) :
    (1 : ℚ) / (p : ℚ) ≤ ((((100000 + p - 1) / p : ℕ) : ℚ)) / (100000 : ℚ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hmul : 100000 ≤ p * ((100000 + p - 1) / p) := by
    have hdiv := Nat.div_add_mod (100000 + p - 1) p
    have hmod := Nat.mod_lt (100000 + p - 1) (by omega : 0 < p)
    omega
  have hmul_q : (100000 : ℚ) ≤ (p : ℚ) * ((((100000 + p - 1) / p : ℕ) : ℚ)) := by
    exact_mod_cast hmul
  rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℚ) < 100000)]
  linarith

private lemma sum_inv_list_lt (L : List ℕ) (hpos : ∀ q ∈ L, 1 ≤ q) {num den : ℕ} (hden : 0 < den)
    (hcheck : (L.map (fun q => (100000 + q - 1) / q)).sum * den < num * 100000) :
    ∑ q ∈ L.toFinset, (1 : ℚ) / (q : ℚ) < (num : ℚ) / (den : ℚ) := by
  have hle_sum : ∑ q ∈ L.toFinset, (1 : ℚ) / (q : ℚ) ≤
      ∑ q ∈ L.toFinset, ((((100000 + q - 1) / q : ℕ) : ℚ)) / (100000 : ℚ) :=
    Finset.sum_le_sum (fun q hq => inv_le_ceil_div q (hpos q (List.mem_toFinset.1 hq)))
  have hfin_le : ∑ q ∈ L.toFinset, (100000 + q - 1) / q ≤
      (L.map (fun q => (100000 + q - 1) / q)).sum := by
    clear hcheck hle_sum
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases ha : a ∈ t.toFinset
      · rw [Finset.insert_eq_of_mem ha]
        exact ih (fun q hq => hpos q (List.mem_cons_of_mem a hq)) |>.trans (Nat.le_add_left _ _)
      · rw [Finset.sum_insert ha]
        exact Nat.add_le_add_left (ih (fun q hq => hpos q (List.mem_cons_of_mem a hq))) _
  have hsum_q : (∑ q ∈ L.toFinset, ((((100000 + q - 1) / q : ℕ) : ℚ)) / (100000 : ℚ)) =
      ((∑ q ∈ L.toFinset, (100000 + q - 1) / q : ℕ) : ℚ) / (100000 : ℚ) := by
    rw [← Finset.sum_div]
    push_cast
    rfl
  have hfin_lt : (∑ q ∈ L.toFinset, (100000 + q - 1) / q) * den < num * 100000 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right den hfin_le) hcheck
  have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  have hlt_q : ((∑ q ∈ L.toFinset, (100000 + q - 1) / q : ℕ) : ℚ) / (100000 : ℚ) <
      (num : ℚ) / (den : ℚ) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 100000) hden_q]
    exact_mod_cast hfin_lt
  linarith

private lemma primesA_sum_lt : ∑ q ∈ primesA.toFinset, (1 : ℚ) / (q : ℚ) < 7 / 15 := by
  have h := sum_inv_list_lt primesA (fun q hq => (primesA_le q hq).1) (by decide : 0 < 15) (num := 7) (by decide)
  norm_num at h ⊢
  exact h

private lemma primesB_sum_lt : ∑ q ∈ primesB.toFinset, (1 : ℚ) / (q : ℚ) < 2 / 3 := by
  have h := sum_inv_list_lt primesB (fun q hq => (primesB_le q hq).1) (by decide : 0 < 3) (num := 2) (by decide)
  norm_num at h ⊢
  exact h

private lemma squarefree_of_giuga {n : ℕ} (hn : 1 < n)
    (hG : isGiugaCarmichael n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpn : p ∣ n := (dvd_mul_right p p).trans hpp
  have hg := (hG p hp hpn).2
  have hp_div : p ∣ n / p := (Nat.dvd_div_iff_mul_dvd hpn).2 hpp
  have h1 : p ∣ 1 := by
    have hge : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    exact (Nat.dvd_sub_iff_right hge hp_div).1 hg
  have := Nat.le_of_dvd one_pos h1
  have := hp.two_le
  omega

private lemma dvd_giuga_sum_sub_one {n : ℕ} (hn : 1 < n) (hsq : Squarefree n)
    (hG : isGiugaCarmichael n) :
    n ∣ (∑ p ∈ n.primeFactors, n / p) - 1 := by
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have hpos_sum : 1 ≤ ∑ p ∈ n.primeFactors, n / p := by
    have hne : n.primeFactors.Nonempty := by
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, hpn, by omega⟩⟩
    obtain ⟨p, hp⟩ := hne
    have hpn : p ∣ n := (Nat.mem_primeFactors.1 hp).2.1
    have hpp : p.Prime := (Nat.mem_primeFactors.1 hp).1
    have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hpp.pos
    exact hge1.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp)
  have hper_prime : ∀ p ∈ n.primeFactors, p ∣ (∑ q ∈ n.primeFactors, n / q) - 1 := by
    intro p hp
    have ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.1 hp
    have hsplit : ∑ q ∈ n.primeFactors, n / q =
        n / p + ∑ q ∈ n.primeFactors.erase p, n / q :=
      (Finset.add_sum_erase n.primeFactors (fun q => n / q) hp).symm
    have hrest : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q := by
      apply Finset.dvd_sum
      intro q hq
      have hne : q ≠ p := (Finset.mem_erase.1 hq).1
      have hqm : q ∈ n.primeFactors := (Finset.mem_erase.1 hq).2
      have ⟨hqq, hqn, _⟩ := Nat.mem_primeFactors.1 hqm
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqq).2 hne.symm
      have hpq : q * p ∣ n := (hcop.symm.mul_dvd_of_dvd_of_dvd hqn hpn)
      exact (Nat.dvd_div_iff_mul_dvd hqn).2 hpq
    have hgp : p ∣ n / p - 1 := (hG p hpp hpn).2
    have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hpp.pos
    rw [hsplit]
    have heq : n / p + (∑ q ∈ n.primeFactors.erase p, n / q) - 1 =
        (n / p - 1) + ∑ q ∈ n.primeFactors.erase p, n / q := by omega
    rw [heq]
    exact dvd_add hgp hrest
  have hdvd_prod : (∏ p ∈ n.primeFactors, p) ∣ (∑ p ∈ n.primeFactors, n / p) - 1 := by
    have : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ (∑ q ∈ n.primeFactors, n / q) - 1) →
        (∏ p ∈ s, p) ∣ (∑ q ∈ n.primeFactors, n / q) - 1 := by
      intro s hs
      induction s using Finset.induction with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat]
        have ⟨ha_p, ha_d⟩ := hs a (Finset.mem_insert_self a t)
        have ht_d := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
        have hcop : Nat.Coprime a (∏ q ∈ t, q) := by
          apply Nat.Coprime.prod_right
          intro q hq
          have hq_p := (hs q (Finset.mem_insert_of_mem hq)).1
          exact (Nat.coprime_primes ha_p hq_p).2 (fun h => hat (h ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd ha_d ht_d
    exact this n.primeFactors (fun p hp => ⟨(Nat.mem_primeFactors.1 hp).1, hper_prime p hp⟩)
  rwa [hprod] at hdvd_prod

private lemma sum_inv_gt_one {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (hG : isGiugaCarmichael n) :
    (1 : ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
  have hdvd : n ∣ (∑ p ∈ n.primeFactors, n / p) - 1 := dvd_giuga_sum_sub_one hn hsq hG
  have hcard2 : 2 ≤ n.primeFactors.card := by
    by_contra hlt
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hle1 : n.primeFactors.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle1 with h0 | h1
    · rw [Finset.card_eq_zero.1 h0, Finset.prod_empty] at hprod; omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
      rw [hp, Finset.prod_singleton] at hprod
      have hpmem : p ∈ n.primeFactors := by simp [hp]
      have hpp : p.Prime := (Nat.mem_primeFactors.1 hpmem).1
      exact hnp (hprod ▸ hpp)
  have hsum_ge2 : 2 ≤ ∑ p ∈ n.primeFactors, n / p := by
    calc 2 ≤ n.primeFactors.card := hcard2
      _ = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, n / p := by
          apply Finset.sum_le_sum
          intro p hp
          have ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.1 hp
          exact Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hpp.pos
  have hsub_pos : 0 < (∑ p ∈ n.primeFactors, n / p) - 1 := by omega
  have hle_sub : n ≤ (∑ p ∈ n.primeFactors, n / p) - 1 := Nat.le_of_dvd hsub_pos hdvd
  have hgt_n : n < ∑ p ∈ n.primeFactors, n / p := by omega
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_eq : (n : ℚ) * ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) =
      ((∑ p ∈ n.primeFactors, n / p : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro p hp
    have ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.1 hp
    have hp_pos : (p : ℚ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    have hmul : (n / p) * p = n := Nat.div_mul_cancel hpn
    have hmul_q : ((n / p : ℕ) : ℚ) * (p : ℚ) = (n : ℚ) := by exact_mod_cast hmul
    field_simp [hp_pos]
    linarith
  have hgt_q : (n : ℚ) < (n : ℚ) * ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
    rw [hsum_eq]
    exact_mod_cast hgt_n
  nlinarith

private lemma odd_card_primeFactors_of_three_dvd {n : ℕ} (hn : 1 < n) (hsq : Squarefree n)
    (_hodd : Odd n) (h3 : 3 ∣ n) (hG : isGiugaCarmichael n) :
    Odd n.primeFactors.card := by
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3, by omega⟩
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have hmod_each : ∀ p ∈ n.primeFactors.erase 3, p % 3 = 2 := by
    intro p hp
    have hne3 : p ≠ 3 := (Finset.mem_erase.1 hp).1
    have ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.1 (Finset.mem_erase.1 hp).2
    have hpne0 : p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hpp.eq_one_or_self_of_dvd 3 h3p with h1 | hs <;> omega
    have hpne1 : p % 3 ≠ 1 := by
      intro h1
      have h3pm1 : 3 ∣ p - 1 := by omega
      have h3nm1 : 3 ∣ n - 1 := h3pm1.trans (hG p hpp hpn).1
      omega
    omega
  have hprod_erase : ∏ p ∈ n.primeFactors.erase 3, p = n / 3 := by
    have hsplit : 3 * ∏ p ∈ n.primeFactors.erase 3, p = n := by
      have h := Finset.mul_prod_erase n.primeFactors (fun x => x) h3mem
      rw [h]
      exact hprod
    omega
  have hmod_prod : ((∏ p ∈ n.primeFactors.erase 3, p : ℕ) : ZMod 3) =
      (-1 : ZMod 3) ^ (n.primeFactors.erase 3).card := by
    rw [Nat.cast_prod]
    calc ∏ p ∈ n.primeFactors.erase 3, (p : ZMod 3)
        = ∏ _p ∈ n.primeFactors.erase 3, (-1 : ZMod 3) := by
          apply Finset.prod_congr rfl
          intro p hp
          have h2 : p % 3 = 2 := hmod_each p hp
          have hdiv := Nat.div_add_mod p 3
          rw [h2] at hdiv
          have hc : (p : ZMod 3) = 2 := by
            have := congrArg (fun x : ℕ => (x : ZMod 3)) hdiv
            push_cast at this
            simpa [show (3 : ZMod 3) = 0 by decide] using this.symm
          rw [hc]
          decide
      _ = (-1 : ZMod 3) ^ (n.primeFactors.erase 3).card := by simp
  have hg3 : 3 ∣ n / 3 - 1 := (hG 3 Nat.prime_three h3).2
  have hge1 : 1 ≤ n / 3 := Nat.div_pos (Nat.le_of_dvd (by omega) h3) (by decide)
  have hmod_n3 : ((n / 3 : ℕ) : ZMod 3) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (n / 3 - 1) 3).2 hg3
    rw [Nat.cast_sub hge1, Nat.cast_one] at h
    linear_combination h
  rw [hprod_erase, hmod_n3] at hmod_prod
  have heven : Even (n.primeFactors.erase 3).card := by
    by_contra hno
    rw [Nat.not_even_iff_odd] at hno
    rw [hno.neg_one_pow] at hmod_prod
    exact absurd hmod_prod (by decide)
  have hcard : n.primeFactors.card = (n.primeFactors.erase 3).card + 1 :=
    (Finset.card_erase_add_one h3mem).symm
  rw [hcard]
  exact heven.add_one

/-- Case 5 ∣ n: no odd composite multiple of 15 satisfies all derived Giuga+Carmichael conditions. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Odd n → Squarefree n →
    3 ∣ n → n % 9 = 3 → 5 ∣ n → n % 25 = 5 →
    Odd n.primeFactors.card → 67 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p = 3 ∨ p = 5 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) →
    n ∣ (∑ p ∈ n.primeFactors, n / p) - 1 →
    (1 : ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) →
    ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

/-- Case ¬ 5 ∣ n: no odd composite multiple of 3 prime to 5 satisfies all derived Giuga+Carmichael conditions. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Odd n → Squarefree n →
    3 ∣ n → n % 9 = 3 → ¬ 5 ∣ n →
    Odd n.primeFactors.card → 87 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p = 3 ∨ (11 ≤ p ∧ p % 6 = 5)) →
    n ∣ (∑ p ∈ n.primeFactors, n / p) - 1 →
    (1 : ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) →
    ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

theorem main : H1 → H2 → OMA.R_oeis_a191677_R1.H1 := by
  intro h1 h2 n hn hnp hodd h3 hG
  have hsq : Squarefree n := squarefree_of_giuga hn hG
  have hn9 : n % 9 = 3 := by
    have hg3 : 3 ∣ n / 3 - 1 := (hG 3 Nat.prime_three h3).2
    omega
  have hodd_card : Odd n.primeFactors.card := odd_card_primeFactors_of_three_dvd hn hsq hodd h3 hG
  have hsum_dvd : n ∣ (∑ p ∈ n.primeFactors, n / p) - 1 := dvd_giuga_sum_sub_one hn hsq hG
  have hsum_gt : (1 : ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := sum_inv_gt_one hn hnp hsq hG
  have hmod6 : ∀ p ∈ n.primeFactors, p = 3 ∨ p % 6 = 5 := by
    intro p hp
    have ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.1 hp
    by_cases hp3 : p = 3
    · exact Or.inl hp3
    · right
      have hpne2 : p ≠ 2 := by
        rintro rfl
        have : Even n := even_iff_two_dvd.2 hpn
        exact Nat.not_even_iff_odd.2 hodd this
      have hp_odd : p % 2 = 1 := by
        have := hpp.eq_two_or_odd
        rcases this with h | h
        · exact absurd h hpne2
        · exact h
      have hp_m3 : p % 3 ≠ 0 := by
        intro h0
        have := hpp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hp_ne1 : p % 3 ≠ 1 := by
        intro h1
        have h3pm1 : 3 ∣ p - 1 := by omega
        have h3nm1 : 3 ∣ n - 1 := h3pm1.trans (hG p hpp hpn).1
        omega
      omega
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3, by omega⟩
  by_cases h5 : 5 ∣ n
  · have hn25 : n % 25 = 5 := by
      have hg5 : 5 ∣ n / 5 - 1 := (hG 5 Nat.prime_five h5).2
      omega
    have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_five, h5, by omega⟩
    have hmod30 : ∀ p ∈ n.primeFactors, p = 3 ∨ p = 5 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
      intro p hp
      have ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.1 hp
      rcases hmod6 p hp with rfl | h6
      · exact Or.inl rfl
      · by_cases hp5 : p = 5
        · exact Or.inr (Or.inl hp5)
        · right; right
          have hp_m5 : p % 5 ≠ 0 := by
            intro h0
            have := hpp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0)
            omega
          have hp_ne1 : p % 5 ≠ 1 := by
            intro h1
            have h5pm1 : 5 ∣ p - 1 := by omega
            have h5nm1 : 5 ∣ n - 1 := h5pm1.trans (hG p hpp hpn).1
            omega
          have h30_cases : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
          rcases h30_cases with h | h | h <;> omega
    have hcard67 : 67 ≤ n.primeFactors.card := by
      by_contra hlt
      have hcard65 : n.primeFactors.card ≤ 65 := by
        obtain ⟨k, hk⟩ := hodd_card
        omega
      set S := (n.primeFactors.erase 3).erase 5
      have h5in : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.2 ⟨by decide, h5mem⟩
      have hS_card : S.card ≤ primesA.toFinset.card := by
        have hc1 : (n.primeFactors.erase 3).card + 1 = n.primeFactors.card :=
          Finset.card_erase_add_one h3mem
        have hc2 : S.card + 1 = (n.primeFactors.erase 3).card :=
          Finset.card_erase_add_one h5in
        have hlen : primesA.toFinset.card = 63 := by
          rw [List.toFinset_card_of_nodup primesA_nodup]; decide
        omega
      have hS_cov : ∀ p ∈ S, p ≤ 1000 → p ∈ primesA.toFinset := by
        intro p hp hle
        have hne5 : p ≠ 5 := (Finset.mem_erase.1 hp).1
        have hp' := (Finset.mem_erase.1 hp).2
        have hne3 : p ≠ 3 := (Finset.mem_erase.1 hp').1
        have hpm := (Finset.mem_erase.1 hp').2
        have hpp := (Nat.mem_primeFactors.1 hpm).1
        have hm := hmod30 p hpm
        have h30 : p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29 := by tauto
        exact List.mem_toFinset.2 (primesA_mem_of_prime_le hpp hle h30)
      have hS_le : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ≤ ∑ q ∈ primesA.toFinset, (1 : ℚ) / (q : ℚ) :=
        sum_inv_le_of_cover (by decide : 0 < 1000) hS_cov
          (fun q hq => primesA_le q (List.mem_toFinset.1 hq)) hS_card
      have hsplit1 : ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) =
          (1 : ℚ) / 3 + ∑ p ∈ n.primeFactors.erase 3, (1 : ℚ) / (p : ℚ) :=
        (Finset.add_sum_erase n.primeFactors (fun p : ℕ => (1 : ℚ) / (p : ℚ)) h3mem).symm
      have hsplit2 : ∑ p ∈ n.primeFactors.erase 3, (1 : ℚ) / (p : ℚ) =
          (1 : ℚ) / 5 + ∑ p ∈ S, (1 : ℚ) / (p : ℚ) :=
        (Finset.add_sum_erase (n.primeFactors.erase 3) (fun p : ℕ => (1 : ℚ) / (p : ℚ)) h5in).symm
      have hltA := primesA_sum_lt
      linarith
    exact h1 n hn hnp hodd hsq h3 hn9 h5 hn25 hodd_card hcard67 hmod30 hsum_dvd hsum_gt hG
  · have hmodB : ∀ p ∈ n.primeFactors, p = 3 ∨ (11 ≤ p ∧ p % 6 = 5) := by
      intro p hp
      have ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.1 hp
      rcases hmod6 p hp with rfl | h6
      · exact Or.inl rfl
      · right
        have hpne5 : p ≠ 5 := by rintro rfl; exact h5 hpn
        exact ⟨by omega, h6⟩
    have hcard87 : 87 ≤ n.primeFactors.card := by
      by_contra hlt
      have hcard85 : n.primeFactors.card ≤ 85 := by
        obtain ⟨k, hk⟩ := hodd_card
        omega
      set S := n.primeFactors.erase 3
      have hS_card : S.card ≤ primesB.toFinset.card := by
        have hc1 : S.card + 1 = n.primeFactors.card := Finset.card_erase_add_one h3mem
        have hlen : primesB.toFinset.card = 85 := by
          rw [List.toFinset_card_of_nodup primesB_nodup]; decide
        omega
      have hS_cov : ∀ p ∈ S, p ≤ 1000 → p ∈ primesB.toFinset := by
        intro p hp hle
        have hne3 : p ≠ 3 := (Finset.mem_erase.1 hp).1
        have hpm := (Finset.mem_erase.1 hp).2
        have hpp := (Nat.mem_primeFactors.1 hpm).1
        have ⟨hge11, h6⟩ := (hmodB p hpm).resolve_left hne3
        exact List.mem_toFinset.2 (primesB_mem_of_prime_le hpp hle hge11 h6)
      have hS_le : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ≤ ∑ q ∈ primesB.toFinset, (1 : ℚ) / (q : ℚ) :=
        sum_inv_le_of_cover (by decide : 0 < 1000) hS_cov
          (fun q hq => primesB_le q (List.mem_toFinset.1 hq)) hS_card
      have hsplit : ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) =
          (1 : ℚ) / 3 + ∑ p ∈ S, (1 : ℚ) / (p : ℚ) :=
        (Finset.add_sum_erase n.primeFactors (fun p : ℕ => (1 : ℚ) / (p : ℚ)) h3mem).symm
      have hltB := primesB_sum_lt
      linarith
    exact h2 n hn hnp hodd hsq h3 hn9 h5 hodd_card hcard87 hmodB hsum_dvd hsum_gt hG

end OMA.R_oeis_a191677_R1_H1_R2

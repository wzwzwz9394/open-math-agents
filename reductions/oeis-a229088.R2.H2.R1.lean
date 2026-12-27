import OMAReductions.R_oeis_a229088_R2

-- Reduction oeis-a229088.R2.H2.R1 of step oeis-a229088.R2.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a229088_R2_H2_R1

/-!
For an odd multiperfect number h t² remove the exact square blocks
away from 3. Keep the ratio C/h = σ(h)/h exact. Among primes of t
call those congruent to 1 modulo 3 split and those congruent to 2 inert.
Every inert prime square divides C, so there are at most j such primes,
where j counts the eligible factors of C. The split count a equals
v₃(Kh) − v₃(C) for multiplier K. Even the first nonzero ternary digit
of Kh is forced.

Telescoping the sixth powers of the Euler factors separately for the two
residue classes gives (Kh)^6 ≤ C^6 (6a+1)(6j+1). Absorb v₃(K) to leave
a fifth-power bound on K depending only on h. For each candidate K, one
gcd gives t² if a=0. Otherwise iterate the radical of a reduced numerator
at most a+j times. There is no search over the size or rank of t.
Both exclusions over the unbounded cores remain open.

Credits: Max Alekseyev via OEIS A229088, @blakewest for the parent,
@hafidh561, @dk8827 (LTS Wiki #19566), DescartesNumber as cited below,
and our #280761, #281287 and A001599 reductions.
-/
open Finset ArithmeticFunction
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53 (via LTS Wiki)
private theorem cyclotomic_prime_mod_three {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 3 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    have hz3 : (3 : ZMod q) = 0 := by norm_num [h1] at hz ⊢; exact hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz3)
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  · right
    have hpow : (p : ZMod q) ^ 3 = 1 := by
      linear_combination ((p : ZMod q) - 1) * hz
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have ho := orderOf_dvd_of_pow_eq_one hpow
    have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
      (orderOf_eq_one_iff.not.mpr h1)
    have hd := ZMod.orderOf_dvd_card_sub_one hp0
    rw [ho3] at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hq2 := hq.two_le
    omega

private lemma phi_product (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2

private lemma inert_coprime (B S : Finset ℕ) (hb : ∀ q ∈ B, q.Prime ∧ q%3 = 2) :
    ((∏ q ∈ B, q)^2).Coprime (∏ q ∈ S, (q^2+q+1)) := by
  apply Nat.Coprime.pow_left
  refine Nat.coprime_prod_left_iff.mpr fun q hq => Nat.coprime_prod_right_iff.mpr fun r _ => ?_
  obtain ⟨hprime, hres⟩ := hb q hq
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  have := cyclotomic_prime_mod_three hprime hd
  omega

private lemma terminal {s : ℕ} (hs : Squarefree s) (h3 : ¬3 ∣ s)
    (hd : s^2 ∣ sigma 1 (s^2)) : s = 1 := by
  have hprod : sigma 1 (s^2) = ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    have h := phi_product s.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rwa [Nat.prod_primeFactors_of_squarefree hs] at h
  rw [hprod] at hd
  have h1 (p) (hp : p ∈ s.primeFactors) : p%3=1 := by
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hn := mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (not_not.mpr ((dvd_pow hpd two_ne_zero).trans hd))
    rw [Nat.coprime_prod_right_iff] at hn
    push Not at hn
    obtain ⟨q,_,hq⟩ := hn
    exact (cyclotomic_prime_mod_three (Nat.prime_of_mem_primeFactors hp)
      (not_not.mp (mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr hq))).resolve_left
        (fun he => h3 (he ▸ hpd))
  have hv : 3^s.primeFactors.card ∣ ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    rw [← Finset.prod_const]
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod,h1 p hp]
  have hle := (((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left _).pow_right 2).mul_dvd_of_dvd_of_dvd hv hd
  by_contra hn
  have hne := Nat.nonempty_primeFactors.mpr (show 1<s by have := hs.ne_zero;omega)
  have hlt : ∏ p ∈ s.primeFactors, (p^2+p+1) < ∏ p ∈ s.primeFactors, 3*p^2 := by
    refine prod_lt_prod_of_nonempty (fun _ _ => by positivity) (fun p hp => ?_) hne
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    nlinarith
  rw [prod_mul_distrib,prod_const,prod_pow,Nat.prod_primeFactors_of_squarefree hs] at hlt
  exact hlt.not_ge (Nat.le_of_dvd (prod_pos fun _ _ => by positivity) hle)
-- Based on @para1lel (#270161, #269578) and @dk8827 (via LTS Wiki #19566).
private lemma strip_divides {x N y : ℕ} (hn : 0 < N) :
    x / Nat.gcd x N ∣ y ↔ x ∣ N*y := by
  let g := Nat.gcd x N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hn
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dn : g ∣ N := Nat.gcd_dvd_right _ _
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h : x ∣ N*y ↔ x/g ∣ N/g*y := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc, Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dn]
  exact h.trans (Iff.intro hc.dvd_of_dvd_mul_left (fun d => dvd_mul_of_dvd_right d _)) |>.symm

/-- Iterating the radical of the reduced numerator recovers the squarefree tail. -/
private lemma recover_tail {t C N a : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hn : 0 < N)
    (h : C*sigma 1 (t^2) = N*t^2) (hk : t.primeFactors.card ≤ a) :
    (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[a] 1 = t := by
  let g := fun x : ℕ => (C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N
  let f := fun x : ℕ => ∏ p ∈ (g x).primeFactors, p
  have hgt : g t = t^2 := by
    unfold g
    rw [h, Nat.gcd_comm, Nat.gcd_mul_right_right, Nat.mul_div_cancel_left _ hn]
  have hft : f t = t := by
    unfold f
    rw [hgt, Nat.primeFactors_pow t (by decide : 2 ≠ 0), Nat.prod_primeFactors_of_squarefree hs]
  have hsplit (x s : ℕ) (hxs : Squarefree (x*s)) :
      sigma 1 ((x*s)^2) = sigma 1 (x^2)*sigma 1 (s^2) := by
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
      (((Nat.coprime_of_squarefree_mul hxs).pow_left 2).pow_right 2)]
  have gmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : g x ∣ g y := by
    have sy := hs.squarefree_of_dvd dy
    obtain ⟨z,rfl⟩ := d
    have hh : C*sigma 1 (x^2) ∣ C*sigma 1 ((x*z)^2) := by
      rw [hsplit x z sy]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
    exact (strip_divides hn).mpr (hh.trans ((strip_divides hn).mp (dvd_refl _)))
  have gdvd (x : ℕ) (dx : x ∣ t) : g x ∣ t^2 :=
    (gmono x t dx (dvd_refl t)).trans (dvd_of_eq hgt)
  have gnz (x : ℕ) (dx : x ∣ t) : g x ≠ 0 :=
    ne_zero_of_dvd_ne_zero (pow_ne_zero 2 hs.ne_zero) (gdvd x dx)
  have hmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : f x ∣ f y :=
    Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
      (Nat.primeFactors_mono (gmono x y d dy) (gnz y dy))
  have fixed (x : ℕ) (dx : x ∣ t) (e : f x = x) : x = t := by
    obtain ⟨s,he⟩ := (show ∃ s, t = x*s from dx)
    have hsf : Squarefree (x*s) := he ▸ hs
    have hcop : (g x).Coprime s := by
      refine Nat.coprime_of_dvd' fun p hp hpg hps => ?_
      have hpx : p ∣ x := by
        have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpg,gnz x dx⟩
        exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem).trans (dvd_of_eq e)
      simpa only [(Nat.coprime_of_squarefree_mul hsf).gcd_eq_one] using Nat.dvd_gcd hpx hps
    have hd : C*sigma 1 (x^2) ∣ N*x^2 := by
      apply (strip_divides hn).mp
      apply (hcop.pow_right 2).dvd_of_dvd_mul_right
      rw [← mul_pow, ← he]
      exact gdvd x dx
    have hdiv : s^2 ∣ sigma 1 (s^2) := by
      apply Nat.dvd_of_mul_dvd_mul_left (mul_pos hn (pow_pos (Nat.pos_of_ne_zero hsf.of_mul_left.ne_zero) 2))
      rw [he, hsplit x s hsf, mul_pow, ← mul_assoc, ← mul_assoc] at h
      rw [← h]
      exact Nat.mul_dvd_mul hd (dvd_refl _)
    have hst : s ∣ t := by rw [he]; exact dvd_mul_left _ _
    rw [he, terminal hsf.of_mul_right (fun d => h3 (d.trans hst)) hdiv, mul_one]
  have iter (n : ℕ) : f^[n] 1 ∣ t ∧ f^[n] 1 ∣ f (f^[n] 1) ∧
      (f^[n] 1 = t ∨ n ≤ (f^[n] 1).primeFactors.card) := by
    induction n with
    | zero => exact ⟨one_dvd _, one_dvd _, Or.inr (Nat.zero_le _)⟩
    | succ n ih =>
      obtain ⟨dx,df,ih⟩ := ih
      let x := f^[n] 1
      have dt : f x ∣ t := (hmono x t dx (dvd_refl t)).trans (dvd_of_eq hft)
      rw [Function.iterate_succ_apply']
      refine ⟨dt,hmono x (f x) df dt,?_⟩
      rcases ih with he|he
      · exact Or.inl (by rw [he,hft])
      by_cases eq : f x = x
      · exact Or.inl (eq.trans (fixed x dx eq))
      right
      have sy := hs.squarefree_of_dvd dt
      have sx := hs.squarefree_of_dvd dx
      apply lt_of_le_of_lt he
      apply Finset.card_lt_card
      refine ⟨Nat.primeFactors_mono df sy.ne_zero,fun hsub => eq ?_⟩
      exact (Nat.prod_primeFactors_of_squarefree sy).symm.trans
        ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) (Finset.Subset.antisymm hsub
          (Nat.primeFactors_mono df sy.ne_zero))).trans (Nat.prod_primeFactors_of_squarefree sx))
  obtain ⟨dx,_,he⟩ := iter a
  rcases he with he|he
  · exact he
  have hx := hs.squarefree_of_dvd dx
  have eq := Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono dx hs.ne_zero) (hk.trans he)
  exact (Nat.prod_primeFactors_of_squarefree hx).symm.trans
    ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) eq).trans (Nat.prod_primeFactors_of_squarefree hs))
private lemma split127 {n : ℕ} (hn : 0 < n) :
    ∃ h t : ℕ, 0 < h ∧ Squarefree t ∧ ¬ 3 ∣ t ∧ h.Coprime t ∧ n = h*t^2 ∧
      (∀ p ∈ h.primeFactors, p = 3 ∨ h.factorization p ≠ 2) ∧
      sigma 0 n = sigma 0 h * 3^t.primeFactors.card := by
  classical
  let P (p : ℕ) := p ≠ 3 ∧ n.factorization p = 2
  let S := n.primeFactors.filter P
  let F := n.factorization.filter (fun p => ¬ P p)
  let h := F.prod (· ^ ·)
  have hf : h.factorization = n.factorization.filter (fun p => ¬ P p) := by
    apply Nat.prod_pow_factorization_eq_self
    intro p hp
    rw [Finsupp.support_filter, Nat.support_factorization, mem_filter] at hp
    exact Nat.prime_of_mem_primeFactors hp.1
  have split_prod (f : ℕ → ℕ) :
      (n.factorization.prod fun p e => f (p ^ e)) =
        (F.prod fun p e => f (p ^ e)) * ∏ p ∈ S, f (p ^ 2) := by
    rw [← Finsupp.prod_filter_mul_prod_filter_not P, Nat.mul_comm]
    apply congrArg (_ * ·)
    rw [Finsupp.prod, Finsupp.support_filter, Nat.support_factorization]
    apply prod_congr rfl
    intro p hp
    have hp2 : P p := (mem_filter.mp hp).2
    rw [Finsupp.filter_apply_pos _ _ hp2, hp2.2]
  have he : n = h * (∏ p ∈ S, p)^2 := by
    rw [← Finset.prod_pow]
    exact (Nat.prod_factorization_pow_eq_self hn.ne').symm.trans (split_prod (fun m => m))
  have hh : 0 < h := Nat.pos_of_dvd_of_pos ⟨_, he⟩ hn
  have hp (p) (hps : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp hps).1
  refine ⟨h, ∏ p ∈ S, p, hh, ?_, ?_, ?_, he, ?_, ?_⟩
  · exact squarefree_prod_of_pairwise_isCoprime (fun p a q b hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p a) (hp q b)).mpr hne))
      (fun p a => (hp p a).squarefree)
  · rw [← Nat.prime_three.coprime_iff_not_dvd, Nat.coprime_prod_right_iff]
    exact fun p a => (Nat.coprime_primes Nat.prime_three (hp p a)).mpr (mem_filter.mp a).2.1.symm
  · refine Nat.Coprime.prod_right fun p a => Nat.Coprime.symm ?_
    apply (hp p a).coprime_iff_not_dvd.mpr
    intro hph
    have hm := Nat.mem_primeFactors.mpr ⟨hp p a, hph, hh.ne'⟩
    rw [← Nat.support_factorization, hf, Finsupp.support_filter, mem_filter] at hm
    exact hm.2 (mem_filter.mp a).2
  · intro p a
    rw [← Nat.support_factorization, hf, Finsupp.support_filter, mem_filter] at a
    rw [hf, Finsupp.filter_apply_pos (fun q => ¬ P q) _ a.2]
    exact or_iff_not_imp_left.mpr fun hne h2 => a.2 ⟨hne, h2⟩
  · rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hn.ne',
      IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hh.ne', hf,
      Nat.primeFactors_prod hp, split_prod (sigma 0), ← prod_const (s := S) (b := 3)]
    apply congrArg (_ * ·)
    exact prod_congr rfl fun p a => sigma_zero_apply_prime_pow (hp p a)
private lemma inert127 {t C N : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hc : 0 < C)
    (he : C * sigma 1 (t^2) = N * t^2) :
    (t.primeFactors.filter (fun p => ¬ p%3=1)) ⊆
      C.primeFactors.filter (fun p => p%3=2 ∧ p^2 ∣ C) := by
  intro p hp
  obtain ⟨hmem, h1⟩ := Finset.mem_filter.mp hp
  obtain ⟨hprime, hpt, _⟩ := Nat.mem_primeFactors.mp hmem
  have h0 : p % 3 ≠ 0 := fun h => h3 ((Nat.dvd_iff_mod_eq_zero.mpr h).trans hpt)
  have h2 : p % 3 = 2 := by omega
  have hprod := phi_product t.primeFactors fun _ hq => Nat.prime_of_mem_primeFactors hq
  rw [Nat.prod_primeFactors_of_squarefree hs] at hprod
  have hcop : (p^2).Coprime (sigma 1 (t^2)) := by
    rw [hprod]
    simpa only [Finset.prod_singleton] using
      inert_coprime {p} t.primeFactors (by simpa using And.intro hprime h2)
  have hd : p^2 ∣ C := hcop.dvd_of_dvd_mul_right (by
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpt 2) N)
  have hpc : p ∣ C := (dvd_mul_right p p).trans (by simpa only [sq] using hd)
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hpc, hc.ne'⟩, h2, hd⟩

private lemma pure128 {t : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t)
    (ha : (t.primeFactors.filter (fun p => p%3=1)).card = 0) :
    (t^2).Coprime (sigma 1 (t^2)) := by
  have hcop := inert_coprime t.primeFactors t.primeFactors (by
    intro p hp
    obtain ⟨hprime, hpt, _⟩ := Nat.mem_primeFactors.mp hp
    have h0 : p % 3 ≠ 0 := fun h => h3 ((Nat.dvd_iff_mod_eq_zero.mpr h).trans hpt)
    have h1 : p % 3 ≠ 1 := by
      intro h
      have hm : p ∈ t.primeFactors.filter (fun q => q%3=1) := Finset.mem_filter.mpr ⟨hp, h⟩
      rw [Finset.card_eq_zero.mp ha] at hm
      exact Finset.notMem_empty p hm
    exact ⟨hprime, by omega⟩)
  have hprod := phi_product t.primeFactors fun _ hq => Nat.prime_of_mem_primeFactors hq
  rw [← hprod, Nat.prod_primeFactors_of_squarefree hs] at hcop
  exact hcop
-- Uses phi_product from @para1lel #280761.
private lemma count107 {t : ℕ} (ht : Squarefree t) :
    (sigma 1 (t^2)).factorization 3 = (t.primeFactors.filter (fun p => p%3=1)).card := by
  have hprod := phi_product t.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  rw [Nat.prod_primeFactors_of_squarefree ht] at hprod
  rw [hprod, Nat.factorization_prod_apply (fun _ _ => by positivity)]
  calc
    _ = ∑ p ∈ t.primeFactors, if p % 3 = 1 then 1 else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with h
      · obtain ⟨k, hk⟩ : ∃ k, p = 3*k + 1 := ⟨p/3, by omega⟩
        have he : p^2+p+1 = 3 * (3 * (k^2+k) + 1) := by rw [hk]; ring
        rw [he, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
          Nat.prime_three.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 3 * (k^2+k) + 1 by omega),
          add_zero]
      · apply Nat.factorization_eq_zero_of_not_dvd
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (p^2), Nat.pow_mod]
        rcases (show p % 3 = 0 ∨ p % 3 = 2 by omega) with hp | hp <;> rw [hp] <;> decide
    _ = _ := by rw [Finset.sum_boole, Nat.cast_id]

-- Removing one 3 from each split factor leaves a unit congruent to 1.
private lemma unit127 {t : ℕ} (ht : Squarefree t) :
    ∃ L : ℕ, L % 3 = 1 ∧ sigma 1 (t^2) =
      3^(t.primeFactors.filter (fun p => p%3=1)).card * L := by
  have h := phi_product t.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  rw [Nat.prod_primeFactors_of_squarefree ht] at h
  rw [h]
  generalize t.primeFactors = S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert p S hp ih =>
    obtain ⟨L,hu,he⟩ := ih
    rw [prod_insert hp, he, filter_insert]
    split_ifs with ha
    · obtain ⟨k,hk⟩ : ∃ k, p = 3*k+1 := ⟨p/3, by omega⟩
      refine ⟨(3*(k^2+k)+1)*L, ?_, ?_⟩
      · rw [Nat.mul_mod,hu]; simp
      · rw [card_insert_of_notMem (by simp [hp]),pow_succ,hk]; ring
    · refine ⟨(p^2+p+1)*L, ?_, by ring⟩
      rw [Nat.mul_mod,hu,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod]
      rcases (show p%3=0 ∨ p%3=2 by omega) with h | h <;> rw [h]

private lemma digits128 {t C N : ℕ} (ht : Squarefree t) (ho : Odd t) (h3 : ¬ 3 ∣ t)
    (hc : 0<C) (hn : 0<N) (he : C*sigma 1 (t^2)=N*t^2) :
    C.factorization 2 = N.factorization 2 ∧
    C.factorization 3 + (t.primeFactors.filter (fun p => p%3=1)).card = N.factorization 3 ∧
    C / 3^(C.factorization 3) % 3 = N / 3^(N.factorization 3) % 3 := by
  have hv (p : ℕ) (hp : p.Prime) (hpt : ¬ p ∣ t) :
      C.factorization p + (sigma 1 (t^2)).factorization p = N.factorization p := by
    have h := congrArg (fun n : ℕ => n.factorization p) he
    have ht2 := pow_ne_zero 2 ht.ne_zero
    rw [Nat.factorization_mul hc.ne' (sigma_pos 1 _ ht2).ne', Finsupp.add_apply,
      Nat.factorization_mul hn.ne' ht2, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ p ∣ t^2 from mt hp.dvd_of_dvd_pow hpt),
      add_zero] at h
    exact h
  have hd := hv 3 Nat.prime_three h3
  rw [count107 ht] at hd
  refine ⟨?_, hd, ?_⟩
  · have h := hv 2 Nat.prime_two (by obtain ⟨k,hk⟩ := ho; omega)
    have hz : (sigma 1 (t^2)).factorization 2 = 0 := by
      have hprod := phi_product t.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
      rw [Nat.prod_primeFactors_of_squarefree ht] at hprod
      rw [hprod, Nat.factorization_prod_apply (fun _ _ => by positivity)]
      refine Finset.sum_eq_zero fun p _ => Nat.factorization_eq_zero_of_not_dvd ?_
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (p^2), Nat.pow_mod]
      rcases (show p % 2 = 0 ∨ p % 2 = 1 by omega) with hp | hp <;> rw [hp] <;> decide
    rwa [hz, add_zero] at h
  · obtain ⟨L,hu,hs⟩ := unit127 ht
    have dc : 3^(C.factorization 3) ∣ C :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hc.ne').mpr le_rfl
    have dn : 3^(N.factorization 3) ∣ N :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
    have e : C / 3^(C.factorization 3) * L = N / 3^(N.factorization 3) * t^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^(N.factorization 3))
      calc
        _ = 3^(C.factorization 3) * (C / 3^(C.factorization 3)) *
            (3^(t.primeFactors.filter (fun p => p%3=1)).card * L) := by
          rw [← hd, pow_add]; ring
        _ = _ := by rw [Nat.mul_div_cancel' dc, ← hs, he, ← mul_assoc, Nat.mul_div_cancel' dn]
    have ht3 : t^2%3 = 1 := by
      rw [Nat.dvd_iff_mod_eq_zero] at h3
      rw [Nat.pow_mod]
      rcases (show t%3=1 ∨ t%3=2 by omega) with h | h <;> rw [h]
    have em := congrArg (fun x : ℕ => x%3) e
    rw [Nat.mul_mod, Nat.mul_mod (N / 3^(N.factorization 3)), hu, ht3,
      mul_one, mul_one, Nat.mod_mod, Nat.mod_mod] at em
    exact em
-- Adapted from @para1lel #276900 (euler74 and the maximum-removal proof of telescope74).
private lemma euler91 {n : ℕ} (hn : 0 < n) :
    sigma 1 n * (∏ p ∈ n.primeFactors, (p-1)) ≤ n * (∏ p ∈ n.primeFactors, p) := by
  have h : (∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) * (p-1)) ≤
      ∏ p ∈ n.primeFactors, p^n.factorization p * p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpr, ← pow_succ]
    have hg := geom_sum_mul_add (p-1) (n.factorization p+1)
    rw [Nat.sub_add_cancel hpr.one_le] at hg
    omega
  have hs : (∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p)) = sigma 1 n :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn.ne').symm
  have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  rwa [prod_mul_distrib, prod_mul_distrib, hs, hn'] at h

open Finset ArithmeticFunction

-- Adapted from @para1lel #276900 (maximum removal in telescope74).
private lemma wheel128_nonempty (s : Finset ℕ) (r : ℕ) (hr : r = 1 ∨ r = 5)
    (hp : ∀ p ∈ s, 5 ≤ p ∧ p % 6 = r) (hn : s.Nonempty) :
    (∏ p ∈ s, p)^6 ≤ (6*s.card-1)*(∏ p ∈ s, (p-1))^6 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hc := card_pos.mpr hn
    by_cases h1 : s.card = 1
    · obtain ⟨p, rfl⟩ := card_eq_one.mp h1
      have h5 := (hp p (mem_singleton_self p)).1
      have h := Nat.pow_le_pow_left (show 4*p ≤ 5*(p-1) by omega) 6
      rw [mul_pow, mul_pow] at h
      rw [prod_singleton, prod_singleton, card_singleton]
      norm_num at h ⊢
      omega
    let p := s.max' hn
    have hm : p ∈ s := max'_mem _ hn
    have hcard : s.card ≤ (range ((p+1)/6)).card := by
      apply card_le_card_of_injOn (fun q => (q-5)/6)
      · intro q hq
        have hq5 := (hp q hq).1
        have hqp : q ≤ p := le_max' _ _ hq
        exact mem_range.mpr (show (q-5)/6 < (p+1)/6 by omega)
      · intro a ha b hb hab
        have ha' := hp a ha
        have hb' := hp b hb
        change (a-5)/6 = (b-5)/6 at hab
        rcases hr with rfl | rfl <;> omega
    rw [card_range] at hcard
    have hmax : 6*s.card-1 ≤ p := by omega
    have hp6 : 6 ≤ p := by omega
    have hpow : p^6 * (p-6) ≤ (p-1)^6 * p := by
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hp6
      rw [hx, show 6+x-6 = x by omega, show 6+x-1 = 5+x by omega]
      ring_nf
      omega
    have he := card_erase_of_mem hm
    have hi := ih (s.erase p) (erase_ssubset hm) (fun q hq => hp q (mem_of_mem_erase hq))
      (card_pos.mp (by omega))
    have hratio : (6*(s.erase p).card-1)*p ≤ (p-6)*(6*s.card-1) := by
      have h1' : 6*(s.erase p).card-1+6 = 6*s.card-1 := by omega
      nlinarith only [hmax, congrArg (· * p) h1',
        congrArg (· * (6*s.card-1)) (show p-6+6 = p by omega)]
    have hs : p^6*(6*(s.erase p).card-1) ≤ (6*s.card-1)*(p-1)^6 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < p by omega)
      nlinarith only [Nat.mul_le_mul_left (p^6) hratio, Nat.mul_le_mul_right (6*s.card-1) hpow]
    rw [← mul_prod_erase _ _ hm, ← mul_prod_erase _ (fun p => p-1) hm, mul_pow, mul_pow]
    refine (Nat.mul_le_mul_left (p^6) hi).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hs

private lemma wheel128 (s : Finset ℕ) (r : ℕ) (hr : r = 1 ∨ r = 5)
    (hp : ∀ p ∈ s, 5 ≤ p ∧ p % 6 = r) :
    (∏ p ∈ s, p)^6 ≤ (6*s.card+1)*(∏ p ∈ s, (p-1))^6 := by
  by_cases hn : s.Nonempty
  · exact (wheel128_nonempty s r hr hp hn).trans (Nat.mul_le_mul_right _ (by omega))
  · simp [not_nonempty_iff_eq_empty.mp hn]
-- Euler's estimate, applied only to the stripped factors. The two
-- residue classes are counted separately. The core ratio stays exact.
private lemma ratio128 {C N t : ℕ} (ho : Odd t) (h3 : ¬ 3 ∣ t)
    (he : C * sigma 1 (t^2) = N * t^2) :
    let a := (t.primeFactors.filter (fun p => p%3=1)).card
    let b := (t.primeFactors.filter (fun p => ¬ p%3=1)).card
    N^6 ≤ C^6 * (6*a+1) * (6*b+1) := by
  intro a b
  let A := t.primeFactors.filter (fun p => p%3=1)
  let B := t.primeFactors.filter (fun p => ¬ p%3=1)
  have both (p) (hp : p ∈ t.primeFactors) : 5 ≤ p ∧ (p%6=1 ∨ p%6=5) := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have nd : ¬ 3 ∣ p := fun d => h3 (d.trans (Nat.dvd_of_mem_primeFactors hp))
    omega
  have left := wheel128 A 1 (Or.inl rfl) (by
    intro p hp
    obtain ⟨h,r⟩ := mem_filter.mp hp
    have := both p h
    omega)
  have right := wheel128 B 5 (Or.inr rfl) (by
    intro p hp
    obtain ⟨h,r⟩ := mem_filter.mp hp
    have := both p h
    omega)
  let P := ∏ p ∈ t.primeFactors, p
  let Q := ∏ p ∈ t.primeFactors, (p-1)
  have hq : 0 < Q := prod_pos fun p hp => by have := both p hp; omega
  have bound : P^6 ≤ (6*a+1)*(6*b+1)*Q^6 := by
    have e := Nat.mul_le_mul left right
    rw [← mul_pow, mul_mul_mul_comm, ← mul_pow] at e
    unfold A B at e
    rw [prod_filter_mul_prod_filter_not,prod_filter_mul_prod_filter_not] at e
    exact e
  have ratio : N * Q ≤ C * P := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos ho.pos 2)
    have e := euler91 (pow_pos ho.pos 2)
    rw [Nat.primeFactors_pow t (by decide : 2 ≠ 0)] at e
    calc
      _ = C * (sigma 1 (t^2)*Q) := by rw [← mul_assoc,mul_comm (t^2),← he,mul_assoc]
      _ ≤ C * (t^2*P) := Nat.mul_le_mul_left _ e
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq 6)
  rw [← mul_pow]
  refine (Nat.pow_le_pow_left ratio 6).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ bound).trans_eq (by ring)

private lemma cut128 {K h C a b j : ℕ} (hk : 0 < K) (hh : 0 < h)
    (ha : a ≤ (K*h).factorization 3) (hb : b ≤ j)
    (he : (K*h)^6 ≤ C^6*(6*a+1)*(6*b+1)) :
    K^5*h^6 ≤ C^6*(6*h.factorization 3+3)*(6*j+1) := by
  have e (m : ℕ) : 2*m+1 ≤ 3^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ];omega
  have hle := (e (K.factorization 3)).trans (Nat.le_of_dvd hk
    ((Nat.prime_three.pow_dvd_iff_le_factorization hk.ne').mpr le_rfl))
  rw [Nat.factorization_mul hk.ne' hh.ne',Finsupp.add_apply] at ha
  have hcap : 6*a+1 ≤ (6*h.factorization 3+3)*K := by
    have := Nat.le_mul_of_pos_right (h.factorization 3) hk
    rw [add_mul,mul_assoc]
    omega
  apply Nat.le_of_mul_le_mul_right _ hk
  calc
    _ = (K*h)^6 := by ring
    _ ≤ _ := he
    _ ≤ C^6*((6*h.factorization 3+3)*K)*(6*j+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hcap) (by omega)
    _ = _ := by ring
-- The divisor sum bound from @hafidh561's A054030.R2.
private lemma lower128 {n : ℕ} (hn : 1 < n) : n < sigma 1 n := by
  have h1 : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hn
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) h1
  omega

private lemma direct128 {C N t : ℕ} (ht : Squarefree t) (h3 : ¬ 3 ∣ t) (hc : 0 < C)
    (hn : 0 < N) (he : C * sigma 1 (t^2) = N * t^2)
    (ha : (t.primeFactors.filter (fun p => p%3=1)).card = 0) :
    C / Nat.gcd C N = t^2 := by
  have hp := pure128 ht h3 ha
  have d := (strip_divides hn).mpr (show C ∣ N*t^2 by rw [← he];exact dvd_mul_right _ _)
  have l : C / C.gcd N * sigma 1 (t^2) = N / C.gcd N * t^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left N hc)
    rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left C N),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right C N), he]
  exact dvd_antisymm d (hp.dvd_of_dvd_mul_right (by rw [l];exact dvd_mul_left _ _))

/-- Without primes 1 modulo 3 in the tail there is a single gcd test per multiplier. -/
def H1 : Prop := ∀ h : ℕ, Odd h → (∀ p ∈ h.primeFactors, p = 3 ∨ h.factorization p ≠ 2) →
    let C := sigma 1 h
    let j := (C.primeFactors.filter (fun p => p%3=2 ∧ p^2 ∣ C)).card
    ∀ K : ℕ, 2 ≤ K → K^6*h^6 ≤ C^6*(6*j+1) →
    let N := K*h
    C.factorization 2 = N.factorization 2 → C.factorization 3 = N.factorization 3 →
    C / 3^(C.factorization 3) % 3 = N / 3^(N.factorization 3) % 3 →
    let x := C / Nat.gcd C N
    IsSquare x → Odd x → ¬ 3 ∣ x → h.Coprime x → C * sigma 1 x ≠ N * x

/-- Otherwise the multiplier determines the number of split primes and the tail. -/
def H2 : Prop := ∀ h : ℕ, Odd h → (∀ p ∈ h.primeFactors, p = 3 ∨ h.factorization p ≠ 2) →
    let C := sigma 1 h
    let j := (C.primeFactors.filter (fun p => p%3=2 ∧ p^2 ∣ C)).card
    ∀ K : ℕ, 2 ≤ K → K^5*h^6 ≤ C^6*(6*h.factorization 3+3)*(6*j+1) →
    let N := K*h
    C.factorization 2 = N.factorization 2 → C.factorization 3 < N.factorization 3 →
    C / 3^(C.factorization 3) % 3 = N / 3^(N.factorization 3) % 3 →
    let a := N.factorization 3 - C.factorization 3
    N^6 ≤ C^6*(6*a+1)*(6*j+1) →
    let f := fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p
    let t := f^[a+j] 1
    Squarefree t → Odd t → ¬ 3 ∣ t → h.Coprime t →
    (t.primeFactors.filter (fun p => p%3=1)).card = a → C * sigma 1 (t^2) ≠ N * t^2

theorem main : H1 → H2 → OMA.R_oeis_a229088_R2.H2 := by
  rintro one two n hn odd ⟨K,eq⟩
  have hk : 2 ≤ K := by
    have hlt := lower128 hn
    rw [eq] at hlt
    by_contra! h
    exact hlt.not_ge ((Nat.mul_le_mul_left n (show K ≤ 1 by omega)).trans_eq (mul_one n))
  obtain ⟨h,t,hh,ht,h3,hc,rfl,hcore,_⟩ := split127 odd.pos
  have oh := odd.of_dvd_nat (dvd_mul_right h (t^2))
  have ot := odd.of_dvd_nat (show t ∣ h*t^2 by rw [sq]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  let C := sigma 1 h
  let N := K*h
  let a := (t.primeFactors.filter (fun p => p%3=1)).card
  let b := (t.primeFactors.filter (fun p => ¬p%3=1)).card
  let j := (C.primeFactors.filter (fun p => p%3=2 ∧ p^2 ∣ C)).card
  have he : C * sigma 1 (t^2) = N * t^2 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right 2),mul_comm _ K,← mul_assoc] at eq
    exact eq
  have hC := sigma_pos 1 h hh.ne'
  have hN : 0 < N := mul_pos (by omega) hh
  obtain ⟨d2,d3,res⟩ := digits128 ht ot h3 hC hN he
  change C.factorization 3 + a = N.factorization 3 at d3
  have hb : b ≤ j := card_le_card (inert127 ht h3 hC he)
  have hratio : N^6 ≤ C^6*(6*a+1)*(6*b+1) := ratio128 ot h3 he
  have ub := hratio.trans (Nat.mul_le_mul_left _ (show 6*b+1 ≤ 6*j+1 by omega))
  by_cases ha : a=0
  · rw [ha,mul_zero,zero_add,mul_one] at ub
    rw [ha,add_zero] at d3
    unfold N at ub
    rw [mul_pow] at ub
    have test := one h oh hcore K hk ub d2 d3 res
    dsimp only at test
    rw [direct128 ht h3 hC hN he ha] at test
    exact test ⟨t,sq t⟩ ot.pow (fun d => h3 (Nat.prime_three.dvd_of_dvd_pow d)) (hc.pow_right 2) he
  have cap := cut128 (K:=K) (h:=h) (a:=a) (by omega) hh (by change a ≤ N.factorization 3;omega) hb hratio
  have hdiff : N.factorization 3 - C.factorization 3 = a := by omega
  have test := two h oh hcore K hk cap d2 (show C.factorization 3 < N.factorization 3 by omega) res
  dsimp only at test
  rw [hdiff] at test
  have ab : a+b = t.primeFactors.card := card_filter_add_card_filter_not _
  have recov := recover_tail ht h3 hN he (show t.primeFactors.card ≤ a+j by omega)
  rw [recov] at test
  exact test ub ht ot h3 hc rfl he

end OMA.R_oeis_a229088_R2_H2_R1

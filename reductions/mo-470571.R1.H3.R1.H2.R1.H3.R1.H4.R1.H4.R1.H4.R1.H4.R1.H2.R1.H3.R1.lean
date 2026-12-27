import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
open scoped BigOperators ArithmeticFunction
open Polynomial

private def correction (n : ℕ) : ℚ := 1 - (1 / 2 : ℚ) ^ n
private noncomputable def normalized (n : ℕ) : ℚ :=
  (cyclotomic n ℚ).eval 2 / 2 ^ n.totient

private lemma correction_pos {n : ℕ} (hn : 0 < n) : 0 < correction n := by
  unfold correction
  exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')

private lemma correction_le_one (n : ℕ) : correction n ≤ 1 := by
  unfold correction
  exact sub_le_self _ (by positivity)

private lemma correction_product (n : ℕ) (hn : 0 < n) :
    normalized n =
      ∏ x ∈ n.divisorsAntidiagonal, correction x.2 ^ ArithmeticFunction.moebius x.1 := by
  symm
  apply (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (f := normalized) (g := correction) (fun n _ => by
      unfold normalized
      exact div_ne_zero (cyclotomic_pos' n (by norm_num : (1 : ℚ) < 2)).ne'
        (by positivity))
    (fun _ hn => (correction_pos hn).ne')).mp _ n hn
  intro j hj
  have he := congrArg (eval (2 : ℚ)) (prod_cyclotomic_eq_X_pow_sub_one hj ℚ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at he
  unfold normalized correction
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Nat.sum_totient, he, one_div_pow]
  field_simp

private lemma tail_product (n : ℕ) :
    (1 / 2 : ℚ) + (1 / 2 : ℚ) ^ (n + 1) ≤
      ∏ i ∈ Finset.range n, correction (i + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hB : (1 / 2 : ℚ) + (1 / 2 : ℚ) ^ (n + 1) ≤ 1 := by
      rw [pow_succ]
      have h := pow_le_one₀ (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num) (n := n)
      linarith
    have hnon : 0 ≤ (1 / 2 : ℚ) ^ (n + 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hB hnon
    calc
      _ ≤ ((1 / 2 : ℚ) + (1 / 2 : ℚ) ^ (n + 1)) * correction (n + 2) := by
        unfold correction
        rw [show n + 1 + 1 = n + 2 by omega]
        have hx : (1 / 2 : ℚ) ^ (n + 2) = (1 / 2 : ℚ) ^ (n + 1) * (1 / 2) := by
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
        linarith only [hmul, hx]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (correction_pos (by omega)).le

private lemma correction_range (n : ℕ) (hn : 0 < n) :
    (1 / 4 : ℚ) ≤ ∏ i ∈ Finset.range n, correction (i + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Finset.prod_range_succ']
  have h := tail_product j
  have hj : (1 / 2 : ℚ) ≤ ∏ i ∈ Finset.range j, correction (i + 1 + 1) := by
    simp only [Nat.add_assoc] 
    have hp : 0 ≤ (1 / 2 : ℚ) ^ (j + 1) := by positivity
    linarith
  norm_num [correction] at *
  nlinarith

private lemma cyclotomic_lower (n : ℕ) (hn : 0 < n) :
    (2 : ℚ) ^ n.totient / 4 ≤ (cyclotomic n ℚ).eval 2 := by
  have hnorm : (1 / 4 : ℚ) ≤ normalized n := by
    classical
    let s := (Finset.range n).image fun i => i + 1
    let t := n.divisorsAntidiagonal.image Prod.snd
    have hts : t ⊆ s := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
      have hd := Nat.snd_mem_divisors_of_mem_antidiagonal hx
      have hpos := Nat.pos_of_mem_divisors hd
      have hle := Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1
      exact Finset.mem_image.mpr ⟨x.2 - 1, Finset.mem_range.mpr (by omega), by omega⟩
    have hprod_s : (1 / 4 : ℚ) ≤ ∏ j ∈ s, correction j := by
      unfold s
      rw [Finset.prod_image (fun i _ j _ h => by omega)]
      exact correction_range n hn
    have hprod_t : (∏ j ∈ s, correction j) ≤ ∏ j ∈ t, correction j := by
      apply Finset.prod_le_prod_of_subset_of_le_one hts
      · intro j hj
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
        exact (correction_pos (by omega)).le
      · intro j _ _
        exact correction_le_one _
    have hinj : Set.InjOn Prod.snd (↑n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      have hxe := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hye := (Nat.mem_divisorsAntidiagonal.mp hy).1
      have hpos := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
      apply Prod.ext _ hxy
      rw [← hxy] at hye
      exact Nat.eq_of_mul_eq_mul_right hpos (hxe.trans hye.symm)
    rw [correction_product n hn]
    refine hprod_s.trans (hprod_t.trans ?_)
    unfold t
    rw [Finset.prod_image (fun x hx y hy => hinj hx hy)]
    apply Finset.prod_le_prod
    · intro x hx
      exact (correction_pos (Nat.pos_of_mem_divisors
        (Nat.snd_mem_divisors_of_mem_antidiagonal hx))).le
    · intro x hx
      have hp := correction_pos (Nat.pos_of_mem_divisors
        (Nat.snd_mem_divisors_of_mem_antidiagonal hx))
      have hl := correction_le_one x.2
      rcases ArithmeticFunction.moebius_eq_or x.1 with h | h | h
      · simpa [h] using hl
      · simp [h]
      · rw [h, zpow_neg, zpow_one]
        exact hl.trans (one_le_inv₀ hp |>.mpr hl)
  unfold normalized at hnorm
  have h := (le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ n.totient)).mp hnorm
  linarith
private def p (m : ℕ) : ℕ := (2 * m) ^ 4 + 1

private noncomputable def phi (k : ℕ) : ℤ :=
  Polynomial.eval 2 (Polynomial.cyclotomic (8 * k) ℤ)

private lemma cyclotomic_totient_bound (k : ℕ) (hk : Odd k) (hkpos : 0 < k) :
    (2 : ℚ) ^ (4 * k.totient) / 4 ≤ (phi k : ℚ) := by
  have ht : (8 * k).totient = 4 * k.totient := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, Nat.totient_mul (hk.coprime_two_left.pow_left 3)]
    have h8 : Nat.totient (2 ^ 3) = 4 := by decide +kernel
    rw [h8]
  have h := cyclotomic_lower (8 * k) (by omega)
  rw [ht] at h
  have he := Polynomial.cyclotomic.eval_apply (2 : ℤ) (8 * k) (Int.castRingHom ℚ)
  simpa [phi] using h.trans_eq (by simpa using he)

private lemma small_cofactor_ratio (m k r : ℕ) (hk : Odd k) (hkpos : 0 < k)
    (hr : r < p m) (hpow : p m ^ 2 < 2 ^ k)
    (hphi : phi k = (p m : ℤ) ^ 2 * r) :
    8 * k.totient < 3 * k + 4 := by
  have hp : 0 < (p m : ℚ) := by unfold p; positivity
  have h := cyclotomic_totient_bound k hk hkpos
  rw [hphi] at h
  push_cast at h
  have hrQ : (r : ℚ) < p m := by exact_mod_cast hr
  have hpowQ : (p m : ℚ) ^ 2 < (2 : ℚ) ^ k := by exact_mod_cast hpow
  have h1 : (2 : ℚ) ^ (4 * k.totient) < 4 * (p m : ℚ) ^ 3 := by
    have hj := mul_lt_mul_of_pos_left hrQ (pow_pos hp 2)
    linarith [show (p m : ℚ) ^ 3 = (p m : ℚ) ^ 2 * p m by ring]
  have h2 : (2 : ℚ) ^ (8 * k.totient) < (2 : ℚ) ^ (3 * k + 4) := by
    calc
      _ = ((2 : ℚ) ^ (4 * k.totient)) ^ 2 := by
        rw [← pow_mul, show 4 * k.totient * 2 = 8 * k.totient by omega]
      _ < (4 * (p m : ℚ) ^ 3) ^ 2 := pow_lt_pow_left₀ h1 (by positivity) (by decide)
      _ = 16 * ((p m : ℚ) ^ 2) ^ 3 := by ring
      _ < 16 * ((2 : ℚ) ^ k) ^ 3 := by
        exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hpowQ (by positivity) (by decide))
          (by norm_num)
      _ = _ := by rw [← pow_mul, mul_comm k, pow_add]; norm_num [mul_comm]
  have h3 : (2 : ℕ) ^ (8 * k.totient) < 2 ^ (3 * k + 4) := by exact_mod_cast h2
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3

private lemma prod_support_lower (s t : Finset ℕ) (g : ℕ → ℚ)
    (hg0 : ∀ j, 0 ≤ g j) (hg1 : ∀ j, g j ≤ 1) (hgout : ∀ j ∉ t, g j = 1) :
    (∏ j ∈ t, g j) ≤ ∏ j ∈ s, g j := by
  classical
  calc
    _ ≤ ∏ j ∈ s ∩ t, g j :=
      Finset.prod_le_prod_of_subset_of_le_one Finset.inter_subset_right
        (fun j _ => hg0 j) (fun j _ _ => hg1 j)
    _ = _ := Finset.prod_subset Finset.inter_subset_left (by
      intro j hs hst
      exact hgout j fun ht => hst (Finset.mem_inter.mpr ⟨hs, ht⟩))

private lemma lower_product_of_five (s : Finset ℕ) (hc : s.card ≤ 5)
    (hodd : ∀ a ∈ s, a.Prime ∧ a ≠ 2) :
    (384 / 1001 : ℚ) ≤ ∏ a ∈ s, (1 - (a : ℚ)⁻¹) := by
  classical
  let small : Finset ℕ := {3, 5, 7, 11, 13}
  let f (s : ℕ) : ℚ := 1 - (s : ℚ)⁻¹
  let g (s : ℕ) : ℚ :=
    if s = 3 then 17 / 24 else if s = 5 then 17 / 20 else if s = 7 then 51 / 56
    else if s = 11 then 85 / 88 else if s = 13 then 51 / 52 else 1
  have hg0 (s : ℕ) : 0 ≤ g s := by unfold g; split_ifs <;> norm_num
  have hg1 (s : ℕ) : g s ≤ 1 := by unfold g; split_ifs <;> norm_num
  have hgout (s : ℕ) (hs : s ∉ small) : g s = 1 := by
    have hn : s ≠ 3 ∧ s ≠ 5 ∧ s ≠ 7 ∧ s ≠ 11 ∧ s ≠ 13 := by simpa [small] using hs
    simp [g, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2]
  have hpoint (a : ℕ) (ha : a ∈ s) : (16 / 17 : ℚ) * g a ≤ f a := by
    obtain ⟨hprime, hs2⟩ := hodd a ha
    by_cases hs17 : 17 ≤ a
    · have hn : (17 : ℚ) ≤ a := by exact_mod_cast hs17
      have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 17) hn
      rw [hgout a (by simp [small]; omega), mul_one]
      unfold f
      linarith
    · interval_cases a <;> norm_num [f, g] at *
  have hp := Finset.prod_le_prod
    (fun a (_ : a ∈ s) =>
      mul_nonneg (by norm_num : (0 : ℚ) ≤ 16 / 17) (hg0 a)) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hp
  have hgsub := prod_support_lower s small g hg0 hg1 hgout
  have hsmall : (∏ s ∈ small, g s) =
      (17 / 24 : ℚ) * (17 / 20) * (51 / 56) * (85 / 88) * (51 / 52) := by
    norm_num [small, g, Finset.prod_insert]
  have hcount : (16 / 17 : ℚ) ^ 5 ≤ (16 / 17 : ℚ) ^ s.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  change (384 / 1001 : ℚ) ≤ ∏ a ∈ s, f a
  calc
    _ ≤ (16 / 17 : ℚ) ^ 5 * (∏ a ∈ small, g a) := by rw [hsmall]; norm_num
    _ ≤ (16 / 17 : ℚ) ^ s.card * (∏ a ∈ s, g a) :=
      mul_le_mul hcount hgsub (Finset.prod_nonneg (fun a _ => hg0 a)) (by positivity)
    _ ≤ _ := hp

private lemma factors_are_odd_primes (k : ℕ) (hk : Odd k) :
    ∀ a ∈ k.primeFactors, Nat.Prime a ∧ a ≠ 2 := by
  intro a ha
  have ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp ha
  exact ⟨hprime, fun he => hk.not_two_dvd_nat (he ▸ hdvd)⟩

private lemma totient_ratio_lt (k : ℕ) (hkbig : 15015 ≤ k)
    (h : 8 * k.totient < 3 * k + 4) :
    (∏ a ∈ k.primeFactors, (1 - (a : ℚ)⁻¹)) < 3751 / 10000 := by
  have hk : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  apply (lt_of_mul_lt_mul_left · (le_of_lt hk))
  rw [← Nat.totient_eq_mul_prod_factors]
  have hq : (8 : ℚ) * k.totient < 3 * (k : ℚ) + 4 := by exact_mod_cast h
  have hkq : (15015 : ℚ) ≤ k := by exact_mod_cast hkbig
  linarith

private lemma six_factors_of_ratio (k : ℕ) (hk : Odd k) (hkbig : 15015 ≤ k)
    (h : 8 * k.totient < 3 * k + 4) : 6 ≤ k.primeFactors.card := by
  by_contra! hc
  have hl := lower_product_of_five k.primeFactors (by omega) (factors_are_odd_primes k hk)
  have hu := totient_ratio_lt k hkbig h
  linarith

private def smallPrimes : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43}

private lemma small_factors_of_six (k : ℕ) (hk : Odd k) (hkbig : 15015 ≤ k)
    (h : 8 * k.totient < 3 * k + 4) (hc : k.primeFactors.card = 6) :
    k.primeFactors ⊆ smallPrimes := by
  intro a ha
  obtain ⟨hprime, ha2⟩ := factors_are_odd_primes k hk a ha
  have hl : a < 47 := by
    by_contra! h47
    let f (s : ℕ) : ℚ := 1 - (s : ℚ)⁻¹
    have hc' : (k.primeFactors.erase a).card ≤ 5 := by
      rw [Finset.card_erase_of_mem ha, hc]
    have hprod : (384 / 1001 : ℚ) ≤ ∏ j ∈ k.primeFactors.erase a, f j :=
      lower_product_of_five _ hc' (fun j hj => factors_are_odd_primes k hk j
        (Finset.mem_of_mem_erase hj))
    have h47q : (47 : ℚ) ≤ a := by exact_mod_cast h47
    have hfa : (46 / 47 : ℚ) ≤ f a := by
      have hle := inv_anti₀ (by norm_num : (0 : ℚ) < 47) h47q
      unfold f
      linarith
    have hlarge := mul_le_mul hfa hprod
      (by norm_num : (0 : ℚ) ≤ 384 / 1001) (by linarith : 0 ≤ f a)
    rw [Finset.mul_prod_erase _ _ ha] at hlarge
    have hu := totient_ratio_lt k hkbig h
    change (∏ j ∈ k.primeFactors, f j) < 3751 / 10000 at hu
    linarith
  interval_cases a <;> norm_num [smallPrimes] at *

private def requiredPrimes : Finset ℕ := {3, 5, 7, 11}

private lemma required_factors (k : ℕ) (hk : Odd k) (hkbig : 15015 ≤ k)
    (h : 8 * k.totient < 3 * k + 4) (hc : k.primeFactors.card = 6) :
    requiredPrimes ⊆ k.primeFactors := by
  intro a ha
  by_contra haMiss
  let t : Finset ℕ := {3, 5, 7, 11, 13, 17}
  let g (s : ℕ) : ℚ :=
    if s = 3 then 19 / 27 else if s = 5 then 38 / 45 else if s = 7 then 19 / 21
    else if s = 11 then 95 / 99 else if s = 13 then 38 / 39 else if s = 17 then 152 / 153 else 1
  let f (s : ℕ) : ℚ := 1 - (s : ℚ)⁻¹
  have hg0 (s : ℕ) : 0 ≤ g s := by unfold g; split_ifs <;> norm_num
  have hg1 (s : ℕ) : g s ≤ 1 := by unfold g; split_ifs <;> norm_num
  have hgout (s : ℕ) (hs : s ∉ t) : g s = 1 := by
    have hn : s ≠ 3 ∧ s ≠ 5 ∧ s ≠ 7 ∧ s ≠ 11 ∧ s ≠ 13 ∧ s ≠ 17 := by
      simpa [t] using hs
    simp [g, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2]
  have hpoint (s : ℕ) (hs : s ∈ k.primeFactors) : (18 / 19 : ℚ) * g s ≤ f s := by
    obtain ⟨hprime, hs2⟩ := factors_are_odd_primes k hk s hs
    by_cases hs19 : 19 ≤ s
    · have hn : (19 : ℚ) ≤ s := by exact_mod_cast hs19
      have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 19) hn
      rw [hgout s (by simp [t]; omega), mul_one]
      unfold f
      linarith
    · interval_cases s <;> norm_num [f, g] at *
  have hp := Finset.prod_le_prod
    (fun s (_ : s ∈ k.primeFactors) =>
      mul_nonneg (by norm_num : (0 : ℚ) ≤ 18 / 19) (hg0 s)) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_const, hc] at hp
  have hsupport : (∏ j ∈ t.erase a, g j) ≤ ∏ j ∈ k.primeFactors, g j := by
    have he : (∏ j ∈ t.erase a, g j) = ∏ j ∈ k.primeFactors ∪ t.erase a, g j := by
      apply Finset.prod_subset Finset.subset_union_right
      intro j hj hje
      have hjk := (Finset.mem_union.mp hj).resolve_right hje
      exact hgout j (fun hjt => hje (Finset.mem_erase.mpr ⟨fun he => haMiss (he ▸ hjk), hjt⟩))
    rw [he]
    exact Finset.prod_le_prod_of_subset_of_le_one Finset.subset_union_left
      (fun j _ => hg0 j) (fun j _ _ => hg1 j)
  have hmin : (3751 / 10000 : ℚ) ≤ (18 / 19 : ℚ) ^ 6 * (∏ j ∈ t.erase a, g j) := by
    simp [requiredPrimes] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide +kernel
  have hl := hmin.trans ((mul_le_mul_of_nonneg_left hsupport (by positivity)).trans hp)
  exact (not_lt_of_ge hl) (totient_ratio_lt k hkbig h)

private def extraPrimes : Finset ℕ := {13, 17, 19, 23, 29, 31, 37, 41, 43}

private def sixRadicals : Finset ℕ :=
  {255255, 285285, 345345, 435435, 465465, 555555, 615615, 645645, 373065, 451605}

private lemma radical_table :
    (((extraPrimes.powersetCard 2).filter fun (t : Finset ℕ) =>
      (32 / 77 : ℚ) * (∏ a ∈ t, (1 - (a : ℚ)⁻¹)) < 3751 / 10000).image
        fun t => (1155 : ℕ) * ∏ a ∈ t, a) = sixRadicals := by
  decide +kernel

private lemma radical_of_six (k : ℕ) (hk : Odd k) (hkbig : 15015 ≤ k)
    (h : 8 * k.totient < 3 * k + 4) (hc : k.primeFactors.card = 6) :
    (∏ a ∈ k.primeFactors, a) ∈ sixRadicals := by
  classical
  have hreq := required_factors k hk hkbig h hc
  have hall := small_factors_of_six k hk hkbig h hc
  let t := k.primeFactors \ requiredPrimes
  have ht : t ∈ extraPrimes.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro a ha
      have ⟨hak, han⟩ := Finset.mem_sdiff.mp ha
      have ham := hall hak
      simp [requiredPrimes] at han
      simp [smallPrimes] at ham
      simp [extraPrimes]
      tauto
    · unfold t
      rw [Finset.card_sdiff_of_subset hreq, hc]
      decide +kernel
  have hprod : (1155 : ℕ) * (∏ a ∈ t, a) = ∏ a ∈ k.primeFactors, a := by
    unfold t
    rw [show (1155 : ℕ) = ∏ a ∈ requiredPrimes, a by decide +kernel,
      mul_comm, Finset.prod_sdiff hreq]
  have hratio := totient_ratio_lt k hkbig h
  have hpass : (32 / 77 : ℚ) * (∏ a ∈ t, (1 - (a : ℚ)⁻¹)) < 3751 / 10000 := by
    unfold t
    rw [show (32 / 77 : ℚ) = ∏ a ∈ requiredPrimes, (1 - (a : ℚ)⁻¹) by decide +kernel,
      mul_comm, Finset.prod_sdiff hreq]
    exact hratio
  rw [← radical_table, ← hprod]
  apply Finset.mem_image.mpr
  exact ⟨t, Finset.mem_filter.mpr ⟨ht, hpass⟩, rfl⟩

private def certifiedIndices : Finset ℕ := {285285, 373065, 451605, 555555, 615615, 645645}

private def expo (k : ℕ) : ℕ := if k % 4 = 1 then k + 1 else k - 1

private def offset (m k : ℕ) : ℕ :=
  if k % 4 = 1 then m * (p m + 4) else m ^ 3 * (3 * p m + 4)

private def signedOffset (m k : ℕ) : ℤ :=
  if (m / 2 + k / 4) % 2 = 0 then offset m k else -(offset m k : ℤ)

private def liftDifference (m k : ℕ) : ℤ := 2 ^ expo k - signedOffset m k

private def Dual (m k : ℕ) : Prop :=
  if m % 4 = 1 then
    orderOf (m : ZMod (p m)) = k ∧ (4 * m ^ k + k * p m) % p m ^ 2 = 4
  else
    orderOf (m : ZMod (p m)) = 2 * k ∧ (4 * m ^ k + 4) % p m ^ 2 = k * p m

private noncomputable def cofactorResidue (k : ℕ) : ℕ := by
  classical
  exact if Squarefree k then (if Even k.primeFactors.card then 241 else 465) else 225

private structure SmallCofactor (m k r : ℕ) (q : ℤ) : Prop where
  m_odd : Odd m
  prime : (p m).Prime
  k_odd : Odd k
  totient_large : 80 ≤ k.totient
  k_dvd : k ∣ m ^ 4
  order_two : orderOf (2 : ZMod (p m)) = 8 * k
  dual_congruence : Dual m k
  order_bound : (if k % 4 = 1 then 3 * p m ^ 2 else p m ^ 2) < 2 ^ k
  cyclotomic_quotient : phi k = (p m : ℤ) ^ 2 * r
  scaled_cyclotomic_bound : (2 : ℕ) ^ (4 * k.totient) ≤ 4 * p m ^ 2 * r
  c_large : 1000000 ≤ r
  c_bound : (15 : ℤ) ^ k.totient < (r : ℤ) * (2 : ℤ) ^ k
  power_quotient : liftDifference m k = (p m : ℤ) ^ 2 * q
  q_pos : 0 < q
  q_mod_256 : q % 256 = (-225 * signedOffset m k) % 256
  q_mod_p_minus_one_sq :
    q ≡ (3 - 2 * (p m : ℤ)) * liftDifference m k [ZMOD ((p m : ℤ) - 1) ^ 2]
  prime_r : r.Prime
  half_order : 16 * k ∣ r - 1
  exact_order : orderOf (2 : ZMod r) = 8 * k
  remainder : r % 512 = cofactorResidue k
  no_order_lift : ¬ ((r : ℤ) ^ 2 ∣ (2 : ℤ) ^ (8 * k) - 1)
  small_order_exclusion : ∀ s : ℕ, s.Prime → s < p m → s < r →
    orderOf (2 : ZMod s) ≠ ordCompl[s] (8 * k)

private lemma cofactor_gt_certificate (m k r : ℕ) (hk : Odd k) (hkpos : 0 < k)
    (hlarge : k + 54 ≤ 4 * k.totient) (hpow : p m ^ 2 < 2 ^ k)
    (hphi : phi k = (p m : ℤ) ^ 2 * r) : (2 : ℕ) ^ 52 < r := by
  by_contra! hle
  have h := cyclotomic_totient_bound k hk hkpos
  rw [hphi] at h
  push_cast at h
  have hmono : (2 : ℚ) ^ (k + 54) ≤ 2 ^ (4 * k.totient) :=
    pow_le_pow_right₀ (by norm_num) hlarge
  have hpowQ : (p m : ℚ) ^ 2 < (2 : ℚ) ^ k := by exact_mod_cast hpow
  have hrQ : (r : ℚ) ≤ (2 : ℚ) ^ 52 := by exact_mod_cast hle
  have hprod : (p m : ℚ) ^ 2 * r < (2 : ℚ) ^ k * (2 : ℚ) ^ 52 := by
    calc
      _ ≤ (p m : ℚ) ^ 2 * (2 : ℚ) ^ 52 := mul_le_mul_of_nonneg_left hrQ (by positivity)
      _ < _ := mul_lt_mul_of_pos_right hpowQ (by positivity)
  rw [pow_add, show (2 : ℚ) ^ 54 = 4 * (2 : ℚ) ^ 52 by norm_num] at hmono
  linarith only [hmono, h, hprod, show
    (2 : ℚ) ^ k * (4 * (2 : ℚ) ^ 52) = 4 * ((2 : ℚ) ^ k * (2 : ℚ) ^ 52) by ring]

-- The six fixed indices have small prime divisors of exact order 8 * k.
def H1 : Prop :=
  ∀ k : ℕ, k ∈ certifiedIndices →
    k + 54 ≤ 4 * k.totient ∧
      ∃ s : ℕ, s.Prime ∧ 8 * k < s ∧ s ≤ 2 ^ 52 ∧ orderOf (2 : ZMod s) = 8 * k

-- With six factors and a squarefree index, only four fixed indices remain.
def H2 : Prop :=
  ∀ (m k r : ℕ) (q : ℤ), 125000 < m → 15015 ≤ k → r < p m →
    8 * k.totient < 3 * k + 4 → k.primeFactors.card = 6 → Squarefree k →
    (k = 255255 ∨ k = 345345 ∨ k = 435435 ∨ k = 465465) →
    SmallCofactor m k r q → False

-- A nonsquarefree index with six factors has one of ten radicals.
def H3 : Prop :=
  ∀ (m k r : ℕ) (q : ℤ), 125000 < m → 15015 ≤ k → r < p m →
    8 * k.totient < 3 * k + 4 → k.primeFactors.card = 6 → ¬ Squarefree k →
    (∏ a ∈ k.primeFactors, a) ∈ sixRadicals → SmallCofactor m k r q → False

def H4 : Prop :=
  ∀ (m k r : ℕ) (q : ℤ), 125000 < m → 15015 ≤ k → r < p m →
    8 * k.totient < 3 * k + 4 → 7 ≤ k.primeFactors.card → SmallCofactor m k r q → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3 h4 m k r q hm hk hr _ _ _ hkbig h
  obtain ⟨hInput, hrPrime, hrHalf, hrOrder, hrResidue, hrLift, hExclude⟩ := h
  obtain ⟨_, hmOdd, hp, hkOdd, _, ht, hkd, hOrder, hDual, hBound, hPhi,
    hcLarge, hcBound, _, hqEq, hqPos, hq256, hqMod⟩ := hInput
  have hscaled : (2 : ℕ) ^ (4 * k.totient) ≤ 4 * p m ^ 2 * r := by
    have hb := cyclotomic_totient_bound k hkOdd (by omega)
    have hphi : phi k = (p m : ℤ) ^ 2 * r := hPhi
    rw [hphi] at hb
    push_cast at hb
    have hq := (div_le_iff₀ (by norm_num : (0 : ℚ) < 4)).mp hb
    have ht : (2 : ℚ) ^ (4 * k.totient) ≤ 4 * (p m : ℚ) ^ 2 * r := by
      calc
        _ ≤ (p m : ℚ) ^ 2 * r * 4 := hq
        _ = _ := by ring
    exact_mod_cast ht
  have hdata : SmallCofactor m k r q :=
    ⟨hmOdd, hp, hkOdd, ht, hkd, hOrder, hDual, hBound, hPhi, hscaled,
      by exact_mod_cast hcLarge, hcBound, hqEq, hqPos, hq256, hqMod,
      hrPrime, hrHalf, hrOrder, hrResidue, hrLift, hExclude⟩
  have hpow : p m ^ 2 < 2 ^ k := by
    have hb := hdata.order_bound
    split_ifs at hb <;> omega
  have hratio := small_cofactor_ratio m k r hkOdd (by omega) hr hpow hdata.cyclotomic_quotient
  by_cases hcert : k ∈ certifiedIndices
  · obtain ⟨hlarge, s, hs, hsk, hsBound, hsOrder⟩ := h1 k hcert
    have hsR : s < r := hsBound.trans_lt (cofactor_gt_certificate m k r hkOdd (by omega)
      hlarge hpow hdata.cyclotomic_quotient)
    have hnot : ¬ s ∣ 8 * k := by
      intro hd
      have := Nat.le_of_dvd (show 0 < 8 * k by omega) hd
      omega
    have hcompl : ordCompl[s] (8 * k) = 8 * k :=
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hs).mpr (Or.inr hnot)
    exact hExclude s hs (hsR.trans hr) hsR (hsOrder.trans hcompl.symm)
  have hcount := six_factors_of_ratio k hkOdd hkbig hratio
  by_cases he : k.primeFactors.card = 6
  · have hrad := radical_of_six k hkOdd hkbig hratio he
    by_cases hsf : Squarefree k
    · rw [Nat.prod_primeFactors_of_squarefree hsf] at hrad
      have hleft := Finset.mem_sdiff.mpr ⟨hrad, hcert⟩
      rw [show sixRadicals \ certifiedIndices =
        ({255255, 345345, 435435, 465465} : Finset ℕ) by decide +kernel] at hleft
      exact h2 m k r q hm hkbig hr hratio he hsf (by simpa using hleft) hdata
    · exact h3 m k r q hm hkbig hr hratio he hsf hrad hdata
  · exact h4 m k r q hm hkbig hr hratio (by omega) hdata

end OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1

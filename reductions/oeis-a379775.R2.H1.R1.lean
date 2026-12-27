import OMAReductions.R_oeis_a379775_R2

/-!
# Reduction of oeis-a379775.R2.H1 via CRT, Dirichlet orthogonality, and Abel summation

For any finite set `S` of odd primes, let `M = ∏ q ∈ S, q`. This reduction proves unconditionally:
1. `card_good_residues`: the set `A = {a ∈ ZMod M | IsUnit a ∧ IsUnit (2 * a - 1)}` has cardinality
   `∏ q ∈ S, (q - 2)`, while `Nat.totient M = ∏ q ∈ S, (q - 1)`.
2. `indicator_eq_char_sum`: by Dirichlet character orthogonality, for every prime `p ∉ S`,
   `1_{p ∈ A} = |A| / φ(M) + φ(M)⁻¹ * ∑_{χ ≠ 1} (∑_{a ∈ A} χ(a)⁻¹) * χ(p)`.
3. `norm_sum_prime_log_le_of_vonMangoldt`: bounding the prime-power tail `∑_{e ≥ 2} log p / p^e`
   converts a uniform bound on `∑_{k < n} χ(k) Λ(k) / k` into a uniform bound on
   `∑_{p < n, p.Prime} χ(p) log p / p`.
4. `norm_sum_prime_recip_le_of_log`: Abel summation with `1 / log k` converts a uniform bound on
   `∑_{p < n, p.Prime} χ(p) log p / p` into a uniform bound on `∑_{p < n, p.Prime} χ(p) / p`.

This reduces `oeis-a379775.R2.H1` strictly to the classical Mertens-Dirichlet von Mangoldt bound
for odd squarefree moduli, split into real quadratic nonprincipal characters (`H1`) and complex
non-quadratic characters (`H2`).
-/

namespace OMA.R_oeis_a379775_R2_H1_R1

open Finset ArithmeticFunction
open scoped Classical

private def goodSet (M : ℕ) [NeZero M] : Finset (ZMod M) :=
  univ.filter fun a => IsUnit a ∧ IsUnit (2 * a - 1)

private lemma card_goodSet_prime (q : ℕ) [NeZero q] (hq : q.Prime) (hq2 : 2 < q) :
    (goodSet q).card = q - 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have hne : (0 : ZMod q) ≠ (2 : ZMod q)⁻¹ := by
    intro h
    have h2 : (2 : ZMod q) ≠ 0 := by
      intro h0
      have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
      have := Nat.le_of_dvd (by decide) hd
      omega
    have := congrArg (fun x : ZMod q => 2 * x) h
    simp [mul_inv_cancel₀ h2] at this
  have hmem : ∀ a : ZMod q, a ∈ goodSet q ↔ a ≠ 0 ∧ a ≠ (2 : ZMod q)⁻¹ := by
    intro a
    simp only [goodSet, mem_filter, mem_univ, true_and, isUnit_iff_ne_zero]
    have h2 : (2 : ZMod q) ≠ 0 := by
      intro h0
      have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
      have := Nat.le_of_dvd (by decide) hd
      omega
    constructor
    · rintro ⟨ha0, h2a⟩
      refine ⟨ha0, ?_⟩
      intro heq
      apply h2a
      rw [heq, mul_inv_cancel₀ h2, sub_self]
    · rintro ⟨ha0, hne'⟩
      refine ⟨ha0, ?_⟩
      intro hsub
      apply hne'
      have h1 : 2 * a = 1 := sub_eq_zero.mp hsub
      calc
        a = (2 : ZMod q)⁻¹ * (2 * a) := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
        _ = (2 : ZMod q)⁻¹ * 1 := by rw [h1]
        _ = (2 : ZMod q)⁻¹ := mul_one _
  have heq_set : goodSet q = (univ.erase (0 : ZMod q)).erase (2 : ZMod q)⁻¹ := by
    ext a
    simp [hmem a, and_comm]
  rw [heq_set, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  omega

private lemma card_goodSet_mul {m n : ℕ} [NeZero m] [NeZero n] (hcop : m.Coprime n) :
    (goodSet (m * n)).card = (goodSet m).card * (goodSet n).card := by
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  have hbij : (goodSet (m * n)).card = (goodSet m ×ˢ goodSet n).card := by
    refine card_bij (fun a _ => e a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨h1, h2⟩ := (mem_filter.mp ha).2
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩,
        mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
      · exact (h1.map e.toRingHom).map (RingHom.fst _ _)
      · have : (2 * (e a).1 - 1) = (e (2 * a - 1)).1 := by simp [map_sub, map_mul, map_ofNat, map_one]
        rw [this]
        exact (h2.map e.toRingHom).map (RingHom.fst _ _)
      · exact (h1.map e.toRingHom).map (RingHom.snd _ _)
      · have : (2 * (e a).2 - 1) = (e (2 * a - 1)).2 := by simp [map_sub, map_mul, map_ofNat, map_one]
        rw [this]
        exact (h2.map e.toRingHom).map (RingHom.snd _ _)
    · intro a1 _ a2 _ h
      exact e.injective h
    · rintro ⟨x, y⟩ hxy
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      obtain ⟨hx1, hx2⟩ := (mem_filter.mp hx).2
      obtain ⟨hy1, hy2⟩ := (mem_filter.mp hy).2
      refine ⟨e.symm (x, y), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, e.apply_symm_apply _⟩
      · exact (Prod.isUnit_iff.mpr ⟨hx1, hy1⟩).map e.symm.toRingHom
      · have : 2 * e.symm (x, y) - 1 = e.symm (2 * x - 1, 2 * y - 1) := by
          apply e.injective
          rw [e.apply_symm_apply, map_sub, map_mul, map_ofNat, map_one, e.apply_symm_apply]
          rfl
        rw [this]
        exact (Prod.isUnit_iff.mpr ⟨hx2, hy2⟩).map e.symm.toRingHom
  rw [hbij, card_product]

private lemma card_goodSet_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 2 < q) :
    letI : NeZero (∏ q ∈ S, q) := ⟨(prod_pos fun q hq => (hS q hq).1.pos).ne'⟩
    (goodSet (∏ q ∈ S, q)).card = ∏ q ∈ S, (q - 2) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    change (goodSet 1).card = 1
    decide
  | @insert q T hqT ih =>
    have hq := hS q (mem_insert_self q T)
    have hT : ∀ r ∈ T, r.Prime ∧ 2 < r := fun r hr => hS r (mem_insert_of_mem hr)
    have : NeZero q := ⟨hq.1.pos.ne'⟩
    have : NeZero (∏ r ∈ T, r) := ⟨(prod_pos fun r hr => (hT r hr).1.pos).ne'⟩
    have : NeZero (∏ r ∈ insert q T, r) := ⟨(prod_pos fun r hr => (hS r hr).1.pos).ne'⟩
    have hcop : q.Coprime (∏ r ∈ T, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      exact (Nat.coprime_primes hq.1 (hT r hr).1).mpr (fun he => hqT (he ▸ hr))
    change (goodSet (∏ r ∈ insert q T, r)).card = ∏ r ∈ insert q T, (r - 2)
    have h1 : (goodSet (q * ∏ r ∈ T, r)).card = (goodSet q).card * (goodSet (∏ r ∈ T, r)).card :=
      card_goodSet_mul hcop
    have hcast : ∀ (m n : ℕ) [NeZero m] [NeZero n], m = n → (goodSet m).card = (goodSet n).card := by
      intro m n _ _ h; subst h; rfl
    rw [hcast _ _ (prod_insert hqT), h1, card_goodSet_prime q hq.1 hq.2, ih hT, prod_insert hqT]

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 2 < q) :
    (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hqT ih =>
    have hq := hS q (mem_insert_self q T)
    have hT : ∀ r ∈ T, r.Prime ∧ 2 < r := fun r hr => hS r (mem_insert_of_mem hr)
    have hcop : q.Coprime (∏ r ∈ T, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      exact (Nat.coprime_primes hq.1 (hT r hr).1).mpr (fun he => hqT (he ▸ hr))
    rw [prod_insert hqT, Nat.totient_mul hcop, Nat.totient_prime hq.1, ih hT, prod_insert hqT]

private lemma odd_prod_primes (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 2 < q) :
    Odd (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => exact odd_one
  | @insert q T hqT ih =>
    have hq := hS q (mem_insert_self q T)
    have hT : ∀ r ∈ T, r.Prime ∧ 2 < r := fun r hr => hS r (mem_insert_of_mem hr)
    rw [prod_insert hqT]
    exact (hq.1.odd_of_ne_two (by omega)).mul (ih hT)

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 2 < q) :
    Squarefree (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => exact squarefree_one
  | @insert q T hqT ih =>
    have hq := hS q (mem_insert_self q T)
    have hT : ∀ r ∈ T, r.Prime ∧ 2 < r := fun r hr => hS r (mem_insert_of_mem hr)
    have hcop : q.Coprime (∏ r ∈ T, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      exact (Nat.coprime_primes hq.1 (hT r hr).1).mpr (fun he => hqT (he ▸ hr))
    rw [prod_insert hqT, Nat.squarefree_mul hcop]
    exact ⟨hq.1.squarefree, ih hT⟩

private lemma isUnit_zmod_prod_iff (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 2 < q) (k : ℕ) :
    IsUnit (k : ZMod (∏ q ∈ S, q)) ↔ ∀ q ∈ S, ¬ q ∣ k := by
  rw [ZMod.isUnit_iff_coprime]
  constructor
  · intro hc q hq hd
    have hqM : q ∣ ∏ r ∈ S, r := dvd_prod_of_mem _ hq
    have := Nat.dvd_gcd hd hqM
    rw [hc.gcd_eq_one] at this
    exact (hS q hq).1.not_dvd_one this
  · intro hnd
    refine Nat.Coprime.prod_right fun q hq => ?_
    exact ((hS q hq).1.coprime_iff_not_dvd.mpr (hnd q hq)).symm

private lemma mem_goodSet_of_prime (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 2 < q)
    [NeZero (∏ q ∈ S, q)]
    {x : ℕ} (hx : x.Prime) (hxS : x ∉ S) (hnd : ∀ q ∈ S, ¬ q ∣ 2 * x - 1) :
    (x : ZMod (∏ q ∈ S, q)) ∈ goodSet (∏ q ∈ S, q) := by
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · rw [isUnit_zmod_prod_iff S hS x]
    intro q hq hd
    have he := (Nat.prime_dvd_prime_iff_eq (hS q hq).1 hx).mp hd
    exact hxS (he ▸ hq)
  · have hcast : (2 * (x : ZMod (∏ q ∈ S, q)) - 1) = ((2 * x - 1 : ℕ) : ZMod (∏ q ∈ S, q)) := by
      have h1 : 1 ≤ 2 * x := by have := hx.two_le; omega
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast, isUnit_zmod_prod_iff S hS (2 * x - 1)]
    exact hnd

private lemma summable_prime_power_tail :
    Summable (fun p : ℕ => if 2 ≤ p then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) := by
  have hsum : Summable (fun p : ℕ => 4 / ((p : ℝ) ^ ((3 : ℝ) / 2))) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 4
  refine Summable.of_nonneg_of_le ?_ ?_ hsum
  · intro p
    split_ifs with hp
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
      have hden : 0 ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      exact div_nonneg hlog hden
    · exact le_rfl
  · intro p
    split_ifs with hp
    · have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
      have hlog_le : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
        have h1 : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt (p : ℝ)) := by
          conv_lhs => rw [← Real.sq_sqrt hp0.le]
          rw [Real.log_pow]
          norm_num
        have h2 : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos hsq_pos
        linarith
      have hpm1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
      have hden_pos : 0 < (p : ℝ) * ((p : ℝ) / 2) := by positivity
      have hle1 : Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
          (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) * ((p : ℝ) / 2)) := by
        apply div_le_div₀ (by positivity) hlog_le hden_pos
        exact mul_le_mul_of_nonneg_left hpm1 hp0.le
      have heq : (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) * ((p : ℝ) / 2)) =
          4 / ((p : ℝ) ^ ((3 : ℝ) / 2)) := by
        have hp32 : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * Real.sqrt (p : ℝ) := by
          rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
            Real.rpow_add hp0, Real.rpow_one]
        rw [hp32]
        field_simp [hp0.ne', hsq_pos.ne']
        rw [Real.sq_sqrt hp0.le]
        ring
      exact hle1.trans_eq heq
    · positivity

private lemma prime_power_tail_bound (n : ℕ) :
    ∑ k ∈ (range n).filter (fun k => ¬ k.Prime), (Λ k : ℝ) / (k : ℝ) ≤
      ∑' p : ℕ, if 2 ≤ p then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
  let g : ℕ → ℝ := fun p => if 2 ≤ p then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  let nonp := (range n).filter (fun k => ¬ k.Prime ∧ Λ k ≠ 0)
  have hdrop : ∑ k ∈ (range n).filter (fun k => ¬ k.Prime), (Λ k : ℝ) / (k : ℝ) =
      ∑ k ∈ nonp, (Λ k : ℝ) / (k : ℝ) := by
    refine (sum_subset ?_ ?_).symm
    · intro k hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1, (mem_filter.mp hk).2.1⟩
    · intro k hk hnk
      have hnp : ¬ k.Prime := (mem_filter.mp hk).2
      have hzero : Λ k = 0 := by
        by_contra hne
        exact hnk (mem_filter.mpr ⟨(mem_filter.mp hk).1, hnp, hne⟩)
      simp [hzero]
  rw [hdrop]
  let P := (range n).filter Nat.Prime
  let E := Icc 2 n
  have hsub : nonp ⊆ (P ×ˢ E).image (fun pe => pe.1 ^ pe.2) := by
    intro k hk
    obtain ⟨hkn, hnp, hΛ⟩ := mem_filter.mp hk
    have hpp : IsPrimePow k := by
      by_contra hnot
      exact hΛ (vonMangoldt_eq_zero_iff.mpr hnot)
    obtain ⟨p, e, hp, he, rfl⟩ := hpp
    have hp' : p.Prime := hp.nat_prime
    have he2 : 2 ≤ e := by
      by_contra hlt
      have : e = 1 := by omega
      subst e
      exact hnp (by simpa using hp')
    have hlt_n : p ^ e < n := mem_range.mp hkn
    have hp_lt : p < n := lt_of_le_of_lt (Nat.le_self_pow (by omega : e ≠ 0) p) hlt_n
    have he_le : e ≤ n := by
      have : e < 2 ^ e := Nat.lt_two_pow_self
      have h2p : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp'.two_le e
      omega
    exact mem_image.mpr ⟨(p, e), mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hp_lt, hp'⟩,
      mem_Icc.mpr ⟨he2, he_le⟩⟩, rfl⟩
  have hnn : ∀ k : ℕ, 0 ≤ (Λ k : ℝ) / (k : ℝ) := fun k =>
    div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg k)
  calc
    ∑ k ∈ nonp, (Λ k : ℝ) / (k : ℝ)
        ≤ ∑ k ∈ (P ×ˢ E).image (fun pe => pe.1 ^ pe.2), (Λ k : ℝ) / (k : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnn k)
    _ ≤ ∑ pe ∈ P ×ˢ E, (Λ (pe.1 ^ pe.2) : ℝ) / ((pe.1 ^ pe.2 : ℕ) : ℝ) := by
          refine sum_image_le_of_nonneg (fun pe _ => hnn _)
    _ = ∑ p ∈ P, ∑ e ∈ E, (Λ (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ) := by
          rw [sum_product]
    _ ≤ ∑ p ∈ P, g p := by
          refine sum_le_sum fun p hp => ?_
          have hp' : p.Prime := (mem_filter.mp hp).2
          have hp2 : 2 ≤ p := hp'.two_le
          have hΛpe : ∀ e ∈ E, Λ (p ^ e) = Real.log (p : ℝ) := fun e he => by
            rw [vonMangoldt_apply_pow (by have := (mem_Icc.mp he).1; omega),
              vonMangoldt_apply_prime hp']
          have hterm : ∑ e ∈ E, (Λ (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ) =
              Real.log (p : ℝ) * ∑ e ∈ E, ((p : ℝ)⁻¹) ^ e := by
            rw [mul_sum]
            refine sum_congr rfl fun e he => ?_
            rw [hΛpe e he, Nat.cast_pow, inv_pow, div_eq_mul_inv]
          rw [hterm]
          simp only [g, if_pos hp2]
          have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
          have hgeom : ∑ e ∈ E, ((p : ℝ)⁻¹) ^ e ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hr0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp0.le
            have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            have hle_sum : ∑ e ∈ E, ((p : ℝ)⁻¹) ^ e ≤ ∑' e : ℕ, ((p : ℝ)⁻¹) ^ (e + 2) := by
              have hshift : ∑ e ∈ E, ((p : ℝ)⁻¹) ^ e =
                  ∑ j ∈ range (n - 1), ((p : ℝ)⁻¹) ^ (j + 2) := by
                by_cases hn2 : n < 2
                · have hE0 : E = ∅ := Icc_eq_empty (by omega)
                  have hR0 : n - 1 = 0 := by omega
                  simp [hE0, hR0]
                · refine sum_bij (fun e _ => e - 2) ?_ ?_ ?_ ?_
                  · intro e he
                    have := mem_Icc.mp he
                    exact mem_range.mpr (by omega)
                  · intro e1 he1 e2 he2 h
                    have := mem_Icc.mp he1
                    have := mem_Icc.mp he2
                    omega
                  · intro j hj
                    have := mem_range.mp hj
                    exact ⟨j + 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro e he
                    have := mem_Icc.mp he
                    congr 1; omega
              rw [hshift]
              exact Summable.sum_le_tsum (range (n - 1)) (fun j _ => pow_nonneg hr0 _)
                ((summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective 2))
            have htsum : ∑' e : ℕ, ((p : ℝ)⁻¹) ^ (e + 2) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
              have hpull : (fun e : ℕ => ((p : ℝ)⁻¹) ^ (e + 2)) =
                  fun e : ℕ => ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ)⁻¹) ^ e := by
                ext e; rw [pow_add, mul_comm]
              rw [hpull, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
              have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
              field_simp [hp0.ne', hpm1]
            exact hle_sum.trans_eq htsum
          have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
          simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hgeom hlog0
    _ ≤ ∑' p : ℕ, g p := by
          refine Summable.sum_le_tsum P (fun p _ => ?_) summable_prime_power_tail
          dsimp only [g]
          split_ifs with hp
          · have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
            exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
          · exact le_rfl

private lemma norm_sum_prime_log_le_of_vonMangoldt {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    {C : ℝ} (hC : ∀ n : ℕ, ‖∑ k ∈ range n, χ (k : ZMod M) * (Λ k : ℂ) / (k : ℂ)‖ ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n : ℕ,
      ‖∑ p ∈ (range n).filter Nat.Prime, χ (p : ZMod M) * (Real.log (p : ℝ) : ℂ) / (p : ℂ)‖ ≤ C' := by
  let T : ℝ := ∑' p : ℕ, if 2 ≤ p then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hT0 : 0 ≤ T := by
    refine tsum_nonneg fun p => ?_
    split_ifs with hp
    · have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
    · exact le_rfl
  refine ⟨C + T, add_nonneg hC0 hT0, fun n => ?_⟩
  let f : ℕ → ℂ := fun k => χ (k : ZMod M) * (Λ k : ℂ) / (k : ℂ)
  have hsplit : ∑ k ∈ range n, f k =
      ∑ k ∈ (range n).filter Nat.Prime, f k + ∑ k ∈ (range n).filter (fun k => ¬ k.Prime), f k :=
    (sum_filter_add_sum_filter_not (range n) Nat.Prime f).symm
  have hprime_eq : ∑ p ∈ (range n).filter Nat.Prime, χ (p : ZMod M) * (Real.log (p : ℝ) : ℂ) / (p : ℂ) =
      ∑ p ∈ (range n).filter Nat.Prime, f p := by
    refine sum_congr rfl fun p hp => ?_
    dsimp only [f]
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have hsub_eq : ∑ p ∈ (range n).filter Nat.Prime, f p =
      ∑ k ∈ range n, f k - ∑ k ∈ (range n).filter (fun k => ¬ k.Prime), f k := by
    rw [hsplit]; ring
  rw [hprime_eq, hsub_eq]
  have htail : ‖∑ k ∈ (range n).filter (fun k => ¬ k.Prime), f k‖ ≤ T := by
    calc
      ‖∑ k ∈ (range n).filter (fun k => ¬ k.Prime), f k‖
          ≤ ∑ k ∈ (range n).filter (fun k => ¬ k.Prime), ‖f k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ (range n).filter (fun k => ¬ k.Prime), (Λ k : ℝ) / (k : ℝ) := by
          refine sum_le_sum fun k _ => ?_
          dsimp only [f]
          rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast,
            Real.norm_of_nonneg vonMangoldt_nonneg]
          have hχ : ‖χ (k : ZMod M)‖ ≤ 1 := by
            by_cases hu : IsUnit (k : ZMod M)
            · have : ‖χ (k : ZMod M)‖ = 1 := by
                have hn : ‖χ (k : ZMod M)‖ ^ M.totient = 1 := by
                  have hpow : (k : ZMod M) ^ M.totient = 1 := by
                    rw [← Nat.cast_pow, ← Nat.cast_one]
                    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
                      (Nat.ModEq.pow_totient ((ZMod.isUnit_iff_coprime k M).mp hu))
                  rw [← norm_pow, ← map_pow, hpow, map_one, norm_one]
                have hpos : 0 < M.totient := Nat.totient_pos.mpr (NeZero.pos M)
                exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp hn
              exact this.le
            · simp [MulChar.map_nonunit _ hu]
          exact div_le_div_of_nonneg_right
            (by simpa using mul_le_mul_of_nonneg_right hχ vonMangoldt_nonneg) (Nat.cast_nonneg k)
      _ ≤ T := prime_power_tail_bound n
  calc
    ‖∑ k ∈ range n, f k - ∑ k ∈ (range n).filter (fun k => ¬ k.Prime), f k‖
        ≤ ‖∑ k ∈ range n, f k‖ + ‖∑ k ∈ (range n).filter (fun k => ¬ k.Prime), f k‖ :=
          norm_sub_le _ _
    _ ≤ C + T := add_le_add (hC n) htail

private lemma norm_sum_prime_recip_le_of_log {M : ℕ} {χ : DirichletCharacter ℂ M}
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ n : ℕ,
      ‖∑ p ∈ (range n).filter Nat.Prime, χ (p : ZMod M) * (Real.log (p : ℝ) : ℂ) / (p : ℂ)‖ ≤ C) :
    ∀ n : ℕ, ‖∑ p ∈ (range n).filter Nat.Prime, χ (p : ZMod M) / (p : ℂ)‖ ≤ C / Real.log 2 := by
  let a : ℕ → ℂ := fun k => if k.Prime then χ (k : ZMod M) * (Real.log (k : ℝ) : ℂ) / (k : ℂ) else 0
  let S : ℕ → ℂ := fun m => ∑ k ∈ range m, a k
  have hS : ∀ m : ℕ, ‖S m‖ ≤ C := fun m => by
    have : S m = ∑ p ∈ (range m).filter Nat.Prime, χ (p : ZMod M) * (Real.log (p : ℝ) : ℂ) / (p : ℂ) := by
      simp [S, a, sum_filter]
    rw [this]; exact hC m
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pos : ∀ k : ℕ, 2 ≤ k → 0 < Real.log (k : ℝ) := fun k hk =>
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hterm : ∀ k : ℕ, (if k.Prime then χ (k : ZMod M) / (k : ℂ) else 0) =
      a k * ((Real.log (k : ℝ))⁻¹ : ℝ) := by
    intro k
    dsimp only [a]
    split_ifs with hk
    · have hl : (Real.log (k : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (hlog_pos k hk.two_le).ne'
      rw [Complex.ofReal_inv]
      field_simp [hl]
    · simp
  have hab : ∀ m : ℕ, 2 ≤ m →
      ∑ k ∈ range (m + 1), a k * ((Real.log (k : ℝ))⁻¹ : ℝ) =
        S (m + 1) * ((Real.log (m : ℝ))⁻¹ : ℝ) +
          ∑ k ∈ Ico 2 m, S (k + 1) * (((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Ico_self, sum_empty, add_zero]
      have h0 : a 0 = 0 := by simp [a, Nat.not_prime_zero]
      have h1 : a 1 = 0 := by simp [a, Nat.not_prime_one]
      have hS3 : S 3 = a 2 := by
        simp [S, sum_range_succ, h0, h1]
      rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, h0, h1, hS3]
      simp
    | succ m hm ih =>
      rw [sum_range_succ, ih, sum_Ico_succ_top (by omega)]
      have hdiff : S (m + 1 + 1) - S (m + 1) = a (m + 1) := by
        simp [S, sum_range_succ]
      rw [← hdiff]
      push_cast
      ring
  intro n
  have heq_sum : ∑ p ∈ (range n).filter Nat.Prime, χ (p : ZMod M) / (p : ℂ) =
      ∑ k ∈ range n, a k * ((Real.log (k : ℝ))⁻¹ : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => hterm k
  rw [heq_sum]
  by_cases hn2 : n ≤ 2
  · have hzero : ∑ k ∈ range n, a k * ((Real.log (k : ℝ))⁻¹ : ℝ) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have : k = 0 ∨ k = 1 := by have := mem_range.mp hk; omega
      rcases this with rfl | rfl <;> simp [a, Nat.not_prime_zero, Nat.not_prime_one]
    rw [hzero, norm_zero]
    exact div_nonneg hC0 hlog2.le
  · let m := n - 1
    have hm : 2 ≤ m := by omega
    have hnm : n = m + 1 := by omega
    rw [hnm, hab m hm]
    have hpos_m : 0 < Real.log (m : ℝ) := hlog_pos m hm
    have htele : ∑ k ∈ Ico 2 m, ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) =
        (Real.log 2)⁻¹ - (Real.log (m : ℝ))⁻¹ := by
      have hgen : ∀ r : ℕ, 2 ≤ r →
          ∑ k ∈ Ico 2 r, ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) =
            (Real.log 2)⁻¹ - (Real.log (r : ℝ))⁻¹ := by
        intro r hr
        induction r, hr using Nat.le_induction with
        | base => simp
        | succ r hr ih =>
          rw [sum_Ico_succ_top (by omega), ih]
          ring
      exact hgen m hm
    calc
      ‖S (m + 1) * ((Real.log (m : ℝ))⁻¹ : ℝ) +
          ∑ k ∈ Ico 2 m, S (k + 1) * (((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)‖
          ≤ ‖S (m + 1) * ((Real.log (m : ℝ))⁻¹ : ℝ)‖ +
            ∑ k ∈ Ico 2 m, ‖S (k + 1) * (((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
      _ ≤ C * (Real.log (m : ℝ))⁻¹ +
          ∑ k ∈ Ico 2 m, C * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
            refine add_le_add ?_ (sum_le_sum fun k hk => ?_)
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos_m.le)]
              exact mul_le_mul_of_nonneg_right (hS (m + 1)) (inv_nonneg.mpr hpos_m.le)
            · have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
              have hlk : 0 < Real.log (k : ℝ) := hlog_pos k hk2
              have hmono : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
                Real.log_le_log (by exact_mod_cast (by omega : 0 < k))
                  (by exact_mod_cast (Nat.le_succ k))
              have hdn : 0 ≤ (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ :=
                sub_nonneg.mpr (inv_anti₀ hlk hmono)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdn]
              exact mul_le_mul_of_nonneg_right (hS (k + 1)) hdn
      _ = C * (Real.log (m : ℝ))⁻¹ + C * ((Real.log 2)⁻¹ - (Real.log (m : ℝ))⁻¹) := by
            rw [← mul_sum, htele]
      _ = C / Real.log 2 := by ring

/-- Mertens-Dirichlet bound for real quadratic nonprincipal characters modulo odd squarefree `M`. -/
def H1 : Prop :=
  ∀ (M : ℕ) [NeZero M], Odd M → Squarefree M →
    ∀ χ : DirichletCharacter ℂ M, χ ≠ 1 → χ ^ 2 = 1 →
      ∃ C : ℝ, ∀ n : ℕ,
        ‖∑ k ∈ range n, χ (k : ZMod M) * (Λ k : ℂ) / (k : ℂ)‖ ≤ C

/-- Mertens-Dirichlet bound for complex non-quadratic characters modulo odd squarefree `M`. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M], Odd M → Squarefree M →
    ∀ χ : DirichletCharacter ℂ M, χ ^ 2 ≠ 1 →
      ∃ C : ℝ, ∀ n : ℕ,
        ‖∑ k ∈ range n, χ (k : ZMod M) * (Λ k : ℂ) / (k : ℂ)‖ ≤ C

theorem main : H1 → H2 → OMA.R_oeis_a379775_R2.H1 := by
  intro hreal hcomplex S hS
  by_cases hEmpty : S = ∅
  · subst S
    refine ⟨0, fun n => ?_⟩
    simp
  let M : ℕ := ∏ q ∈ S, q
  have hMpos : 0 < M := prod_pos fun q hq => (hS q hq).1.pos
  have : NeZero M := ⟨hMpos.ne'⟩
  have hModd : Odd M := odd_prod_primes S hS
  have hMsqf : Squarefree M := squarefree_prod_primes S hS
  have hφ : M.totient = ∏ q ∈ S, (q - 1) := totient_prod_primes S hS
  have hφ_pos : 0 < M.totient := Nat.totient_pos.mpr hMpos
  let A : Finset (ZMod M) := goodSet M
  have hAcard : A.card = ∏ q ∈ S, (q - 2) := card_goodSet_prod S hS
  have hratio : (A.card : ℝ) / (M.totient : ℝ) = ∏ q ∈ S, (1 - 1 / ((q : ℝ) - 1)) := by
    rw [hAcard, hφ, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    refine prod_congr rfl fun q hq => ?_
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hS q hq).2
    have hqm1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have hcast2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
      have : 2 ≤ q := by have := (hS q hq).2; omega
      exact Nat.cast_sub this
    have hcast1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have : 1 ≤ q := by have := (hS q hq).2; omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hcast2, hcast1]
    field_simp [hqm1]
    ring
  have hchar_bound : ∀ χ : DirichletCharacter ℂ M, χ ≠ 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        ‖∑ p ∈ (range n).filter Nat.Prime, χ (p : ZMod M) / (p : ℂ)‖ ≤ C := by
    intro χ hχ1
    have hvm : ∃ C0 : ℝ, ∀ n : ℕ,
        ‖∑ k ∈ range n, χ (k : ZMod M) * (Λ k : ℂ) / (k : ℂ)‖ ≤ C0 := by
      by_cases hsq : χ ^ 2 = 1
      · exact hreal M hModd hMsqf χ hχ1 hsq
      · exact hcomplex M hModd hMsqf χ hsq
    obtain ⟨C0, hC0⟩ := hvm
    obtain ⟨C1, hC1nn, hC1⟩ := norm_sum_prime_log_le_of_vonMangoldt hC0
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact ⟨C1 / Real.log 2, div_nonneg hC1nn hlog2.le, norm_sum_prime_recip_le_of_log hC1nn hC1⟩
  choose Cχ hCχ_nn hCχ using hchar_bound
  let CS : ℝ := ∑ p ∈ S, 1 / (p : ℝ)
  let nonpChars : Finset (DirichletCharacter ℂ M) := univ.filter (fun χ => χ ≠ 1)
  let CErr : ℝ := (M.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ M,
    if h : χ ≠ 1 then ‖∑ a ∈ A, χ a⁻¹‖ * Cχ χ h else 0
  refine ⟨CS + CErr, fun n => ?_⟩
  let Pn := (range n).filter Nat.Prime
  let PnS := Pn.filter (fun x => x ∈ S)
  let PnNotS := Pn.filter (fun x => x ∉ S)
  have hle_split :
      ∑ x ∈ (range n).filter (fun x => x.Prime ∧ ∀ q ∈ S, ¬ q ∣ 2 * x - 1), 1 / (x : ℝ) ≤
        CS + ∑ x ∈ PnNotS.filter (fun x : ℕ => (x : ZMod M) ∈ A), 1 / (x : ℝ) := by
    have h1 : (range n).filter (fun x => x.Prime ∧ ∀ q ∈ S, ¬ q ∣ 2 * x - 1) ⊆
        PnS ∪ PnNotS.filter (fun x : ℕ => (x : ZMod M) ∈ A) := by
      intro x hx
      obtain ⟨hxr, hxp, hnd⟩ := mem_filter.mp hx
      by_cases hxS : x ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hxr, hxp⟩, hxS⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hxr, hxp⟩, hxS⟩,
          mem_goodSet_of_prime S hS hxp hxS hnd⟩)
    calc
      ∑ x ∈ (range n).filter (fun x => x.Prime ∧ ∀ q ∈ S, ¬ q ∣ 2 * x - 1), 1 / (x : ℝ)
          ≤ ∑ x ∈ PnS ∪ PnNotS.filter (fun x : ℕ => (x : ZMod M) ∈ A), 1 / (x : ℝ) :=
            sum_le_sum_of_subset_of_nonneg h1 (fun _ _ _ => by positivity)
      _ = ∑ x ∈ PnS, 1 / (x : ℝ) + ∑ x ∈ PnNotS.filter (fun x : ℕ => (x : ZMod M) ∈ A), 1 / (x : ℝ) := by
            refine sum_union ?_
            exact disjoint_left.mpr fun x hx1 hx2 =>
              (mem_filter.mp (mem_filter.mp hx2).1).2 (mem_filter.mp hx1).2
      _ ≤ CS + ∑ x ∈ PnNotS.filter (fun x : ℕ => (x : ZMod M) ∈ A), 1 / (x : ℝ) := by
            gcongr
            exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2)
              (fun _ _ _ => by positivity)
  have hmain_bound :
      ∑ x ∈ PnNotS.filter (fun x : ℕ => (x : ZMod M) ∈ A), 1 / (x : ℝ) ≤
        CErr + (A.card : ℝ) / (M.totient : ℝ) * ∑ x ∈ Pn, 1 / (x : ℝ) := by
    have hsum_char : (∑ x ∈ PnNotS.filter (fun x : ℕ => (x : ZMod M) ∈ A), (1 : ℂ) / (x : ℂ)) =
        (M.totient : ℂ)⁻¹ * ∑ a ∈ A, ∑ χ : DirichletCharacter ℂ M,
          χ a⁻¹ * ∑ x ∈ PnNotS, χ (x : ZMod M) / (x : ℂ) := by
      have hind : ∀ x ∈ PnNotS,
          (if (x : ZMod M) ∈ A then (1 : ℂ) else 0) =
            (M.totient : ℂ)⁻¹ * ∑ a ∈ A, ∑ χ : DirichletCharacter ℂ M,
              χ a⁻¹ * χ (x : ZMod M) := by
        intro x _
        have hstep : ∀ a ∈ A,
            ∑ χ : DirichletCharacter ℂ M, χ a⁻¹ * χ (x : ZMod M) =
              if a = (x : ZMod M) then (M.totient : ℂ) else 0 := fun a ha =>
          DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (mem_filter.mp (show a ∈ goodSet M from ha)).2.1 (x : ZMod M)
        rw [sum_congr rfl hstep, sum_ite_eq']
        split_ifs with hmem
        · have hne : (M.totient : ℂ) ≠ 0 := by exact_mod_cast hφ_pos.ne'
          field_simp [hne]
        · simp
      rw [sum_filter]
      calc
        ∑ x ∈ PnNotS, (if (x : ZMod M) ∈ A then (1 : ℂ) / (x : ℂ) else 0)
            = ∑ x ∈ PnNotS, (if (x : ZMod M) ∈ A then (1 : ℂ) else 0) / (x : ℂ) := by
                refine sum_congr rfl fun x _ => by split_ifs <;> simp
        _ = ∑ x ∈ PnNotS, ((M.totient : ℂ)⁻¹ * ∑ a ∈ A, ∑ χ : DirichletCharacter ℂ M,
              χ a⁻¹ * χ (x : ZMod M)) / (x : ℂ) := by
                refine sum_congr rfl fun x hx => by rw [hind x hx]
        _ = (M.totient : ℂ)⁻¹ * ∑ a ∈ A, ∑ χ : DirichletCharacter ℂ M,
              χ a⁻¹ * ∑ x ∈ PnNotS, χ (x : ZMod M) / (x : ℂ) := by
                simp_rw [mul_div_assoc, sum_div, mul_sum]
                rw [sum_comm]
                refine sum_congr rfl fun a _ => ?_
                rw [sum_comm]
                refine sum_congr rfl fun χ _ => ?_
                refine sum_congr rfl fun x _ => by ring
    have hsplit_one :
        (M.totient : ℂ)⁻¹ * ∑ a ∈ A, ∑ χ : DirichletCharacter ℂ M,
            χ a⁻¹ * ∑ x ∈ PnNotS, χ (x : ZMod M) / (x : ℂ) =
          (A.card : ℂ) / (M.totient : ℂ) * ∑ x ∈ PnNotS, (1 : ℂ) / (x : ℂ) +
            (M.totient : ℂ)⁻¹ * ∑ χ ∈ nonpChars,
              (∑ a ∈ A, χ a⁻¹) * ∑ x ∈ PnNotS, χ (x : ZMod M) / (x : ℂ) := by
      have hswap : ∑ a ∈ A, ∑ χ : DirichletCharacter ℂ M,
            χ a⁻¹ * ∑ x ∈ PnNotS, χ (x : ZMod M) / (x : ℂ) =
          ∑ χ : DirichletCharacter ℂ M,
            (∑ a ∈ A, χ a⁻¹) * ∑ x ∈ PnNotS, χ (x : ZMod M) / (x : ℂ) := by
        rw [sum_comm]
        refine sum_congr rfl fun χ _ => by rw [sum_mul]
      rw [hswap]
      have h1mem : (1 : DirichletCharacter ℂ M) ∈ (univ : Finset (DirichletCharacter ℂ M)) := mem_univ _
      rw [← add_sum_erase univ _ h1mem]
      have hχ1 : (∑ a ∈ A, (1 : DirichletCharacter ℂ M) a⁻¹) *
            ∑ x ∈ PnNotS, (1 : DirichletCharacter ℂ M) (x : ZMod M) / (x : ℂ) =
          (A.card : ℂ) * ∑ x ∈ PnNotS, (1 : ℂ) / (x : ℂ) := by
        congr 1
        · calc
            ∑ a ∈ A, (1 : DirichletCharacter ℂ M) a⁻¹ = ∑ _a ∈ A, (1 : ℂ) := by
              refine sum_congr rfl fun a ha => ?_
              have hu : IsUnit a := (mem_filter.mp (show a ∈ goodSet M from ha)).2.1
              have hinv : IsUnit a⁻¹ := isUnit_iff_exists_inv.mpr ⟨a, (ZMod.inv_mul_eq_one_of_isUnit hu a).mpr rfl⟩
              exact MulChar.one_apply hinv
            _ = (A.card : ℂ) := by simp
        · refine sum_congr rfl fun x hx => ?_
          have hxS : x ∉ S := (mem_filter.mp hx).2
          have hxp : x.Prime := (mem_filter.mp (mem_filter.mp hx).1).2
          have hu : IsUnit (x : ZMod M) := (isUnit_zmod_prod_iff S hS x).mpr fun q hq hd =>
            hxS ((Nat.prime_dvd_prime_iff_eq (hS q hq).1 hxp).mp hd ▸ hq)
          rw [MulChar.one_apply hu]
      have hnonp_eq : univ.erase (1 : DirichletCharacter ℂ M) = nonpChars := by
        ext χ; simp [nonpChars]
      rw [hχ1, hnonp_eq, mul_add]
      congr 1
      ring
    have hsum_chi_eq : ∀ χ : DirichletCharacter ℂ M, χ ≠ 1 →
        ∑ x ∈ PnNotS, χ (x : ZMod M) / (x : ℂ) = ∑ x ∈ Pn, χ (x : ZMod M) / (x : ℂ) := by
      intro χ _
      refine sum_subset (filter_subset _ Pn) fun x hx hnx => ?_
      have hxS : x ∈ S := by
        by_contra hnot
        exact hnx (mem_filter.mpr ⟨hx, hnot⟩)
      have hnotu : ¬ IsUnit (x : ZMod M) := by
        rw [isUnit_zmod_prod_iff S hS x]
        push Not
        exact ⟨x, hxS, dvd_refl x⟩
      simp only [MulChar.map_nonunit _ hnotu, zero_div]
    have hre_eq : (∑ x ∈ PnNotS.filter (fun x : ℕ => (x : ZMod M) ∈ A), 1 / (x : ℝ)) =
        (∑ x ∈ PnNotS.filter (fun x : ℕ => (x : ZMod M) ∈ A), (1 : ℂ) / (x : ℂ)).re := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun x _ => by simp [one_div]
    have hre_main : ((A.card : ℂ) / (M.totient : ℂ) * ∑ x ∈ PnNotS, (1 : ℂ) / (x : ℂ)).re =
        (A.card : ℝ) / (M.totient : ℝ) * ∑ x ∈ PnNotS, 1 / (x : ℝ) := by
      rw [← Complex.ofReal_natCast A.card, ← Complex.ofReal_natCast M.totient, ← Complex.ofReal_div]
      have hs : ∑ x ∈ PnNotS, (1 : ℂ) / (x : ℂ) = ((∑ x ∈ PnNotS, 1 / (x : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hs, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_eq, hsum_char, hsplit_one, Complex.add_re, hre_main]
    have herr_le :
        ((M.totient : ℂ)⁻¹ * ∑ χ ∈ nonpChars,
          (∑ a ∈ A, χ a⁻¹) * ∑ x ∈ PnNotS, χ (x : ZMod M) / (x : ℂ)).re ≤ CErr := by
      calc
        ((M.totient : ℂ)⁻¹ * ∑ χ ∈ nonpChars,
            (∑ a ∈ A, χ a⁻¹) * ∑ x ∈ PnNotS, χ (x : ZMod M) / (x : ℂ)).re
            ≤ ‖(M.totient : ℂ)⁻¹ * ∑ χ ∈ nonpChars,
              (∑ a ∈ A, χ a⁻¹) * ∑ x ∈ PnNotS, χ (x : ZMod M) / (x : ℂ)‖ := Complex.re_le_norm _
        _ = (M.totient : ℝ)⁻¹ * ‖∑ χ ∈ nonpChars,
              (∑ a ∈ A, χ a⁻¹) * ∑ x ∈ PnNotS, χ (x : ZMod M) / (x : ℂ)‖ := by
              rw [norm_mul, norm_inv, Complex.norm_natCast]
        _ ≤ (M.totient : ℝ)⁻¹ * ∑ χ ∈ nonpChars,
              ‖∑ a ∈ A, χ a⁻¹‖ * ‖∑ x ∈ PnNotS, χ (x : ZMod M) / (x : ℂ)‖ := by
              gcongr
              exact (norm_sum_le _ _).trans (sum_le_sum fun χ _ => by rw [norm_mul])
        _ ≤ CErr := by
              dsimp only [CErr]
              gcongr
              rw [sum_filter]
              refine sum_le_sum fun χ _ => ?_
              split_ifs with hχ
              · rw [hsum_chi_eq χ hχ]
                exact mul_le_mul_of_nonneg_left (hCχ χ hχ n) (norm_nonneg _)
              · exact le_rfl
    have hpn_le : ∑ x ∈ PnNotS, 1 / (x : ℝ) ≤ ∑ x ∈ Pn, 1 / (x : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ Pn) (fun _ _ _ => by positivity)
    have hratio_nn : 0 ≤ (A.card : ℝ) / (M.totient : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hpn_le hratio_nn]
  rw [← hratio]
  linarith

end OMA.R_oeis_a379775_R2_H1_R1

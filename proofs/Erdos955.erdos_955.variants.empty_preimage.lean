import FormalConjectures.ErdosProblems.«955»
import Mathlib.Data.Nat.Periodic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.BigOperators.Ring.Nat

namespace OMA.E955
open Filter Finset ArithmeticFunction
open scoped Topology BigOperators ArithmeticFunction.sigma Classical

noncomputable def residues (m : ℕ) (P : ZMod m → Prop) : ℕ := Nat.card {x : ZMod m // P x}
noncomputable def hit (p : ℕ) : Finset (ZMod (p ^ 2)) := (Ico 1 p).image fun k => ((p * k : ℕ) : ZMod (p ^ 2))
noncomputable def countSet (A : Set ℕ) (N : ℕ) : Finset ℕ := (range N).filter (· ∈ A)
lemma mem_cs {n N : ℕ} {A : Set ℕ} : n ∈ countSet A N ↔ n < N ∧ n ∈ A := by simp [countSet]

lemma density_of_residues {m : ℕ} (hm : 0 < m) (P : ZMod m → Prop) :
    {n : ℕ | P (n : ZMod m)}.HasDensity (residues m P / (m : ℝ)) := by
  have : NeZero m := ⟨hm.ne'⟩
  let p (n : ℕ) := P (n : ZMod m)
  have hp : Function.Periodic p m := fun n => by change P ((↑(n + m) : ZMod m)) = P (n : ZMod m); rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have hc : Nat.count p m = residues m P := by
    rw [Nat.count_eq_card_filter_range, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun x => ⟨(x.val : ZMod m), (mem_filter.1 x.property).2⟩,
      fun x => ⟨x.val.val, mem_filter.2 ⟨mem_range.2 (ZMod.val_lt x.val), by change P ((x.val.val : ℕ) : ZMod m); simpa only [ZMod.natCast_zmod_val] using x.property⟩⟩,
      fun x => Subtype.ext (ZMod.val_natCast_of_lt (mem_range.1 (mem_filter.1 x.property).1)),
      fun x => Subtype.ext (ZMod.natCast_zmod_val x.val)⟩
  let count := Nat.count p; let density : ℝ := (count m : ℝ) / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hdensity : 0 ≤ density := div_nonneg (Nat.cast_nonneg _) hm'.le
  have hdensity_le : density ≤ 1 := (div_le_one hm').2 (by exact_mod_cast Nat.count_le (p := p) (n := m))
  have hshift (n : ℕ) : Nat.count (fun i => p (i + m)) n = count n := by
    change Nat.count (fun i => p (i + m)) n = Nat.count p n; simp only [Nat.count_eq_card_filter_range]; congr 1; ext i; simp only [mem_filter, hp i]
  have hblocks : ∀ q r : ℕ, count (q * m + r) = q * count m + count r := fun q r => by
    induction q with
    | zero => simp
    | succ q ih =>
      change Nat.count p ((q + 1) * m + r) = (q + 1) * count m + count r
      rw [Nat.succ_mul, add_right_comm (q * m) m r, Nat.count_add', hshift]
      change count (q * m + r) + count m = (q + 1) * count m + count r; rw [ih, Nat.succ_mul, add_right_comm]
  have hncard (n : ℕ) : ({k : ℕ | p k} ∩ Set.Iio n).ncard = count n := by
    rw [show {k : ℕ | p k} ∩ Set.Iio n = (↑((range n).filter p) : Set ℕ) by ext k; simp [and_comm], Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
  have herr : ∀ᶠ n : ℕ in atTop, |(count n : ℝ) / n - density| ≤ (m : ℝ) / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let r := n % m; let q := n / m
    have hsplit : q * m + r = n := by simpa [q, r, mul_comm] using Nat.div_add_mod n m
    have hsplit' : (q : ℝ) * m + r = n := by exact_mod_cast hsplit
    have hcount' : (q : ℝ) * count m + count r = count n := by exact_mod_cast (hblocks q r).symm.trans (congrArg count hsplit)
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn).bot_lt
    have hr : (r : ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt n hm).le
    have hcount_r : (count r : ℝ) ≤ r := by exact_mod_cast Nat.count_le (p := p)
    have herror : (count n : ℝ) / n - density = ((count r : ℝ) - r * density) / n := (eq_div_iff hn'.ne').2 (by
      calc _ = (count n : ℝ) - n * density := by field_simp
        _ = _ := by rw [← hcount', ← hsplit', add_mul, mul_assoc, mul_div_cancel₀ _ hm'.ne']; ring)
    rw [herror, abs_div, abs_of_pos hn']
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hn'.le
    · linarith [mul_le_mul_of_nonneg_left hdensity_le (Nat.cast_nonneg r), Nat.cast_nonneg (α := ℝ) (count r)]
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hdensity]
  have hu := tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)
  have hu' : Tendsto (fun n : ℕ => -((m : ℝ) / n)) atTop (𝓝 0) := by simpa only [neg_zero] using hu.neg
  have ht : Tendsto (fun n : ℕ => (count n : ℝ) / n - density) atTop (𝓝 0) :=
    hu'.squeeze' hu (herr.mono fun _ h => (abs_le.1 h).1) (herr.mono fun _ h => (abs_le.1 h).2)
  simpa [Set.HasDensity, Set.partialDensity, hncard, density, count, hc, p] using ht.add_const density

lemma density_system (S : Finset ℕ) (d : ℕ → ℕ) (hd : ∀ i ∈ S, 0 < d i)
    (hcop : (S : Set ℕ).Pairwise fun i j => (d i).Coprime (d j)) (P : (i : ℕ) → ZMod (d i) → Prop) :
    {n : ℕ | ∀ i ∈ S, P i (n : ZMod (d i))}.HasDensity (∏ i ∈ S, residues (d i) (P i) / (d i : ℝ)) := by
  have hsys : ∃ R : ZMod (∏ i ∈ S, d i) → Prop,
      (∀ n : ℕ, R (n : ZMod (∏ i ∈ S, d i)) ↔ ∀ i ∈ S, P i (n : ZMod (d i))) ∧ residues _ R = ∏ i ∈ S, residues (d i) (P i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => True, by simp, by simp [residues]⟩
    | @insert i S hi ih =>
      obtain ⟨RS, hRS, hcRS⟩ := ih (fun j hj => hd j (mem_insert_of_mem hj)) (hcop.mono fun _ hj => mem_insert_of_mem hj)
      rw [prod_insert hi]
      let e := ZMod.chineseRemainder (Nat.Coprime.prod_right fun j hj => hcop (mem_insert_self _ _) (mem_insert_of_mem hj) fun h => hi (h.symm ▸ hj))
      refine ⟨fun x => P i (e x).1 ∧ RS (e x).2, fun n => by
        change (P i (e (↑n)).1 ∧ RS (e (↑n)).2) ↔ _; simp only [map_natCast, Prod.fst_natCast, Prod.snd_natCast, hRS, forall_mem_insert], ?_⟩
      rw [prod_insert hi, ← hcRS]; unfold residues; rw [← Nat.card_prod]
      exact Nat.card_congr ⟨fun x => (⟨(e x.val).1, x.property.1⟩, ⟨(e x.val).2, x.property.2⟩),
        fun x => ⟨e.symm (x.1.val, x.2.val), by simpa only [e.apply_symm_apply] using ⟨x.1.property, x.2.property⟩⟩,
        fun x => Subtype.ext (e.symm_apply_apply x.val),
        fun x => Prod.ext (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply _))) (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply _)))⟩
  obtain ⟨R, he, hR⟩ := hsys
  have h := density_of_residues (prod_pos hd) R
  rwa [show {n : ℕ | R (n : ZMod (∏ i ∈ S, d i))} = {n : ℕ | ∀ i ∈ S, P i (n : ZMod (d i))} by ext n; exact he n,
    hR, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib] at h

lemma not_summable_primes_class {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable fun p : ℕ => if p.Prime ∧ (p : ZMod q) = a then (1 : ℝ) / p else 0 := fun hsum => by
  let c := vonMangoldt.residueClass a
  let g (t : ℝ) (n : ℕ) := (t - 1) * (c n / (n : ℝ) ^ t)
  let bound (n : ℕ) := (if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0) + (if n.Prime then 0 else c n) / n
  have hb : Summable bound := hsum.add (vonMangoldt.summable_residueClass_non_primes_div a)
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), t ∈ Set.Ioc (1 : ℝ) 2 := Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)
  have ht : Tendsto (fun t : ℝ => ∑' n, g t n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have H : Tendsto (fun t : ℝ => ∑' n, g t n) (𝓝[>] (1 : ℝ)) (𝓝 (∑' _ : ℕ, (0 : ℝ))) :=
      tendsto_tsum_of_dominated_convergence hb (fun n => by
        have hc : ContinuousAt (fun t : ℝ => g t n) 1 := by
          by_cases hn : n = 0
          · simpa [g, c, hn] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) (1 : ℝ))
          · exact (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.div (Real.continuousAt_const_rpow (by exact_mod_cast hn))
              (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _).ne')
        rw [← show g 1 n = 0 by simp [g]]; exact hc.continuousWithinAt) (hnear.mono fun t ht n => by
        rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 ht.1.le) (div_nonneg (vonMangoldt.residueClass_nonneg a n) (Real.rpow_nonneg (Nat.cast_nonneg n) t)))]
        by_cases hn0 : n = 0; · simp [g, c, bound, hn0]
        have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
        by_cases hp : n.Prime
        · by_cases hclass : (n : ZMod q) = a
          · have hc : c n = Real.log n := by simp [c, vonMangoldt.residueClass, hclass, vonMangoldt_apply_prime hp]
            change (t - 1) * (c n / (n : ℝ) ^ t) ≤ bound n
            rw [hc]; simp only [bound, hp, hclass, and_self, if_true, zero_div, add_zero]
            have hnt : (n : ℝ) ^ t = (n : ℝ) ^ (t - 1) * n := calc
              (n : ℝ) ^ t = (n : ℝ) ^ ((t - 1) + 1) := by ring_nf
              _ = (n : ℝ) ^ (t - 1) * n := by rw [Real.rpow_add hn, Real.rpow_one]
            rw [← mul_div_assoc, hnt, div_mul_eq_div_div]
            refine div_le_div_of_nonneg_right ((div_le_one (Real.rpow_pos_of_pos hn _)).2 ?_) hn.le
            rw [Real.rpow_def_of_pos hn, mul_comm (Real.log n)]
            exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _)
          · simp [g, bound, c, vonMangoldt.residueClass, hp, hclass]
        · simp only [bound, hp, false_and, if_false, zero_add]
          have hden : (n : ℝ) ≤ (n : ℝ) ^ t := (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hn1 ht.1.le)
          exact (mul_le_of_le_one_left (div_nonneg (vonMangoldt.residueClass_nonneg a n) (Real.rpow_nonneg hn.le _)) (by linarith [ht.2])).trans
            (div_le_div_of_nonneg_left (vonMangoldt.residueClass_nonneg a n) hn hden))
    simpa only [tsum_zero] using H
  obtain ⟨C, hC⟩ := vonMangoldt.LSeries_residueClass_lower_bound ha
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), (q.totient : ℝ)⁻¹ - C * (t - 1) ≤ ∑' n, g t n := by
    filter_upwards [hnear] with t ht
    simp only [g, tsum_mul_left]
    have hc := mul_le_mul_of_nonneg_left (hC ht) (sub_nonneg.2 ht.1.le)
    rw [mul_sub, show (t - 1) * ((q.totient : ℝ)⁻¹ / (t - 1)) = (q.totient : ℝ)⁻¹ by field_simp [sub_ne_zero.2 ht.1.ne']] at hc
    simpa only [mul_comm C] using hc
  have hlim : Tendsto (fun t : ℝ => (q.totient : ℝ)⁻¹ - C * (t - 1)) (𝓝[>] (1 : ℝ)) (𝓝 ((q.totient : ℝ)⁻¹)) := by
    have hcont : ContinuousAt (fun t : ℝ => (q.totient : ℝ)⁻¹ - C * (t - 1)) 1 :=
      continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
    have hh : Tendsto (fun t : ℝ => (q.totient : ℝ)⁻¹ - C * (t - 1)) (𝓝[>] (1 : ℝ)) (𝓝 ((q.totient : ℝ)⁻¹ - C * (1 - 1))) := hcont.continuousWithinAt
    simpa only [sub_self, mul_zero, sub_zero] using hh
  exact (inv_pos.2 (by exact_mod_cast Nat.totient_pos.2 q.pos_of_neZero : (0 : ℝ) < q.totient)).not_ge (le_of_tendsto_of_tendsto hlim ht hbound)

lemma mem_hit {p n : ℕ} (hp : p.Prime) : (n : ZMod (p ^ 2)) ∈ hit p ↔ p ∣ n ∧ ¬ p ^ 2 ∣ n := by
  have hpos : 0 < p ^ 2 := pow_pos hp.pos _; have hdiv : p ∣ p ^ 2 := dvd_pow_self p (by decide)
  change _ ∈ image (fun k : ℕ => ((p * k : ℕ) : ZMod (p ^ 2))) (Ico 1 p) ↔ _; rw [mem_image]
  constructor
  · rintro ⟨k, hk, he⟩; obtain ⟨hk₁, hk₂⟩ := mem_Ico.1 hk
    have hr : n % p ^ 2 = p * k := ((ZMod.natCast_eq_natCast_iff' _ _ _).1 he.symm).trans (Nat.mod_eq_of_lt (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hk₂ hp.pos))
    exact ⟨(Nat.dvd_mod_iff hdiv).1 ⟨k, hr⟩, fun h => by rw [Nat.mod_eq_zero_of_dvd h] at hr; exact (Nat.mul_pos hp.pos (by omega : 0 < k)).ne' hr.symm⟩
  · rintro ⟨hd, hn⟩; obtain ⟨k, hk⟩ := (Nat.dvd_mod_iff hdiv).2 hd
    have hlt := Nat.mod_lt n hpos; rw [hk, pow_two] at hlt
    have hk₁ : 1 ≤ k := by_contra fun H => hn (Nat.dvd_of_mod_eq_zero (by rw [show k = 0 by omega] at hk; simpa using hk))
    exact ⟨k, mem_Ico.2 ⟨hk₁, lt_of_mul_lt_mul_left' hlt⟩, (ZMod.natCast_eq_natCast_iff' _ _ _).2 ((Nat.mod_eq_of_lt (hk ▸ Nat.mod_lt n hpos)).trans hk.symm)⟩

lemma proper_dvd_le_s {n d : ℕ} (hd : d ∣ n) (hlt : d < n) : d ≤ Erdos955.s n := by
  have hn0 : n ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) hlt).ne'
  have hs := sum_le_sum_of_subset (f := id) (fun j hj => by
    simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl; exact Nat.mem_divisors.2 ⟨dvd_refl _, hn0⟩; exact Nat.mem_divisors.2 ⟨hd, hn0⟩ : ({n, d} : Finset ℕ) ⊆ Nat.divisors n)
  simp only [sum_insert (by simp [hlt.ne'] : n ∉ ({d} : Finset ℕ)), sum_singleton, id_eq] at hs
  unfold Erdos955.s; rw [sigma_one_apply]; exact Nat.le_sub_of_add_le (by omega)

lemma odd_square {n : ℕ} : Odd n → Odd (σ 1 n) → IsSquare n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    intro hn hσ
    have hpodd := (Nat.odd_pow_iff hk.ne').1 hn
    rw [sigma_one_apply_prime_pow hp, odd_sum_iff_odd_card_odd] at hσ
    have hOdd (i : ℕ) : Odd (p ^ i) := hpodd.pow; simp [hOdd] at hσ
    obtain ⟨j, hj⟩ : Even k := Nat.even_iff.2 (by have := Nat.odd_iff.1 hσ; omega)
    exact ⟨p ^ j, by rw [hj, pow_add]⟩
  | coprime a b _ _ hab ihA ihB =>
    intro hn hσ; rw [isMultiplicative_sigma.map_mul_of_coprime hab] at hσ
    exact (ihA (Nat.odd_mul.1 hn).1 (Nat.odd_mul.1 hσ).1).mul (ihB (Nat.odd_mul.1 hn).2 (Nat.odd_mul.1 hσ).2)

lemma partial_density_count (A : Set ℕ) (N : ℕ) : A.partialDensity Set.univ N = (countSet A N).card / (N : ℝ) := by
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  congr 1; rw [show A ∩ Set.Iio N = (↑(countSet A N) : Set ℕ) by ext k; simp [countSet, and_comm], Set.ncard_coe_finset]

end OMA.E955

open Filter Finset ArithmeticFunction OMA.E955
open scoped Topology BigOperators ArithmeticFunction.sigma Classical

theorem OMA.solution : type_of% @Erdos955.erdos_955.variants.empty_preimage := by
  let B : Set ℕ := {m | m % 60 = 36}; let A : Set ℕ := {m | m ∈ B ∧ m ∉ Set.range Erdos955.s}
  refine ⟨A, ?_, by ext n; exact ⟨fun hn => hn.2 ⟨n, rfl⟩, by simp⟩⟩
  let w (p : ℕ) := (p - 1 : ℕ) / (p : ℝ) ^ 2; let P (p : ℕ) := p.Prime ∧ (p : ZMod 60) = -1
  have hsum : ¬ Summable fun p : ℕ => if P p then w p else 0 := fun h => not_summable_primes_class (-1 : ZMod 60) (by simp)
    ((h.mul_left 2).of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun n => by
      change (if P n then (1 : ℝ) / n else 0) ≤ 2 * if P n then w n else 0
      by_cases hn : P n
      · simp only [hn, if_true, w]; have hp := hn.1.two_le; have hp' : (2 : ℝ) ≤ n := by exact_mod_cast hp
        rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp; nlinarith
      · simp [hn])
  have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => by split_ifs <;> positivity).1 hsum
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_atTop.1 hd) (1 - Real.log (1 / 10000)))
  let S := (range N₀).filter P
  have hS : ∀ p ∈ S, P p := fun _ hp => (mem_filter.1 hp).2
  have hρ : (∏ p ∈ S, (1 - w p)) < 1 / 10000 :=
    calc _ ≤ ∏ p ∈ S, Real.exp (-w p) := prod_le_prod (fun p _ => sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast (Nat.sub_le p 1).trans (by rw [pow_two]; exact Nat.le_mul_self _)) (sq_nonneg _)))
            fun p _ => by simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-w p)
      _ = Real.exp (-∑ p ∈ S, w p) := by rw [← Real.exp_sum, sum_neg_distrib]
      _ < 1 / 10000 := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 10000), Real.exp_lt_exp]
        have : 1 - Real.log (1 / 10000) ≤ ∑ p ∈ S, w p := by simpa only [S, sum_filter] using hN₀ N₀ le_rfl
        linarith
  let D : Set ℕ := {n | ∀ p ∈ S, (n : ZMod (p ^ 2)) ∉ hit p}
  have hD : D.HasDensity (∏ p ∈ S, (1 - w p)) := by
    have hD' := density_system S (fun p => p ^ 2) (fun p hp => pow_pos (hS p hp).1.pos _)
      (fun p hp r hr hpr => Nat.Coprime.pow _ _ ((hS p hp).1.coprime_iff_not_dvd.2 fun hd => hpr (((Nat.dvd_prime (hS r hr).1).1 hd).resolve_left (hS p hp).1.ne_one)))
      (fun p x => x ∉ hit p)
    convert hD' using 1
    refine prod_congr rfl fun p hp => ?_
    have hpp := (hS p hp).1; have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hpp.ne_zero⟩
    have hc : (hit p).card = p - 1 := by
      change ((Ico 1 p).image fun k => ((p * k : ℕ) : ZMod (p ^ 2))).card = _
      rw [card_image_of_injOn, Nat.card_Ico]
      intro i hi j hj he
      have hlt : ∀ k ∈ Ico 1 p, p * k < p ^ 2 := fun k hk => by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left (mem_Ico.1 hk).2 hpp.pos
      have hv := congrArg ZMod.val he; rw [ZMod.val_natCast_of_lt (hlt i hi), ZMod.val_natCast_of_lt (hlt j hj)] at hv
      exact Nat.eq_of_mul_eq_mul_left hpp.pos hv
    simp only [residues, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe, ZMod.card, hc, w]
    have hpos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity [hpp.pos]
    rw [Nat.cast_sub ((Nat.sub_le _ _).trans (by rw [pow_two]; exact Nat.le_mul_self _)), Nat.cast_pow, sub_div, div_self hpos.ne']
  have hUE : ∀ᶠ n in atTop, D.partialDensity Set.univ n < (1 / 5000 : ℝ) := hD.eventually_lt tendsto_const_nhds (hρ.trans (by norm_num))
  have hscale : Tendsto (fun n : ℕ => 2 * n) atTop atTop := tendsto_atTop_atTop.2 fun n => ⟨n, fun _ _ => by omega⟩
  have hBd : ∀ᶠ n in atTop, (1 / 62 : ℝ) < B.partialDensity Set.univ n := by
    have hdp : B.HasDensity (1 / 60 : ℝ) := by
      have h := density_of_residues (by decide : 0 < (60 : ℕ)) (fun x => x = 36)
      rw [show {n : ℕ | (n : ZMod 60) = 36} = B by ext n; change (n : ZMod 60) = ((36 : ℕ) : ZMod 60) ↔ n % 60 = 36; rw [ZMod.natCast_eq_natCast_iff'],
        show residues 60 (fun x => x = 36) = 1 by simp only [residues, Nat.card_eq_fintype_card, Fintype.card_subtype_eq]] at h
      simpa only [Nat.cast_one, Nat.cast_ofNat] using h
    exact tendsto_const_nhds.eventually_lt hdp (by norm_num)
  have hA : ∀ᶠ n in atTop, (1 / 2000 : ℝ) ≤ A.partialDensity Set.univ n := by
    filter_upwards [hBd, hscale.eventually hUE, eventually_ge_atTop 2000000000] with N hB hD' hBig
    let M := 3 * N / 4 + 1; let I := countSet {n | n % 60 = 24} M; let J := countSet D (2 * N); let R := range (1000001 + N / 1000)
    have nat_le_s : ∀ {n : ℕ}, n ≠ 0 → n ≤ σ 1 n := fun hn => by
      rw [sigma_one_apply]; exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.2 ⟨dvd_refl _, hn⟩)
    have cover : countSet B N ⊆ countSet A N ∪ (I.image Erdos955.s ∪ (J.image Erdos955.s ∪ R.image fun a => Erdos955.s (a ^ 2))) := fun m hm => by
      obtain ⟨hmN, hmr⟩ := mem_cs.1 hm; change m % 60 = 36 at hmr
      by_cases hin : m ∈ Set.range Erdos955.s
      · obtain ⟨n, rfl⟩ := hin; apply mem_union_right
        by_cases ho : Odd n
        · have hn0 : n ≠ 0 := fun h => by simp [h] at ho
          have he : Even (Erdos955.s n) := Nat.even_iff.2 (by omega)
          have hσ : Odd (σ 1 n) := (Nat.sub_add_cancel (nat_le_s hn0)) ▸ he.add_odd ho
          obtain ⟨a, ha⟩ := odd_square ho hσ; have hae : n = a ^ 2 := by simpa only [pow_two] using ha
          rw [hae] at hmr hmN
          have hna : ¬ a.Prime := fun hp => by
            have hprime : Erdos955.s (a ^ 2) = 1 + a := by unfold Erdos955.s; rw [sigma_one_apply_prime_pow hp]; simp [sum_range_succ, Nat.pow_succ, add_assoc]; omega
            have hm' : (1 + a) % 60 = 36 := hprime ▸ hmr
            rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero (by omega : a % 5 = 0)) with h | rfl
            · omega
            · norm_num at hm'
          have ha1 : 1 < a := by_contra fun h => by interval_cases a <;> simp [Erdos955.s] at hmr
          have haR : a < 1000001 + N / 1000 := by
            by_cases hsm : a < 1000000
            · omega
            let p := a.minFac; have hpp : p.Prime := Nat.minFac_prime (by omega)
            have hp_le : p ^ 2 ≤ a := Nat.minFac_sq_le_self (by omega) hna; obtain ⟨b, hb⟩ : p ∣ a := Nat.minFac_dvd a
            have hpb : p ≤ b := by rw [hb, pow_two] at hp_le; exact Nat.le_of_mul_le_mul_left hp_le hpp.pos
            have hb1000 : 1000 ≤ b := by_contra fun h => by have := Nat.mul_le_mul (hpb.trans (by omega : b ≤ 999)) (by omega : b ≤ 999); omega
            have hd : a * b ∣ a ^ 2 := by rw [pow_two]; exact mul_dvd_mul_left a ⟨p, by simpa only [mul_comm b p] using hb⟩
            have hba : b < a := by
              rw [hb]; have := Nat.mul_le_mul_right b hpp.two_le
              have hbpos : 0 < b := by_contra fun h => by simp [show b = 0 by omega] at hb; omega
              omega
            have hs := proper_dvd_le_s hd (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hba (by omega))
            have := Nat.mul_le_mul_left a hb1000; omega
          exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨a, mem_range.2 haR, hae ▸ rfl⟩))
        · have hn0 : n ≠ 0 := fun hn => by simp [hn, Erdos955.s] at hmr
          obtain ⟨k, hk⟩ : Even n := Nat.even_iff.2 (by have : n % 2 ≠ 1 := fun h => ho (Nat.odd_iff.2 h); omega)
          have hsk := proper_dvd_le_s (⟨2, by omega⟩ : k ∣ n) (by omega)
          by_cases hbad : n ∈ D
          · exact mem_union_right _ (mem_union_left _ (mem_image.2 ⟨n, mem_cs.2 ⟨by omega, hbad⟩, rfl⟩))
          · obtain ⟨p, hp, hhit⟩ : ∃ p ∈ S, (n : ZMod (p ^ 2)) ∈ hit p := by by_contra! hc; exact hbad hc
            obtain ⟨hd, hnd⟩ := (mem_hit (hS p hp).1).1 hhit
            have hσ : 60 ∣ σ 1 n := by
              obtain ⟨k', rfl⟩ := hd
              have hpk : p.Coprime k' := (hS p hp).1.coprime_iff_not_dvd.2 fun ⟨j, hj⟩ => hnd ⟨j, by rw [hj, pow_two, mul_assoc]⟩
              have hpr : σ 1 p = 1 + p := by simpa [sum_range_succ] using sigma_one_apply_prime_pow (i := 1) (hS p hp).1
              have hq : 60 ∣ 1 + p := (ZMod.natCast_eq_zero_iff _ _).1 (by simp [(hS p hp).2])
              rw [isMultiplicative_sigma.map_mul_of_coprime hpk, hpr]; exact dvd_mul_of_dvd_left hq _
            have hmod := congrArg (· % 60) (Nat.sub_add_cancel (nat_le_s hn0)); change (Erdos955.s n + n) % 60 = σ 1 n % 60 at hmod
            rw [Nat.add_mod, hmr, Nat.mod_eq_zero_of_dvd hσ] at hmod
            have hn24 : n % 60 = 24 := by omega
            have h12 : 12 ∣ n := Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_mod_of_dvd n (by decide : 12 ∣ 60), hn24])
            obtain ⟨c, rfl⟩ := h12
            have hlarge : 4 * (12 * c) ≤ 3 * Erdos955.s (12 * c) := by
              let Ds : Finset ℕ := {12 * c, 6 * c, 4 * c, 3 * c, 2 * c, c}
              have hsub : Ds ⊆ Nat.divisors (12 * c) := fun j hj => by
                simp only [Ds, mem_insert, mem_singleton] at hj
                rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.mem_divisors.2 ⟨by first | exact ⟨1, by omega⟩ | exact ⟨2, by omega⟩ | exact ⟨3, by omega⟩ | exact ⟨4, by omega⟩ | exact ⟨6, by omega⟩ | exact ⟨12, by omega⟩, by omega⟩
              have hDsum : ∑ d ∈ Ds, d = 28 * c := by
                dsimp [Ds]
                rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_insert (by simp; omega),
                  sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]; omega
              have hs' := sum_le_sum_of_subset hsub (f := id); simp only [id_eq, hDsum] at hs'; unfold Erdos955.s; rw [sigma_one_apply]; omega
            exact mem_union_left _ (mem_image.2 ⟨12 * c, mem_cs.2 ⟨by omega, hn24⟩, rfl⟩)
      · exact mem_union_left _ (mem_cs.2 ⟨hmN, hmr, hin⟩)
    have hCard : (countSet B N).card ≤ (countSet A N).card + I.card + J.card + R.card := by
      have h0 := (card_le_card cover).trans (card_union_le _ _)
      have h1 := card_union_le (I.image Erdos955.s) (J.image Erdos955.s ∪ R.image fun a => Erdos955.s (a ^ 2))
      have h2 := card_union_le (J.image Erdos955.s) (R.image fun a => Erdos955.s (a ^ 2))
      have := card_image_le (s := I) (f := Erdos955.s); have := card_image_le (s := J) (f := Erdos955.s); have := card_image_le (s := R) (f := fun a => Erdos955.s (a ^ 2)); omega
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hBigR : (2000000000 : ℝ) ≤ N := by exact_mod_cast hBig
    have hIcard : I.card ≤ M / 60 + 1 := by
      simpa only [card_range] using card_le_card_of_injOn (fun n : ℕ => n / 60) (s := I) (t := range (M / 60 + 1))
        (fun n hn => mem_range.2 (by have := (mem_cs.1 hn).1; change n / 60 < M / 60 + 1; omega))
        (fun a ha b hb he => by change a / 60 = b / 60 at he; have : a % 60 = 24 := (mem_cs.1 ha).2; have : b % 60 = 24 := (mem_cs.1 hb).2; omega)
    have hMR : (4 : ℝ) * M ≤ 3 * N + 4 := by exact_mod_cast (by dsimp [M]; omega : 4 * M ≤ 3 * N + 4)
    have hIR : (60 : ℝ) * I.card ≤ M + 60 := by exact_mod_cast (by omega : 60 * I.card ≤ M + 60)
    have hI : (I.card : ℝ) ≤ (13 / 1000 : ℝ) * N := by linarith
    have hJ : (J.card : ℝ) < (1 / 2500 : ℝ) * N := by
      have hj : (J.card : ℝ) / (2 * N) < 1 / 5000 := by simpa only [J, partial_density_count, Nat.cast_mul, Nat.cast_ofNat] using hD'
      linarith only [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)).1 hj]
    have hRR : (1000 : ℝ) * R.card ≤ 1000001000 + N := by exact_mod_cast (by simp [R]; omega : 1000 * R.card ≤ 1000001000 + N)
    have hR : (R.card : ℝ) ≤ (2 / 1000 : ℝ) * N := by linarith
    have hBc : (1 / 62 : ℝ) * N < (countSet B N).card := (lt_div_iff₀ hN0).1 (by simpa only [partial_density_count] using hB)
    have hC : ((countSet B N).card : ℝ) ≤ (countSet A N).card + I.card + J.card + R.card := by exact_mod_cast hCard
    rw [partial_density_count]; exact (le_div_iff₀ hN0).2 (by linarith only [hBc, hC, hI, hJ, hR, hN0.le])
  exact (by norm_num : (0 : ℝ) < 1 / 2000).trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x := (1 : ℝ)) fun _ => Set.partialDensity_le_one _ _ _) hA)

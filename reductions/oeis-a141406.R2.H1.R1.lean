import OMAReductions.R_oeis_a141406_R2

/-!
# Reduction of `oeis-a141406.R2.H1` (`62 ≤ k < 2^88`)

This reduction establishes:
1. A general one-prime geometric divisor-sum upper bound (`one_prime_divisor_bound`):
   for every `k > 0` and every prime `p`, with `m = k / p ^ (k.factorization p)`,
   `(p - 1) * (∑ d ∈ (k * k).divisors, min d (k * k / d)) ≤ (p + 1) * k * (m * m).divisors.card`.
2. Complete verification of the initial range `62 ≤ k ≤ 2401` using 12 smooth witnesses
   (`3780` through `2882880`), combining `square_upper`, `one_prime_divisor_bound` at
   `p ∈ {2, 3, 5, 7}`, and exact divisor sums on the 60 remaining highly composite roots.
3. Scaled-witness elimination for all `2402 ≤ k < 2^88` whose divisor count or one-prime-stripped
   divisor count is small (`(k * k).divisors.card ≤ 49` or
   `∃ p, p.Prime ∧ (p + 1) * ((k / p ^ (k.factorization p)) ^ 2).divisors.card ≤ 49 * (p - 1)`),
   via `B = (k / 1201)^2 * 1441440` and `scale_lower`.
4. Reduction of the remaining high-divisor roots in `[2402, 2^88)` to normalized scaled-witness
   subgoals on `[2402, 2^44)` (`H1`) and `[2^44, 2^88)` (`H2`).
-/

namespace OMA.R_oeis_a141406_R2_H1_R1
open OMA.S_oeis_a141406 OMA.R_oeis_a141406_R2

/-! ### Section 1: One-prime geometric divisor-sum upper bound -/

private lemma geom_sum_le (p a : ℕ) (hp : 2 ≤ p) :
    (p - 1) * (∑ j ∈ Finset.range (a + 1), p ^ j) ≤ p ^ (a + 1) := by
  induction a with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : p ^ (n + 1) + (p - 1) * p ^ (n + 1) = p ^ (n + 1 + 1) := by
      calc p ^ (n + 1) + (p - 1) * p ^ (n + 1)
        _ = (1 + (p - 1)) * p ^ (n + 1) := by ring
        _ = p * p ^ (n + 1) := by rw [show 1 + (p - 1) = p by omega]
        _ = p ^ (n + 1 + 1) := (pow_succ' p (n + 1)).symm
    omega

private lemma geom_min_bound (p k u v e : ℕ) (hp : 2 ≤ p) (hu : 0 < u) (_hv : 0 < v)
    (heq : p ^ (2 * e) * (u * v) = k * k) :
    (p - 1) * (∑ j ∈ Finset.range (2 * e + 1), min (p ^ j * u) (p ^ (2 * e - j) * v)) ≤
      (p + 1) * k := by
  have hp_pos : 0 < p := by omega
  let S := Finset.range (2 * e + 1)
  let L := S.filter (fun j => p ^ j * u ≤ k)
  let R := S.filter (fun j => ¬ (p ^ j * u ≤ k))
  have hsplit : S = L ∪ R := (Finset.filter_union_filter_not_eq _ S).symm
  have hdisj : Disjoint L R := Finset.disjoint_filter_filter_not S S _
  have hsum_split :
      ∑ j ∈ S, min (p ^ j * u) (p ^ (2 * e - j) * v) ≤
        (∑ j ∈ L, p ^ j * u) + (∑ j ∈ R, p ^ (2 * e - j) * v) := by
    rw [hsplit, Finset.sum_union hdisj]
    exact Nat.add_le_add
      (Finset.sum_le_sum fun j _ => min_le_left _ _)
      (Finset.sum_le_sum fun j _ => min_le_right _ _)
  by_cases hL : L.Nonempty
  · by_cases hR : R.Nonempty
    · let a := L.max' hL
      have ha_mem : a ∈ L := Finset.max'_mem L hL
      have ha_range : a ∈ S := (Finset.mem_filter.mp ha_mem).1
      have ha_le_2e : a ≤ 2 * e := by
        have := Finset.mem_range.mp ha_range; omega
      have hxa : p ^ a * u ≤ k := (Finset.mem_filter.mp ha_mem).2
      have ha_lt_2e : a < 2 * e := by
        by_contra hge
        have ha_eq : a = 2 * e := by omega
        obtain ⟨r, hr⟩ := hR
        have hr_lt : r ≤ 2 * e := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1; omega
        have hr_gt : k < p ^ r * u := Nat.lt_of_not_ge (Finset.mem_filter.mp hr).2
        have hmono : p ^ r * u ≤ p ^ a * u :=
          Nat.mul_le_mul_right u (Nat.pow_le_pow_right hp_pos (by omega))
        omega
      have ha1_not_L : ¬ (a + 1 ∈ L) := fun h => by
        have := Finset.le_max' L (a + 1) h; omega
      have ha1_gt : k < p ^ (a + 1) * u := by
        by_contra hle
        exact ha1_not_L (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.le_of_not_lt hle⟩)
      -- Bound L sum
      have hL_sub : L ⊆ Finset.range (a + 1) := fun j hj =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' L j hj))
      have hL_sum : (p - 1) * (∑ j ∈ L, p ^ j * u) ≤ p ^ (a + 1) * u := by
        have h1 : ∑ j ∈ L, p ^ j * u ≤ (∑ j ∈ Finset.range (a + 1), p ^ j) * u := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum_of_subset hL_sub
        calc (p - 1) * (∑ j ∈ L, p ^ j * u)
          _ ≤ (p - 1) * ((∑ j ∈ Finset.range (a + 1), p ^ j) * u) := Nat.mul_le_mul_left _ h1
          _ = ((p - 1) * (∑ j ∈ Finset.range (a + 1), p ^ j)) * u := by ring
          _ ≤ p ^ (a + 1) * u := Nat.mul_le_mul_right u (geom_sum_le p a hp)
      -- Bound R sum
      have hR_ge : ∀ j ∈ R, a + 1 ≤ j ∧ j ≤ 2 * e := by
        intro j hj
        have hj_range : j ≤ 2 * e := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
        have hj_gt : k < p ^ j * u := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
        have hja : a < j := by
          by_contra hle
          have hmono : p ^ j * u ≤ p ^ a * u :=
            Nat.mul_le_mul_right u (Nat.pow_le_pow_right hp_pos (by omega))
          omega
        exact ⟨by omega, hj_range⟩
      let b := 2 * e - (a + 1)
      have hb_eq : b + 1 = 2 * e - a := by omega
      have hR_sum : (p - 1) * (∑ j ∈ R, p ^ (2 * e - j) * v) ≤ p ^ (b + 1) * v := by
        have hinj : Set.InjOn (fun j => 2 * e - j) (R : Set ℕ) := by
          intro j1 hj1 j2 hj2 heq'
          dsimp only at heq'
          have h1 := (hR_ge j1 hj1).2
          have h2 := (hR_ge j2 hj2).2
          omega
        have himg : R.image (fun j => 2 * e - j) ⊆ Finset.range (b + 1) := by
          intro i hi
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
          have := hR_ge j hj
          exact Finset.mem_range.mpr (by omega)
        have h1 : ∑ j ∈ R, p ^ (2 * e - j) * v ≤ (∑ i ∈ Finset.range (b + 1), p ^ i) * v := by
          rw [Finset.sum_mul, ← Finset.sum_image (f := fun i => p ^ i * v) hinj]
          exact Finset.sum_le_sum_of_subset himg
        calc (p - 1) * (∑ j ∈ R, p ^ (2 * e - j) * v)
          _ ≤ (p - 1) * ((∑ i ∈ Finset.range (b + 1), p ^ i) * v) := Nat.mul_le_mul_left _ h1
          _ = ((p - 1) * (∑ i ∈ Finset.range (b + 1), p ^ i)) * v := by ring
          _ ≤ p ^ (b + 1) * v := Nat.mul_le_mul_right v (geom_sum_le p b hp)
      -- Combine via (k - x) * (p * x - k) ≥ 0
      set x := p ^ a * u
      set y := p ^ b * v
      have hx_pos : 0 < x := Nat.mul_pos (pow_pos hp_pos a) hu
      have hpx_eq : p ^ (a + 1) * u = p * x := by dsimp [x]; rw [pow_succ']; ring
      have hpy_eq : p ^ (b + 1) * v = p * y := by dsimp [y]; rw [pow_succ']; ring
      have hpxy : p * x * y = k * k := by
        dsimp [x, y]
        calc p * (p ^ a * u) * (p ^ b * v)
          _ = (p * p ^ a * p ^ b) * (u * v) := by ring
          _ = p ^ (1 + a + b) * (u * v) := by rw [← pow_succ', ← pow_add]; ring_nf
          _ = p ^ (2 * e) * (u * v) := by rw [show 1 + a + b = 2 * e by omega]
          _ = k * k := heq
      have hx_le : x ≤ k := hxa
      have hpx_gt : k < p * x := by rwa [← hpx_eq]
      have hcomb_mul : x * (p * x + p * y) ≤ x * ((p + 1) * k) := by
        have h1 : x * (p * x + p * y) = p * x * x + k * k := by
          calc x * (p * x + p * y) = p * x * x + p * x * y := by ring
            _ = p * x * x + k * k := by rw [hpxy]
        rw [h1]
        nlinarith only [hx_le, hpx_gt]
      have hcomb : p * x + p * y ≤ (p + 1) * k := Nat.le_of_mul_le_mul_left hcomb_mul hx_pos
      calc (p - 1) * (∑ j ∈ S, min (p ^ j * u) (p ^ (2 * e - j) * v))
        _ ≤ (p - 1) * ((∑ j ∈ L, p ^ j * u) + (∑ j ∈ R, p ^ (2 * e - j) * v)) :=
            Nat.mul_le_mul_left _ hsum_split
        _ = (p - 1) * (∑ j ∈ L, p ^ j * u) + (p - 1) * (∑ j ∈ R, p ^ (2 * e - j) * v) := by ring
        _ ≤ p ^ (a + 1) * u + p ^ (b + 1) * v := Nat.add_le_add hL_sum hR_sum
        _ = p * x + p * y := by rw [hpx_eq, hpy_eq]
        _ ≤ (p + 1) * k := hcomb
    · -- R is empty: every j ∈ S satisfies p^j * u ≤ k
      have hR_empty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
      have h2e_mem : 2 * e ∈ S := Finset.mem_range.mpr (by omega)
      have h2e_L : p ^ (2 * e) * u ≤ k := by
        by_contra hlt
        have hmem : 2 * e ∈ R := Finset.mem_filter.mpr ⟨h2e_mem, hlt⟩
        rw [hR_empty] at hmem
        exact Finset.notMem_empty (2 * e) hmem
      have hL_sum : (p - 1) * (∑ j ∈ L, p ^ j * u) ≤ p ^ (2 * e + 1) * u := by
        have h1 : ∑ j ∈ L, p ^ j * u ≤ (∑ j ∈ S, p ^ j) * u := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
        calc (p - 1) * (∑ j ∈ L, p ^ j * u)
          _ ≤ (p - 1) * ((∑ j ∈ S, p ^ j) * u) := Nat.mul_le_mul_left _ h1
          _ = ((p - 1) * (∑ j ∈ S, p ^ j)) * u := by ring
          _ ≤ p ^ (2 * e + 1) * u := Nat.mul_le_mul_right u (geom_sum_le p (2 * e) hp)
      rw [hR_empty, Finset.sum_empty, add_zero] at hsum_split
      calc (p - 1) * (∑ j ∈ S, min (p ^ j * u) (p ^ (2 * e - j) * v))
        _ ≤ (p - 1) * (∑ j ∈ L, p ^ j * u) := Nat.mul_le_mul_left _ hsum_split
        _ ≤ p ^ (2 * e + 1) * u := hL_sum
        _ = p * (p ^ (2 * e) * u) := by rw [pow_succ']; ring
        _ ≤ p * k := Nat.mul_le_mul_left p h2e_L
        _ ≤ (p + 1) * k := Nat.mul_le_mul_right k (by omega)
  · -- L is empty: u > k, so p^(2e) * v < k
    have hL_empty : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
    have h0_mem : 0 ∈ S := Finset.mem_range.mpr (by omega)
    have hu_gt : k < u := by
      by_contra hle
      have h0_L : 0 ∈ L := Finset.mem_filter.mpr ⟨h0_mem, by simpa using Nat.le_of_not_lt hle⟩
      rw [hL_empty] at h0_L
      exact Finset.notMem_empty 0 h0_L
    have hpv_le : p ^ (2 * e) * v ≤ k := by
      by_contra hgt
      have hlt : k < p ^ (2 * e) * v := Nat.lt_of_not_ge hgt
      have h2 : u * (p ^ (2 * e) * v) = k * k := by rw [← heq]; ring
      nlinarith only [hu_gt, hlt, h2]
    have hR_sum : (p - 1) * (∑ j ∈ R, p ^ (2 * e - j) * v) ≤ p ^ (2 * e + 1) * v := by
      have hinj : Set.InjOn (fun j => 2 * e - j) (R : Set ℕ) := by
        intro j1 hj1 j2 hj2 heq'
        dsimp only at heq'
        have h1 : j1 ≤ 2 * e := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1; omega
        have h2 : j2 ≤ 2 * e := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj2).1; omega
        omega
      have himg : R.image (fun j => 2 * e - j) ⊆ S := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_range.mpr (by omega)
      have h1 : ∑ j ∈ R, p ^ (2 * e - j) * v ≤ (∑ i ∈ S, p ^ i) * v := by
        rw [Finset.sum_mul, ← Finset.sum_image (f := fun i => p ^ i * v) hinj]
        exact Finset.sum_le_sum_of_subset himg
      calc (p - 1) * (∑ j ∈ R, p ^ (2 * e - j) * v)
        _ ≤ (p - 1) * ((∑ i ∈ S, p ^ i) * v) := Nat.mul_le_mul_left _ h1
        _ = ((p - 1) * (∑ i ∈ S, p ^ i)) * v := by ring
        _ ≤ p ^ (2 * e + 1) * v := Nat.mul_le_mul_right v (geom_sum_le p (2 * e) hp)
    rw [hL_empty, Finset.sum_empty, zero_add] at hsum_split
    calc (p - 1) * (∑ j ∈ S, min (p ^ j * u) (p ^ (2 * e - j) * v))
      _ ≤ (p - 1) * (∑ j ∈ R, p ^ (2 * e - j) * v) := Nat.mul_le_mul_left _ hsum_split
      _ ≤ p ^ (2 * e + 1) * v := hR_sum
      _ = p * (p ^ (2 * e) * v) := by rw [pow_succ']; ring
      _ ≤ p * k := Nat.mul_le_mul_left p hpv_le
      _ ≤ (p + 1) * k := Nat.mul_le_mul_right k (by omega)

/-- General one-prime geometric divisor-sum upper bound for squares. -/
theorem one_prime_divisor_bound (k p : ℕ) (hk : 0 < k) (hp : p.Prime) :
    (p - 1) * (∑ d ∈ (k * k).divisors, min d (k * k / d)) ≤
      (p + 1) * k * ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card := by
  set e := k.factorization p
  set m := k / p ^ e
  have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
  have hk_eq : p ^ e * m = k := Nat.mul_div_cancel' hpe_dvd
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hk_eq.symm ▸ hk)
  have hp_ndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hk.ne'
  have hp_ndvd_m2 : ¬ p ∣ m * m := fun h => hp_ndvd_m ((hp.dvd_mul.mp h).elim id id)
  have hk2_eq : k * k = p ^ (2 * e) * (m * m) := by
    calc k * k = (p ^ e * m) * (p ^ e * m) := by rw [hk_eq]
      _ = (p ^ e * p ^ e) * (m * m) := by ring
      _ = p ^ (2 * e) * (m * m) := by rw [← pow_add, show e + e = 2 * e by omega]
  have hbij :
      ∑ d ∈ (k * k).divisors, min d (k * k / d) =
        ∑ z ∈ (Finset.range (2 * e + 1)) ×ˢ (m * m).divisors,
          min (p ^ z.1 * z.2) (k * k / (p ^ z.1 * z.2)) := by
    symm
    refine Finset.sum_bij (fun z _ => p ^ z.1 * z.2) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hj, hu⟩ := Finset.mem_product.mp hz
      have hj_le : z.1 ≤ 2 * e := by have := Finset.mem_range.mp hj; omega
      have h1 : p ^ z.1 ∣ p ^ (2 * e) := pow_dvd_pow p hj_le
      have h2 : z.2 ∣ m * m := Nat.dvd_of_mem_divisors hu
      exact Nat.mem_divisors.mpr ⟨hk2_eq.symm ▸ Nat.mul_dvd_mul h1 h2, (Nat.mul_pos hk hk).ne'⟩
    · intro z1 hz1 z2 hz2 heq'
      obtain ⟨_, hu1⟩ := Finset.mem_product.mp hz1
      obtain ⟨_, hu2⟩ := Finset.mem_product.mp hz2
      have hu1_pos : 0 < z1.2 := Nat.pos_of_mem_divisors hu1
      have hu2_pos : 0 < z2.2 := Nat.pos_of_mem_divisors hu2
      have hnd1 : ¬ p ∣ z1.2 := fun h => hp_ndvd_m2 (h.trans (Nat.dvd_of_mem_divisors hu1))
      have hnd2 : ¬ p ∣ z2.2 := fun h => hp_ndvd_m2 (h.trans (Nat.dvd_of_mem_divisors hu2))
      have hf1 : (p ^ z1.1 * z1.2).factorization p = z1.1 := by
        rw [Nat.factorization_mul (pow_pos hp.pos _).ne' hu1_pos.ne', Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnd1, add_zero]
      have hf2 : (p ^ z2.1 * z2.2).factorization p = z2.1 := by
        rw [Nat.factorization_mul (pow_pos hp.pos _).ne' hu2_pos.ne', Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnd2, add_zero]
      have hj_eq : z1.1 = z2.1 := hf1.symm.trans (congrArg (fun n => n.factorization p) heq' |>.trans hf2)
      have hu_eq : z1.2 = z2.2 := Nat.mul_left_cancel (pow_pos hp.pos z2.1) (by rw [hj_eq] at heq'; exact heq')
      exact Prod.ext hj_eq hu_eq
    · intro d hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_dvd : d ∣ p ^ (2 * e) * (m * m) := hk2_eq ▸ Nat.dvd_of_mem_divisors hd
      let j := d.factorization p
      let u := d / p ^ j
      have hd_eq : p ^ j * u = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
      have hj_le : j ≤ 2 * e := by
        have hfac := ((Nat.factorization_le_iff_dvd hd_pos.ne'
          (Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos hm_pos hm_pos)).ne').mpr hd_dvd) p
        rw [Nat.factorization_mul (pow_pos hp.pos _).ne' (Nat.mul_pos hm_pos hm_pos).ne',
          Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hp_ndvd_m2, add_zero] at hfac
        exact hfac
      have hu_cop : Nat.Coprime u (p ^ (2 * e)) :=
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hd_pos.ne')).symm).pow_right (2 * e)
      have hu_dvd : u ∣ m * m := by
        have h1 : u ∣ p ^ (2 * e) * (m * m) := (dvd_mul_left u (p ^ j)).trans (hd_eq.symm ▸ hd_dvd)
        exact hu_cop.dvd_of_dvd_mul_left h1
      exact ⟨(j, u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Nat.mem_divisors.mpr ⟨hu_dvd, (Nat.mul_pos hm_pos hm_pos).ne'⟩⟩, hd_eq⟩
    · intro z _; rfl
  rw [hbij, Finset.sum_product_right, Finset.mul_sum]
  calc ∑ u ∈ (m * m).divisors, (p - 1) * ∑ j ∈ Finset.range (2 * e + 1),
          min (p ^ j * u) (k * k / (p ^ j * u))
    _ ≤ ∑ _u ∈ (m * m).divisors, ((p + 1) * k) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu
        have hu_dvd : u ∣ m * m := Nat.dvd_of_mem_divisors hu
        set v := m * m / u
        have huv : u * v = m * m := Nat.mul_div_cancel' hu_dvd
        have hv_pos : 0 < v := Nat.pos_of_mul_pos_left (huv.symm ▸ Nat.mul_pos hm_pos hm_pos)
        have hterm : ∀ j ∈ Finset.range (2 * e + 1),
            k * k / (p ^ j * u) = p ^ (2 * e - j) * v := by
          intro j hj
          have hj_le : j ≤ 2 * e := by have := Finset.mem_range.mp hj; omega
          have hmul : (p ^ j * u) * (p ^ (2 * e - j) * v) = k * k := by
            calc (p ^ j * u) * (p ^ (2 * e - j) * v)
              _ = (p ^ j * p ^ (2 * e - j)) * (u * v) := by ring
              _ = p ^ (j + (2 * e - j)) * (m * m) := by rw [← pow_add, huv]
              _ = p ^ (2 * e) * (m * m) := by rw [show j + (2 * e - j) = 2 * e by omega]
              _ = k * k := hk2_eq.symm
          rw [← hmul, Nat.mul_div_cancel_left _ (Nat.mul_pos (pow_pos hp.pos j) hu_pos)]
        have hcongr : ∑ j ∈ Finset.range (2 * e + 1), min (p ^ j * u) (k * k / (p ^ j * u)) =
            ∑ j ∈ Finset.range (2 * e + 1), min (p ^ j * u) (p ^ (2 * e - j) * v) :=
          Finset.sum_congr rfl fun j hj => by rw [hterm j hj]
        rw [hcongr]
        exact geom_min_bound p k u v e hp.two_le hu_pos hv_pos (by rw [huv, hk2_eq])
    _ = ((p + 1) * k) * (m * m).divisors.card := by simp [Nat.mul_comm]

/-! ### Section 2: Fast divisor-count bound & witness table for `62 ≤ k ≤ 2401` -/

private def isChainLt : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isChainLt (b :: rest)

private lemma isChainLt_pairwise (L : List ℕ) (h : isChainLt L = true) :
    L.Pairwise (· < ·) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.pairwise_singleton _ _
    | cons b tail =>
      simp only [isChainLt, Bool.and_eq_true, Nat.blt_eq] at h
      have hpw := ih h.2
      refine List.Pairwise.cons ?_ hpw
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact h.1
      · exact lt_trans h.1 (List.rel_of_pairwise_cons hpw hxt)

private lemma S1_ge_of_sorted_list {B s1 : ℕ} (hB : 0 < B) (L : List ℕ)
    (hcheck : (isChainLt L && L.all (fun d => (B % d == 0) && Nat.blt (d * d) B) && (L.sum == s1)) = true) :
    s1 ≤ S1 B := by
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Nat.blt_eq] at hcheck
  obtain ⟨⟨hch, hall⟩, hsum⟩ := hcheck
  have hnd : L.Nodup := (isChainLt_pairwise L hch).imp (fun h => Nat.ne_of_lt h)
  have hsub : L.toFinset ⊆ B.divisors.filter (fun d => d * d < B) := by
    intro d hd
    have hmem : d ∈ L := List.mem_toFinset.mp hd
    have ⟨hmod, hsq⟩ := hall d hmem
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hB.ne'⟩, hsq⟩
  calc s1 = L.sum := hsum.symm
    _ = ∑ d ∈ L.toFinset, d := by simpa using (List.sum_toFinset id hnd).symm
    _ ≤ ∑ d ∈ B.divisors.filter (fun d => d * d < B), d :=
        Finset.sum_le_sum_of_subset hsub
    _ = S1 B := rfl

private lemma S1_3780_ge : 504 ≤ S1 3780 :=
  S1_ge_of_sorted_list (by decide) [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 18, 20, 21, 27, 28, 30, 35, 36, 42, 45, 54, 60] (by decide +kernel)
private lemma S1_6720_ge : 753 ≤ S1 6720 :=
  S1_ge_of_sorted_list (by decide) [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16, 20, 21, 24, 28, 30, 32, 35, 40, 42, 48, 56, 60, 64, 70, 80] (by decide +kernel)
private lemma S1_13860_ge : 1352 ≤ S1 13860 :=
  S1_ge_of_sorted_list (by decide) [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 28, 30, 33, 35, 36, 42, 44, 45, 55, 60, 63, 66, 70, 77, 84, 90, 99, 105, 110] (by decide +kernel)
private lemma S1_27720_ge : 2477 ≤ S1 27720 :=
  S1_ge_of_sorted_list (by decide) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 28, 30, 33, 35, 36, 40, 42, 44, 45, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 110, 120, 126, 132, 140, 154, 165] (by decide +kernel)
private lemma S1_43680_ge : 3013 ≤ S1 43680 :=
  S1_ge_of_sorted_list (by decide) [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 20, 21, 24, 26, 28, 30, 32, 35, 39, 40, 42, 48, 52, 56, 60, 65, 70, 78, 80, 84, 91, 96, 104, 105, 112, 120, 130, 140, 156, 160, 168, 182, 195, 208] (by decide +kernel)
private lemma S1_83160_ge : 5479 ≤ S1 83160 :=
  S1_ge_of_sorted_list (by decide) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 27, 28, 30, 33, 35, 36, 40, 42, 44, 45, 54, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 108, 110, 120, 126, 132, 135, 140, 154, 165, 168, 180, 189, 198, 210, 216, 220, 231, 252, 264, 270, 280] (by decide +kernel)
private lemma S1_166320_ge : 9400 ≤ S1 166320 :=
  S1_ge_of_sorted_list (by decide) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 24, 27, 28, 30, 33, 35, 36, 40, 42, 44, 45, 48, 54, 55, 56, 60, 63, 66, 70, 72, 77, 80, 84, 88, 90, 99, 105, 108, 110, 112, 120, 126, 132, 135, 140, 144, 154, 165, 168, 176, 180, 189, 198, 210, 216, 220, 231, 240, 252, 264, 270, 280, 297, 308, 315, 330, 336, 360, 378, 385, 396] (by decide +kernel)
private lemma S1_332640_ge : 15413 ≤ S1 332640 :=
  S1_ge_of_sorted_list (by decide) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 24, 27, 28, 30, 32, 33, 35, 36, 40, 42, 44, 45, 48, 54, 55, 56, 60, 63, 66, 70, 72, 77, 80, 84, 88, 90, 96, 99, 105, 108, 110, 112, 120, 126, 132, 135, 140, 144, 154, 160, 165, 168, 176, 180, 189, 198, 210, 216, 220, 224, 231, 240, 252, 264, 270, 280, 288, 297, 308, 315, 330, 336, 352, 360, 378, 385, 396, 420, 432, 440, 462, 480, 495, 504, 528, 540, 560] (by decide +kernel)
private lemma S1_665280_ge : 24620 ≤ S1 665280 :=
  S1_ge_of_sorted_list (by decide) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 24, 27, 28, 30, 32, 33, 35, 36, 40, 42, 44, 45, 48, 54, 55, 56, 60, 63, 64, 66, 70, 72, 77, 80, 84, 88, 90, 96, 99, 105, 108, 110, 112, 120, 126, 132, 135, 140, 144, 154, 160, 165, 168, 176, 180, 189, 192, 198, 210, 216, 220, 224, 231, 240, 252, 264, 270, 280, 288, 297, 308, 315, 320, 330, 336, 352, 360, 378, 385, 396, 420, 432, 440, 448, 462, 480, 495, 504, 528, 540, 560, 576, 594, 616, 630, 660, 672, 693, 704, 720, 756, 770, 792] (by decide +kernel)
private lemma S1_1441440_ge : 45819 ≤ S1 1441440 :=
  S1_ge_of_sorted_list (by decide) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 26, 28, 30, 32, 33, 35, 36, 39, 40, 42, 44, 45, 48, 52, 55, 56, 60, 63, 65, 66, 70, 72, 77, 78, 80, 84, 88, 90, 91, 96, 99, 104, 105, 110, 112, 117, 120, 126, 130, 132, 140, 143, 144, 154, 156, 160, 165, 168, 176, 180, 182, 195, 198, 208, 210, 220, 224, 231, 234, 240, 252, 260, 264, 273, 280, 286, 288, 308, 312, 315, 330, 336, 352, 360, 364, 385, 390, 396, 416, 420, 429, 440, 455, 462, 468, 480, 495, 504, 520, 528, 546, 560, 572, 585, 616, 624, 630, 660, 672, 693, 715, 720, 728, 770, 780, 792, 819, 840, 858, 880, 910, 924, 936, 990, 1001, 1008, 1040, 1056, 1092, 1120, 1144, 1155, 1170] (by decide +kernel)
private lemma S1_2162160_ge : 61325 ≤ S1 2162160 :=
  S1_ge_of_sorted_list (by decide) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 33, 35, 36, 39, 40, 42, 44, 45, 48, 52, 54, 55, 56, 60, 63, 65, 66, 70, 72, 77, 78, 80, 84, 88, 90, 91, 99, 104, 105, 108, 110, 112, 117, 120, 126, 130, 132, 135, 140, 143, 144, 154, 156, 165, 168, 176, 180, 182, 189, 195, 198, 208, 210, 216, 220, 231, 234, 240, 252, 260, 264, 270, 273, 280, 286, 297, 308, 312, 315, 330, 336, 351, 360, 364, 378, 385, 390, 396, 420, 429, 432, 440, 455, 462, 468, 495, 504, 520, 528, 540, 546, 560, 572, 585, 594, 616, 624, 630, 660, 693, 702, 715, 720, 728, 756, 770, 780, 792, 819, 840, 858, 880, 910, 924, 936, 945, 990, 1001, 1008, 1040, 1080, 1092, 1144, 1155, 1170, 1188, 1232, 1260, 1287, 1320, 1365, 1386, 1404, 1430, 1456] (by decide +kernel)
private lemma S1_2882880_ge : 72685 ≤ S1 2882880 :=
  S1_ge_of_sorted_list (by decide) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 26, 28, 30, 32, 33, 35, 36, 39, 40, 42, 44, 45, 48, 52, 55, 56, 60, 63, 64, 65, 66, 70, 72, 77, 78, 80, 84, 88, 90, 91, 96, 99, 104, 105, 110, 112, 117, 120, 126, 130, 132, 140, 143, 144, 154, 156, 160, 165, 168, 176, 180, 182, 192, 195, 198, 208, 210, 220, 224, 231, 234, 240, 252, 260, 264, 273, 280, 286, 288, 308, 312, 315, 320, 330, 336, 352, 360, 364, 385, 390, 396, 416, 420, 429, 440, 448, 455, 462, 468, 480, 495, 504, 520, 528, 546, 560, 572, 576, 585, 616, 624, 630, 660, 672, 693, 704, 715, 720, 728, 770, 780, 792, 819, 832, 840, 858, 880, 910, 924, 936, 960, 990, 1001, 1008, 1040, 1056, 1092, 1120, 1144, 1155, 1170, 1232, 1248, 1260, 1287, 1320, 1344, 1365, 1386, 1430, 1440, 1456, 1540, 1560, 1584, 1638, 1680] (by decide +kernel)

private def witnessList : List (ℕ × ℕ) :=
  [(2882880, 72685), (2162160, 61325), (1441440, 45819), (665280, 24620),
   (332640, 15413), (166320, 9400), (83160, 5479), (43680, 3013),
   (27720, 2477), (13860, 1352), (6720, 753), (3780, 504)]

private lemma witnessList_valid : ∀ pair ∈ witnessList, 0 < pair.1 ∧ pair.2 ≤ S1 pair.1 := by
  intro pair hmem
  simp only [witnessList, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, S1_2882880_ge⟩
  · exact ⟨by decide, S1_2162160_ge⟩
  · exact ⟨by decide, S1_1441440_ge⟩
  · exact ⟨by decide, S1_665280_ge⟩
  · exact ⟨by decide, S1_332640_ge⟩
  · exact ⟨by decide, S1_166320_ge⟩
  · exact ⟨by decide, S1_83160_ge⟩
  · exact ⟨by decide, S1_43680_ge⟩
  · exact ⟨by decide, S1_27720_ge⟩
  · exact ⟨by decide, S1_13860_ge⟩
  · exact ⟨by decide, S1_6720_ge⟩
  · exact ⟨by decide, S1_3780_ge⟩

private def stripAux : ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ)
  | 0, n, _, e => (n, e)
  | fuel + 1, n, p, e =>
    if n % p == 0 then stripAux fuel (n / p) p (e + 1) else (n, e)

private lemma stripAux_spec (fuel n p e : ℕ) (hp : p.Prime) (hn : 0 < n) :
    let r := stripAux fuel n p e
    n * p ^ e = r.1 * p ^ r.2 ∧ 0 < r.1 ∧ (n < 2 ^ fuel → ¬ p ∣ r.1) := by
  induction fuel generalizing n e with
  | zero =>
    refine ⟨rfl, hn, fun hlt => by omega⟩
  | succ f ih =>
    simp only [stripAux]
    split_ifs with hdvd
    · have hdiv : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdvd)
      have hq_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdiv) hp.pos
      have hq_eq : p * (n / p) = n := Nat.mul_div_cancel' hdiv
      have hrec := ih (n / p) (e + 1) hq_pos
      refine ⟨?_, hrec.2.1, fun hlt => hrec.2.2 ?_⟩
      · rw [← hrec.1]
        calc n * p ^ e = (p * (n / p)) * p ^ e := by rw [hq_eq]
          _ = (n / p) * p ^ (e + 1) := by rw [pow_succ']; ring
      · have h2 : 2 * (n / p) ≤ n := by
          have := hp.two_le
          nlinarith [hq_eq]
        rw [pow_succ'] at hlt
        omega
    · have hndvd : ¬ p ∣ n := fun h => hdvd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      exact ⟨rfl, hn, fun _ => hndvd⟩

private def stripP (n p : ℕ) : ℕ × ℕ := stripAux 12 n p 0

private lemma stripP_eq_ordCompl {n p : ℕ} (hp : p.Prime) (hn : 0 < n) (hsmall : n ≤ 2401) :
    (stripP n p).1 = n / p ^ (n.factorization p) ∧ (stripP n p).2 = n.factorization p := by
  have h := stripAux_spec 12 n p 0 hp hn
  simp only [pow_zero, mul_one] at h
  have hndvd : ¬ p ∣ (stripP n p).1 := h.2.2 (by omega)
  have heq : n = (stripP n p).1 * p ^ (stripP n p).2 := h.1
  have hrpos : 0 < (stripP n p).1 := h.2.1
  have hf : n.factorization p = (stripP n p).2 := by
    conv_lhs => rw [heq]
    rw [Nat.factorization_mul hrpos.ne' (pow_pos hp.pos _).ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add, hp.factorization_pow, Finsupp.single_eq_same]
  refine ⟨?_, hf.symm⟩
  rw [hf]
  conv_rhs => arg 1; rw [heq]
  rw [Nat.mul_div_cancel _ (pow_pos hp.pos _)]

private def primes15 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def tauSqAux : List ℕ → ℕ → ℕ → ℕ
  | [], n, acc => if Nat.ble n 1 then acc else acc * 3
  | p :: ps, n, acc =>
    if Nat.ble n 1 then acc
    else
      let r := stripP n p
      tauSqAux ps r.1 (acc * (2 * r.2 + 1))

private def tauSq15 (n : ℕ) : ℕ := tauSqAux primes15 n 1

private lemma card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  classical
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun z => z.1 * z.2) := by
    intro d hd
    obtain ⟨hdvd, hne⟩ := Nat.mem_divisors.mp hd
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hne
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hne
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hne)
    let u := d.gcd a
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left a hd_pos
    have hu_a : u ∣ a := Nat.gcd_dvd_right d a
    have hu_d : u ∣ d := Nat.gcd_dvd_left d a
    have huv : u * (d / u) = d := Nat.mul_div_cancel' hu_d
    have hcop : Nat.Coprime (d / u) (a / u) := Nat.coprime_div_gcd_div_gcd hu_pos
    have hmul_dvd : u * (d / u) ∣ u * ((a / u) * b) := by
      rw [huv, ← Nat.mul_assoc, Nat.mul_div_cancel' hu_a]
      exact hdvd
    have hv_b : d / u ∣ b := hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hu_pos).mp hmul_dvd)
    exact Finset.mem_image.mpr ⟨(u, d / u),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu_a, ha0⟩, Nat.mem_divisors.mpr ⟨hv_b, hb0⟩⟩, huv⟩
  calc (a * b).divisors.card
    _ ≤ ((a.divisors ×ˢ b.divisors).image (fun z => z.1 * z.2)).card := Finset.card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

private lemma tauSqAux_ge (ps : List ℕ) (n acc : ℕ) (hn : 0 < n) (hsmall : n ≤ 2401)
    (hprime : ∀ p ∈ ps, p.Prime)
    (hrem : ∀ q : ℕ, q.Prime → q ∣ n → (q ∈ ps ∨ 53 ≤ q)) :
    (n * n).divisors.card * acc ≤ tauSqAux ps n acc := by
  induction ps generalizing n acc with
  | nil =>
    simp only [tauSqAux]
    split_ifs with h1
    · have hle1 : n ≤ 1 := Nat.ble_eq.mp h1
      have hn1 : n = 1 := by omega
      subst hn1; simp
    · have hgt1 : ¬ n ≤ 1 := fun h => h1 (Nat.ble_eq.mpr h)
      have hge2 : 2 ≤ n := by omega
      have hnp : n.Prime := by
        by_contra hnot
        let q := n.minFac
        have hqp : q.Prime := Nat.minFac_prime (by omega)
        have hqd : q ∣ n := Nat.minFac_dvd n
        have hq53 : 53 ≤ q := (hrem q hqp hqd).resolve_left (by simp)
        have hqsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
        have : 53 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq53 2
        omega
      have hcard : (n * n).divisors.card = 3 := by
        rw [← sq, Nat.divisors_prime_pow hnp, Finset.card_map, Finset.card_range]
      rw [hcard, Nat.mul_comm]
  | cons p ps ih =>
    simp only [tauSqAux]
    split_ifs with h1
    · have hle1 : n ≤ 1 := Nat.ble_eq.mp h1
      have hn1 : n = 1 := by omega
      subst hn1; simp
    · have hp : p.Prime := hprime p List.mem_cons_self
      have hsp := stripAux_spec 12 n p 0 hp hn
      simp only [pow_zero, mul_one] at hsp
      set r := (stripP n p).1
      set e := (stripP n p).2
      have hne : n = r * p ^ e := hsp.1
      have hr_pos : 0 < r := hsp.2.1
      have hr_ndvd : ¬ p ∣ r := hsp.2.2 (by omega)
      have hr_le : r ≤ 2401 := by
        have : r ≤ r * p ^ e := Nat.le_mul_of_pos_right r (pow_pos hp.pos e)
        omega
      have hrem' : ∀ q : ℕ, q.Prime → q ∣ r → (q ∈ ps ∨ 53 ≤ q) := by
        intro q hqp hqd
        have hqn : q ∣ n := hne ▸ dvd_mul_of_dvd_left hqd (p ^ e)
        rcases hrem q hqp hqn with hmem | h53
        · rcases List.mem_cons.mp hmem with rfl | hps
          · exact False.elim (hr_ndvd hqd)
          · exact Or.inl hps
        · exact Or.inr h53
      have hcard_split : (n * n).divisors.card ≤ (r * r).divisors.card * (2 * e + 1) := by
        have hsq : n * n = (r * r) * p ^ (2 * e) := by
          rw [hne]; ring_nf
        rw [hsq]
        calc ((r * r) * p ^ (2 * e)).divisors.card
          _ ≤ (r * r).divisors.card * (p ^ (2 * e)).divisors.card := card_divisors_mul_le _ _
          _ = (r * r).divisors.card * (2 * e + 1) := by
              rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      have hih := ih r (acc * (2 * e + 1)) hr_pos hr_le
        (fun q hq => hprime q (List.mem_cons_of_mem p hq)) hrem'
      calc (n * n).divisors.card * acc
        _ ≤ ((r * r).divisors.card * (2 * e + 1)) * acc := Nat.mul_le_mul_right acc hcard_split
        _ = (r * r).divisors.card * (acc * (2 * e + 1)) := by ring
        _ ≤ tauSqAux ps r (acc * (2 * e + 1)) := hih

private lemma tauSq15_ge {n : ℕ} (hn : 0 < n) (hsmall : n ≤ 2401) :
    (n * n).divisors.card ≤ tauSq15 n := by
  have h := tauSqAux_ge primes15 n 1 hn hsmall
    (by intro p hp; simp only [primes15, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by intro q hqp _
        by_cases h53 : 53 ≤ q
        · exact Or.inr h53
        · left
          have hlt : q < 53 := by omega
          interval_cases q <;> first | (exfalso; revert hqp; decide) | decide)
  simpa only [mul_one, tauSq15] using h

private def prodPows : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodPows rest

private def genDivs : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := genDivs rest
    (List.range (e + 1)).flatMap fun j => ds.map (fun d => p ^ j * d)

private lemma mem_genDivs_of_dvd (fs : List (ℕ × ℕ)) (hpr : ∀ pe ∈ fs, pe.1.Prime) :
    ∀ d : ℕ, d ∣ prodPows fs → d ∈ genDivs fs := by
  induction fs with
  | nil =>
    intro d hd
    simp only [prodPows] at hd
    rw [Nat.dvd_one.mp hd]
    simp [genDivs]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    intro d hd
    simp only [prodPows] at hd
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd
    have hp : p.Prime := hpr (p, e) List.mem_cons_self
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
    have hv_mem : v ∈ genDivs rest := ih (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) v hv
    simp only [genDivs, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨j, Nat.lt_succ_of_le hj, v, hv_mem, rfl⟩

private lemma sum_toFinset_le (L : List ℕ) : (∑ d ∈ L.toFinset, d) ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.toFinset_cons, List.sum_cons]
    by_cases h : a ∈ rest.toFinset
    · rw [Finset.insert_eq_of_mem h]; omega
    · rw [Finset.sum_insert h]; omega

private lemma S2_sq_le_genDivs (k : ℕ) (_hk : 0 < k) (fs : List (ℕ × ℕ))
    (hpr : ∀ pe ∈ fs, pe.1.Prime) (heq : prodPows fs = k) :
    S2 (k * k) ≤ ((genDivs (fs.map fun pe => (pe.1, 2 * pe.2))).filter (fun d => Nat.ble d k)).sum := by
  have hprod2 : prodPows (fs.map fun pe => (pe.1, 2 * pe.2)) = k * k := by
    rw [← heq]
    clear heq _hk hpr k
    induction fs with
    | nil => rfl
    | cons pe rest ih =>
      rcases pe with ⟨p, e⟩
      simp only [List.map_cons, prodPows]
      rw [show 2 * e = e + e by omega, pow_add, ih]
      ring
  let L := (genDivs (fs.map fun pe => (pe.1, 2 * pe.2))).filter (fun d => Nat.ble d k)
  have hsub : (k * k).divisors.filter (fun d => d * d ≤ k * k) ⊆ L.toFinset := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    have hdle : d ≤ k := by nlinarith
    rw [List.mem_toFinset, List.mem_filter, Nat.ble_eq]
    refine ⟨mem_genDivs_of_dvd _ (fun pe hpe => ?_) d (hprod2.symm ▸ hd.1.1), hdle⟩
    obtain ⟨pe0, hpe0, rfl⟩ := List.mem_map.mp hpe
    exact hpr pe0 hpe0
  calc S2 (k * k)
    _ = ∑ d ∈ (k * k).divisors.filter (fun d => d * d ≤ k * k), d := rfl
    _ ≤ ∑ d ∈ L.toFinset, d := Finset.sum_le_sum_of_subset hsub
    _ ≤ L.sum := sum_toFinset_le L

private def smallPrimes10 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 37]

private lemma smallPrimes10_prime : ∀ p ∈ smallPrimes10, p.Prime := by
  intro p hp
  simp only [smallPrimes10, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def exactCases1 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
[
  (66, 3780, [(2, 1), (3, 1), (11, 1)]),
  (72, 3780, [(2, 3), (3, 2)]),
  (78, 3780, [(2, 1), (3, 1), (13, 1)]),
  (84, 6720, [(2, 2), (3, 1), (7, 1)]),
  (90, 6720, [(2, 1), (3, 2), (5, 1)]),
  (102, 3780, [(2, 1), (3, 1), (17, 1)]),
  (110, 3780, [(2, 1), (5, 1), (11, 1)]),
  (114, 3780, [(2, 1), (3, 1), (19, 1)]),
  (120, 13860, [(2, 3), (3, 1), (5, 1)]),
  (132, 13860, [(2, 2), (3, 1), (11, 1)]),
  (140, 13860, [(2, 2), (5, 1), (7, 1)]),
  (156, 13860, [(2, 2), (3, 1), (13, 1)]),
  (180, 27720, [(2, 2), (3, 2), (5, 1)]),
  (204, 13860, [(2, 2), (3, 1), (17, 1)]),
  (210, 43680, [(2, 1), (3, 1), (5, 1), (7, 1)]),
  (228, 13860, [(2, 2), (3, 1), (19, 1)]),
  (240, 43680, [(2, 4), (3, 1), (5, 1)]),
  (252, 43680, [(2, 2), (3, 2), (7, 1)]),
  (260, 27720, [(2, 2), (5, 1), (13, 1)]),
  (264, 27720, [(2, 3), (3, 1), (11, 1)]),
  (276, 27720, [(2, 2), (3, 1), (23, 1)]),
  (280, 43680, [(2, 3), (5, 1), (7, 1)]),
  (286, 13860, [(2, 1), (11, 1), (13, 1)]),
  (330, 83160, [(2, 1), (3, 1), (5, 1), (11, 1)]),
  (360, 83160, [(2, 3), (3, 2), (5, 1)]),
  (390, 83160, [(2, 1), (3, 1), (5, 1), (13, 1)]),
  (396, 83160, [(2, 2), (3, 2), (11, 1)]),
  (420, 166320, [(2, 2), (3, 1), (5, 1), (7, 1)]),
  (504, 166320, [(2, 3), (3, 2), (7, 1)]),
  (510, 83160, [(2, 1), (3, 1), (5, 1), (17, 1)])
]

private def exactCases2 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
[
  (546, 166320, [(2, 1), (3, 1), (7, 1), (13, 1)]),
  (570, 83160, [(2, 1), (3, 1), (5, 1), (19, 1)]),
  (630, 332640, [(2, 1), (3, 2), (5, 1), (7, 1)]),
  (660, 332640, [(2, 2), (3, 1), (5, 1), (11, 1)]),
  (720, 332640, [(2, 4), (3, 2), (5, 1)]),
  (780, 332640, [(2, 2), (3, 1), (5, 1), (13, 1)]),
  (792, 332640, [(2, 3), (3, 2), (11, 1)]),
  (840, 665280, [(2, 3), (3, 1), (5, 1), (7, 1)]),
  (924, 665280, [(2, 2), (3, 1), (7, 1), (11, 1)]),
  (990, 665280, [(2, 1), (3, 2), (5, 1), (11, 1)]),
  (1020, 665280, [(2, 2), (3, 1), (5, 1), (17, 1)]),
  (1092, 665280, [(2, 2), (3, 1), (7, 1), (13, 1)]),
  (1122, 332640, [(2, 1), (3, 1), (11, 1), (17, 1)]),
  (1140, 665280, [(2, 2), (3, 1), (5, 1), (19, 1)]),
  (1170, 665280, [(2, 1), (3, 2), (5, 1), (13, 1)]),
  (1200, 665280, [(2, 4), (3, 1), (5, 2)]),
  (1260, 1441440, [(2, 2), (3, 2), (5, 1), (7, 1)]),
  (1320, 1441440, [(2, 3), (3, 1), (5, 1), (11, 1)]),
  (1380, 665280, [(2, 2), (3, 1), (5, 1), (23, 1)]),
  (1560, 1441440, [(2, 3), (3, 1), (5, 1), (13, 1)]),
  (1680, 2162160, [(2, 4), (3, 1), (5, 1), (7, 1)]),
  (1848, 1441440, [(2, 3), (3, 1), (7, 1), (11, 1)]),
  (1980, 2162160, [(2, 2), (3, 2), (5, 1), (11, 1)]),
  (2040, 1441440, [(2, 3), (3, 1), (5, 1), (17, 1)]),
  (2184, 2162160, [(2, 3), (3, 1), (7, 1), (13, 1)]),
  (2220, 1441440, [(2, 2), (3, 1), (5, 1), (37, 1)]),
  (2244, 1441440, [(2, 2), (3, 1), (11, 1), (17, 1)]),
  (2280, 2162160, [(2, 3), (3, 1), (5, 1), (19, 1)]),
  (2310, 2882880, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (2340, 2162160, [(2, 2), (3, 2), (5, 1), (13, 1)])
]

private def exactCases : List (ℕ × ℕ × List (ℕ × ℕ)) := exactCases1 ++ exactCases2

private def exactCheckEntry (entry : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let k := entry.1
  let B := entry.2.1
  let fs := entry.2.2
  fs.all (fun pe => smallPrimes10.any (fun q => pe.1 == q)) &&
  (prodPows fs == k) &&
  let s2 := ((genDivs (fs.map fun pe => (pe.1, 2 * pe.2))).filter (fun d => Nat.ble d k)).sum
  witnessList.any fun w => (w.1 == B) && Nat.blt B (k * k) && Nat.ble s2 w.2

private lemma exactCheck1_true : exactCases1.all exactCheckEntry = true := by decide +kernel
private lemma exactCheck2_true : exactCases2.all exactCheckEntry = true := by decide +kernel

private lemma exactCheckAll_true : exactCases.all exactCheckEntry = true := by
  simp only [exactCases, List.all_append, exactCheck1_true, exactCheck2_true, Bool.and_self]

private def bestWitness (k : ℕ) : Option (ℕ × ℕ) :=
  witnessList.find? (fun pair => Nat.blt pair.1 (k * k))

private def fastCheckOne (k : ℕ) : Bool :=
  match bestWitness k with
  | none => false
  | some (_, s1) =>
    let tk := tauSq15 k
    Nat.ble (k * (tk + 1)) (2 * s1) ||
    [2, 3, 5, 7].any fun p =>
      (k % p == 0) &&
      let mp := (stripP k p).1
      Nat.ble ((p + 1) * k * tauSq15 mp + (p - 1) * k) ((p - 1) * (2 * s1))

private def checkOne (k : ℕ) : Bool :=
  fastCheckOne k || exactCases.any (fun entry => entry.1 == k)

private def allRange : ℕ → ℕ → (ℕ → Bool) → Bool
  | _, 0, _ => true
  | lo, len + 1, f => f lo && allRange (lo + 1) len f

private lemma allRange_spec (lo len : ℕ) (f : ℕ → Bool) (h : allRange lo len f = true) :
    ∀ k : ℕ, lo ≤ k → k < lo + len → f k = true := by
  induction len generalizing lo with
  | zero => intro k h1 h2; omega
  | succ n ih =>
    intro k h1 h2
    simp only [allRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 k (by omega) (by omega)

private lemma rangeChunk1 : allRange 62 400 checkOne = true := by decide +kernel
private lemma rangeChunk2 : allRange 462 400 checkOne = true := by decide +kernel
private lemma rangeChunk3 : allRange 862 400 checkOne = true := by decide +kernel
private lemma rangeChunk4 : allRange 1262 400 checkOne = true := by decide +kernel
private lemma rangeChunk5 : allRange 1662 400 checkOne = true := by decide +kernel
private lemma rangeChunk6 : allRange 2062 340 checkOne = true := by decide +kernel

private lemma rangeCheck_k {k : ℕ} (hk1 : 62 ≤ k) (hk2 : k ≤ 2401) : checkOne k = true := by
  by_cases h1 : k < 462
  · exact allRange_spec 62 400 checkOne rangeChunk1 k hk1 h1
  · by_cases h2 : k < 862
    · exact allRange_spec 462 400 checkOne rangeChunk2 k (by omega) h2
    · by_cases h3 : k < 1262
      · exact allRange_spec 862 400 checkOne rangeChunk3 k (by omega) h3
      · by_cases h4 : k < 1662
        · exact allRange_spec 1262 400 checkOne rangeChunk4 k (by omega) h4
        · by_cases h5 : k < 2062
          · exact allRange_spec 1662 400 checkOne rangeChunk5 k (by omega) h5
          · exact allRange_spec 2062 340 checkOne rangeChunk6 k (by omega) (by omega)

private lemma small_range_proved (k : ℕ) (hk1 : 62 ≤ k) (hk2 : k ≤ 2401) :
    ∃ B : ℕ, 0 < B ∧ B < k * k ∧
      (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * S1 B := by
  have hk_pos : 0 < k := by omega
  have hcheck := rangeCheck_k hk1 hk2
  simp only [checkOne, Bool.or_eq_true] at hcheck
  rcases hcheck with hfast | hexact
  · unfold fastCheckOne at hfast
    cases hbw : bestWitness k with
    | none => simp [hbw] at hfast
    | some w =>
      rw [hbw] at hfast
      rcases w with ⟨B, s1⟩
      unfold bestWitness at hbw
      have hw_mem : (B, s1) ∈ witnessList := List.mem_of_find?_eq_some hbw
      have hBlt_b := List.find?_some hbw
      have hBlt : B < k * k := Nat.blt_eq.mp hBlt_b
      have ⟨hBpos, hS1⟩ := witnessList_valid (B, s1) hw_mem
      refine ⟨B, hBpos, hBlt, ?_⟩
      simp only [Bool.or_eq_true, Nat.ble_eq] at hfast
      rcases hfast with htau | h1p_any
      · have hup := square_upper k hk_pos
        rw [centered_sum k hk_pos] at hup
        have hge := tauSq15_ge hk_pos hk2
        calc (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k
          _ ≤ k * ((k * k).divisors.card + 1) := hup
          _ ≤ k * (tauSq15 k + 1) := Nat.mul_le_mul_left k (Nat.add_le_add_right hge 1)
          _ ≤ 2 * s1 := htau
          _ ≤ 2 * S1 B := Nat.mul_le_mul_left 2 hS1
      · obtain ⟨p, hp_mem, hp_ok⟩ := List.any_eq_true.mp h1p_any
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hp_ok
        have hp_prime : p.Prime := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
          rcases hp_mem with rfl | rfl | rfl | rfl <;> decide
        have hsp := stripP_eq_ordCompl hp_prime hk_pos hk2
        set m := k / p ^ (k.factorization p)
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hk_pos (Nat.ordProj_dvd k p)) (pow_pos hp_prime.pos _)
        have hm_le : m ≤ 2401 := (Nat.div_le_self k _).trans hk2
        have hm_tau : (m * m).divisors.card ≤ tauSq15 (stripP k p).1 := by
          rw [hsp.1]; exact tauSq15_ge hm_pos hm_le
        have h1p := one_prime_divisor_bound k p hk_pos hp_prime
        have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp_prime.one_lt
        have hmul : (p - 1) * ((∑ d ∈ (k * k).divisors, min d (k * k / d)) + k) ≤ (p - 1) * (2 * S1 B) := by
          calc (p - 1) * ((∑ d ∈ (k * k).divisors, min d (k * k / d)) + k)
            _ = (p - 1) * (∑ d ∈ (k * k).divisors, min d (k * k / d)) + (p - 1) * k := by ring
            _ ≤ (p + 1) * k * (m * m).divisors.card + (p - 1) * k := Nat.add_le_add_right h1p _
            _ ≤ (p + 1) * k * tauSq15 (stripP k p).1 + (p - 1) * k :=
                Nat.add_le_add_right (Nat.mul_le_mul_left _ hm_tau) _
            _ ≤ (p - 1) * (2 * s1) := hp_ok.2
            _ ≤ (p - 1) * (2 * S1 B) := Nat.mul_le_mul_left (p - 1) (Nat.mul_le_mul_left 2 hS1)
        exact Nat.le_of_mul_le_mul_left hmul hp1_pos
  · obtain ⟨entry, hentry_mem, hentry_eq⟩ := List.any_eq_true.mp hexact
    rcases entry with ⟨k0, B, fs⟩
    have hk_eq : k0 = k := beq_iff_eq.mp hentry_eq
    subst k0
    have hall := List.all_eq_true.mp exactCheckAll_true (k, B, fs) hentry_mem
    simp only [exactCheckEntry, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hall
    obtain ⟨⟨hpr_b, hprod_eq⟩, hw_any⟩ := hall
    obtain ⟨w, hw_mem, hw_ok⟩ := List.any_eq_true.mp hw_any
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, Nat.ble_eq] at hw_ok
    obtain ⟨⟨hw_eq, hBlt⟩, hs2_le⟩ := hw_ok
    have ⟨hBpos, hS1⟩ := witnessList_valid w hw_mem
    have hpr : ∀ pe ∈ fs, pe.1.Prime := by
      intro pe hpe
      obtain ⟨q, hq_mem, hq_eq⟩ := List.any_eq_true.mp (hpr_b pe hpe)
      rw [beq_iff_eq.mp hq_eq]
      exact smallPrimes10_prime q hq_mem
    have hS2_le : S2 (k * k) ≤ w.2 := (S2_sq_le_genDivs k hk_pos fs hpr hprod_eq).trans hs2_le
    refine ⟨w.1, hBpos, hw_eq ▸ hBlt, ?_⟩
    have hsum_eq := centered_sum k hk_pos
    omega

/-! ### Section 3: Scaled-witness sufficiency and small-divisor elimination for `k ≥ 2402` -/

private lemma sqrt_1441440 : Nat.sqrt 1441440 = 1200 := by
  have h1 : 1200 * 1200 ≤ 1441440 := by decide
  have h2 : 1441440 < 1201 * 1201 := by decide
  exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr h2)) (Nat.le_sqrt.mpr h1)

private lemma scaled_witness_suff (k B c : ℕ) (_hk : 0 < k) (hB : 0 < B)
    (hstart : B.sqrt + 1 ≤ k) (hlower : c * k ≤ (k / (B.sqrt + 1)) * S1 B)
    (hupper : (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * (c * k)) :
    ∃ B' : ℕ, 0 < B' ∧ B' < k * k ∧
      (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * S1 B' := by
  let v := B.sqrt + 1
  let q := k / v
  have hv : 0 < v := Nat.zero_lt_succ _
  have hq : 0 < q := (Nat.le_div_iff_mul_le hv).2 ((one_mul v).le.trans hstart)
  have hgrid : q * v ≤ k := Nat.div_mul_le_self k v
  have hsqm : B < v * v := Nat.lt_succ_sqrt B
  have hcut : q * q * B < k * k := calc
    q * q * B < q * q * (v * v) := Nat.mul_lt_mul_of_pos_left hsqm (Nat.mul_pos hq hq)
    _ = (q * v) * (q * v) := by ring
    _ ≤ k * k := Nat.mul_self_le_mul_self hgrid
  have hsc : q * S1 B ≤ S1 (q * q * B) := scale_lower q B hq hB
  refine ⟨q * q * B, Nat.mul_pos (Nat.mul_pos hq hq) hB, hcut, ?_⟩
  have h1 : 2 * (c * k) ≤ 2 * S1 (q * q * B) := Nat.mul_le_mul_left 2 (hlower.trans hsc)
  exact hupper.trans h1

private lemma base1441440_ratio (k : ℕ) (hk : 2402 ≤ k) :
    25 * k ≤ (k / (Nat.sqrt 1441440 + 1)) * S1 1441440 := by
  have hv : Nat.sqrt 1441440 + 1 = 1201 := by rw [sqrt_1441440]
  rw [hv]
  have hS : 45819 ≤ S1 1441440 := S1_1441440_ge
  have hq2 : 2 ≤ k / 1201 := by omega
  have hrem : k < (k / 1201 + 1) * 1201 := by
    have h1 := Nat.div_add_mod k 1201
    have h2 := Nat.mod_lt k (by decide : 0 < 1201)
    omega
  have h23 : 2 * k ≤ 3 * (k / 1201) * 1201 := by nlinarith only [hq2, hrem]
  nlinarith only [h23, hS]

private lemma elim_small_tau (k : ℕ) (hk : 2402 ≤ k) (htau : (k * k).divisors.card ≤ 49) :
    ∃ B : ℕ, 0 < B ∧ B < k * k ∧
      (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * S1 B := by
  have hk_pos : 0 < k := by omega
  apply scaled_witness_suff k 1441440 25 hk_pos (by decide)
    (by rw [sqrt_1441440]; omega)
    (base1441440_ratio k hk)
  have hup := square_upper k hk_pos
  rw [centered_sum k hk_pos] at hup
  calc (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k
    _ ≤ k * ((k * k).divisors.card + 1) := hup
    _ ≤ k * 50 := Nat.mul_le_mul_left k (by omega)
    _ = 2 * (25 * k) := by ring

private lemma elim_small_one_prime (k p : ℕ) (hk : 2402 ≤ k) (hp : p.Prime)
    (h1p : (p + 1) * ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card ≤
      49 * (p - 1)) :
    ∃ B : ℕ, 0 < B ∧ B < k * k ∧
      (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * S1 B := by
  have hk_pos : 0 < k := by omega
  apply scaled_witness_suff k 1441440 25 hk_pos (by decide)
    (by rw [sqrt_1441440]; omega)
    (base1441440_ratio k hk)
  have hb := one_prime_divisor_bound k p hk_pos hp
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hp1
  calc (p - 1) * ((∑ d ∈ (k * k).divisors, min d (k * k / d)) + k)
    _ = (p - 1) * (∑ d ∈ (k * k).divisors, min d (k * k / d)) + (p - 1) * k := by ring
    _ ≤ (p + 1) * k * ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card +
          (p - 1) * k := Nat.add_le_add_right hb _
    _ = k * ((p + 1) * ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card) +
          (p - 1) * k := by ring
    _ ≤ k * (49 * (p - 1)) + (p - 1) * k :=
        Nat.add_le_add_right (Nat.mul_le_mul_left k h1p) _
    _ = (p - 1) * (2 * (25 * k)) := by ring

/-! ### Section 4: Remaining hypotheses and main reduction theorem -/

/-- Scaled witness bound for high-divisor roots in `[2402, 2^44)` that survive
    one-prime geometric elimination. -/
def H1 : Prop := ∀ k : ℕ, 2402 ≤ k → k < 2 ^ 44 →
  50 ≤ (k * k).divisors.card →
  (∀ p : ℕ, p.Prime →
    49 * (p - 1) < (p + 1) *
      ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card) →
  ∃ B c : ℕ, 0 < B ∧ B.sqrt + 1 ≤ k ∧ c * k ≤ (k / (B.sqrt + 1)) * S1 B ∧
    (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * (c * k)

/-- Scaled witness bound for high-divisor roots in `[2^44, 2^88)` that survive
    one-prime geometric elimination. -/
def H2 : Prop := ∀ k : ℕ, 2 ^ 44 ≤ k → k < 2 ^ 88 →
  50 ≤ (k * k).divisors.card →
  (∀ p : ℕ, p.Prime →
    49 * (p - 1) < (p + 1) *
      ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card) →
  ∃ B c : ℕ, 0 < B ∧ B.sqrt + 1 ≤ k ∧ c * k ≤ (k / (B.sqrt + 1)) * S1 B ∧
    (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * (c * k)

theorem main : H1 → H2 → OMA.R_oeis_a141406_R2.H1 := by
  intro h1 h2 k hk62 hk88
  by_cases hsmall : k ≤ 2401
  · exact small_range_proved k hk62 hsmall
  · have hk2402 : 2402 ≤ k := by omega
    have hk_pos : 0 < k := by omega
    by_cases htau : (k * k).divisors.card ≤ 49
    · exact elim_small_tau k hk2402 htau
    · have htau50 : 50 ≤ (k * k).divisors.card := by omega
      by_cases h1p : ∃ p : ℕ, p.Prime ∧
          (p + 1) * ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card ≤
            49 * (p - 1)
      · obtain ⟨p, hp, hle⟩ := h1p
        exact elim_small_one_prime k p hk2402 hp hle
      · have h1p' : ∀ p : ℕ, p.Prime →
            49 * (p - 1) < (p + 1) *
              ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card := by
          intro p hp
          by_contra hle
          exact h1p ⟨p, hp, Nat.le_of_not_lt hle⟩
        by_cases hmid : k < 2 ^ 44
        · obtain ⟨B, c, hB, hstart, hlo, hup⟩ := h1 k hk2402 hmid htau50 h1p'
          exact scaled_witness_suff k B c hk_pos hB hstart hlo hup
        · obtain ⟨B, c, hB, hstart, hlo, hup⟩ := h2 k (Nat.le_of_not_lt hmid) hk88 htau50 h1p'
          exact scaled_witness_suff k B c hk_pos hB hstart hlo hup

end OMA.R_oeis_a141406_R2_H1_R1

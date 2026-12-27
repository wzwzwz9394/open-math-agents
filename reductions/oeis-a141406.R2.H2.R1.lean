import OMAReductions.R_oeis_a141406_R2

/-!
# Reduction of `oeis-a141406.R2.H2` (`2^88 ≤ k < 2^972`)

This reduction establishes:
1. `one_prime_divisor_bound`: for every `k > 0` and every prime `p`,
   `(p - 1) * (∑ d ∈ (k * k).divisors, min d (k * k / d)) ≤ (p + 1) * k * ((k / p ^ (k.factorization p))^2).divisors.card`.
2. `prime_power_blocks`: generalizes `OMA.R_oeis_a141406_R2.prime_blocks` from squarefree
   products to arbitrary prime-power pairs `A = ∏ i ∈ s, p i ^ e i`, `C = ∏ i ∈ s, q i ^ e i`
   with at least one odd exponent, yielding
   `A * (∏ i ∈ s, (e i + 1)) ^ 2 ≤ 4 * (Nat.log 2 A + 1) * S1 (A * C)`.
3. An explicit 14-pair prime-power witness `B0 < 2^170` with guaranteed scaled density
   `8000000 * k ≤ (k / (B0.sqrt + 1)) * S1 B0` for all `k ≥ 2^88`, eliminating every root
   in `[2^88, 2^972)` with `(k * k).divisors.card ≤ 15999999` or with any prime `p` satisfying
   `(p + 1) * ((k / p ^ (k.factorization p))^2).divisors.card ≤ 15999999 * (p - 1)`.
4. Reduction of the remaining high-divisor roots in `[2^88, 2^972)` to `[2^88, 2^440)` (`H1`)
   and `[2^440, 2^972)` (`H2`).
-/

namespace OMA.R_oeis_a141406_R2_H2_R1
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
    · have hR_empty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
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
  · have hL_empty : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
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

/-! ### Section 2: Prime-power generalization of `prime_blocks` -/

private lemma factorization_prod_prime_pow (s : Finset ℕ) (p f : ℕ → ℕ)
    (pp : ∀ i ∈ s, (p i).Prime) (pi : Set.InjOn p (s : Set ℕ))
    (i : ℕ) (hi : i ∈ s) :
    (∏ j ∈ s, p j ^ f j).factorization (p i) = f i := by
  have hpos : ∀ j ∈ s, p j ^ f j ≠ 0 := fun j hj => (pow_pos (pp j hj).pos _).ne'
  rw [Nat.factorization_prod hpos, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · rw [(pp i hi).factorization_pow, Finsupp.single_eq_same]
  · intro j hj hne
    rw [(pp j hj).factorization_pow, Finsupp.single_eq_of_ne]
    exact fun h => hne (pi hj hi h.symm)
  · intro hni; exact False.elim (hni hi)

/-- Prime-power generalization of `prime_blocks`: allows arbitrary exponents `e i`
    (with at least one odd exponent so `A * C` is nonsquare). -/
theorem prime_power_blocks (s : Finset ℕ) (p q e : ℕ → ℕ)
    (pp : ∀ i ∈ s, (p i).Prime) (qp : ∀ i ∈ s, (q i).Prime)
    (pi : Set.InjOn p (s : Set ℕ)) (qi : Set.InjOn q (s : Set ℕ))
    (disj : ∀ i ∈ s, ∀ j ∈ s, p i ≠ q j) (order : ∀ i ∈ s, p i ≤ q i)
    (hodd : ∃ i ∈ s, Odd (e i)) :
    let A := ∏ i ∈ s, p i ^ e i
    let C := ∏ i ∈ s, q i ^ e i
    A * (∏ i ∈ s, (e i + 1)) ^ 2 ≤ 4 * (Nat.log 2 A + 1) * S1 (A * C) := by
  classical
  let A := ∏ i ∈ s, p i ^ e i
  let C := ∏ i ∈ s, q i ^ e i
  have ha : 0 < A := Finset.prod_pos fun i hi => pow_pos (pp i hi).pos _
  have hc : 0 < C := Finset.prod_pos fun i hi => pow_pos (qp i hi).pos _
  have cop : A.Coprime C := Nat.coprime_prod_left_iff.mpr fun i hi =>
    Nat.coprime_prod_right_iff.mpr fun j hj =>
      ((Nat.coprime_primes (pp i hi) (qp j hj)).mpr (disj i hi j hj)).pow (e i) (e j)
  have nonsq : ∀ d : ℕ, d * d ≠ A * C := by
    intro d heq
    obtain ⟨i0, hi0, hodd0⟩ := hodd
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, zero_mul] at heq
      have := Nat.mul_pos ha hc
      omega
    have hndvdC : ¬ p i0 ∣ C := by
      have hcop0 : (p i0).Coprime C := Nat.coprime_prod_right_iff.mpr fun j hj =>
        ((Nat.coprime_primes (pp i0 hi0) (qp j hj)).mpr (disj i0 hi0 j hj)).pow_right (e j)
      exact (pp i0 hi0).coprime_iff_not_dvd.mp hcop0
    have hlhs : (d * d).factorization (p i0) = 2 * d.factorization (p i0) := by
      rw [Nat.factorization_mul hd_pos.ne' hd_pos.ne', Finsupp.add_apply]; omega
    have hrhs : (A * C).factorization (p i0) = e i0 := by
      rw [Nat.factorization_mul ha.ne' hc.ne', Finsupp.add_apply,
        factorization_prod_prime_pow s p e pp pi i0 hi0,
        Nat.factorization_eq_zero_of_not_dvd hndvdC, add_zero]
    have hpar : 2 * d.factorization (p i0) = e i0 :=
      hlhs.symm.trans (congrArg (fun n => n.factorization (p i0)) heq |>.trans hrhs)
    obtain ⟨k, hk⟩ := hodd0
    omega
  let Box := (i : s) → Fin (e i.1 + 1)
  let a : Box → ℕ := fun f => ∏ i ∈ s.attach, p i.1 ^ (f i).1
  let c : Box → ℕ := fun f => ∏ i ∈ s.attach, q i.1 ^ (f i).1
  have ha_eq : ∀ f : Box, a f = ∏ i ∈ s, p i ^ (if h : i ∈ s then (f ⟨i, h⟩).1 else 0) := by
    intro f
    dsimp [a]
    rw [← Finset.prod_attach s]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  have hc_eq : ∀ f : Box, c f = ∏ i ∈ s, q i ^ (if h : i ∈ s then (f ⟨i, h⟩).1 else 0) := by
    intro f
    dsimp [c]
    rw [← Finset.prod_attach s]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  have adiv : ∀ f ∈ (Finset.univ : Finset Box), a f ∣ A := by
    intro f _
    rw [ha_eq f]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i hi => by
      simp only [hi, ↓reduceDIte]
      exact pow_dvd_pow (p i) (Nat.lt_succ_iff.mp (f ⟨i, hi⟩).2)
  have cdiv : ∀ f ∈ (Finset.univ : Finset Box), c f ∣ C := by
    intro f _
    rw [hc_eq f]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i hi => by
      simp only [hi, ↓reduceDIte]
      exact pow_dvd_pow (q i) (Nat.lt_succ_iff.mp (f ⟨i, hi⟩).2)
  have injA : Set.InjOn a ↑(Finset.univ : Finset Box) := by
    intro f _ g _ heq
    funext ⟨i, hi⟩
    apply Fin.ext
    have hf := factorization_prod_prime_pow s p (fun j => if h : j ∈ s then (f ⟨j, h⟩).1 else 0) pp pi i hi
    have hg := factorization_prod_prime_pow s p (fun j => if h : j ∈ s then (g ⟨j, h⟩).1 else 0) pp pi i hi
    simp only [hi, ↓reduceDIte] at hf hg
    rw [← ha_eq f] at hf
    rw [← ha_eq g] at hg
    exact hf.symm.trans (congrArg (fun n => n.factorization (p i)) heq |>.trans hg)
  have injC : Set.InjOn c ↑(Finset.univ : Finset Box) := by
    intro f _ g _ heq
    funext ⟨i, hi⟩
    apply Fin.ext
    have hf := factorization_prod_prime_pow s q (fun j => if h : j ∈ s then (f ⟨j, h⟩).1 else 0) qp qi i hi
    have hg := factorization_prod_prime_pow s q (fun j => if h : j ∈ s then (g ⟨j, h⟩).1 else 0) qp qi i hi
    simp only [hi, ↓reduceDIte] at hf hg
    rw [← hc_eq f] at hf
    rw [← hc_eq g] at hg
    exact hf.symm.trans (congrArg (fun n => n.factorization (q i)) heq |>.trans hg)
  have hle : ∀ f ∈ (Finset.univ : Finset Box), a f ≤ c f := by
    intro f _
    rw [ha_eq f, hc_eq f]
    exact Finset.prod_le_prod' fun i hi => Nat.pow_le_pow_left (order i hi) _
  have hslope : ∀ f ∈ (Finset.univ : Finset Box), c f * A ≤ a f * C := by
    intro f _
    let a' := ∏ i ∈ s, p i ^ (e i - if h : i ∈ s then (f ⟨i, h⟩).1 else 0)
    let c' := ∏ i ∈ s, q i ^ (e i - if h : i ∈ s then (f ⟨i, h⟩).1 else 0)
    have haA : a f * a' = A := by
      rw [ha_eq f, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [hi, ↓reduceDIte]
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (f ⟨i, hi⟩).2)]
    have hcC : c f * c' = C := by
      rw [hc_eq f, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [hi, ↓reduceDIte]
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (f ⟨i, hi⟩).2)]
    have hcomp : a' ≤ c' := Finset.prod_le_prod' fun i hi => Nat.pow_le_pow_left (order i hi) _
    calc c f * A = c f * (a f * a') := by rw [haA]
      _ = (a f * c f) * a' := by ring
      _ ≤ (a f * c f) * c' := Nat.mul_le_mul_left _ hcomp
      _ = a f * (c f * c') := by ring
      _ = a f * C := by rw [hcC]
  have hpl := paired_lower (Finset.univ : Finset Box) a c A C ha hc cop nonsq
    adiv cdiv injA injC hle hslope
  have hcard : (Finset.univ : Finset Box).card = ∏ i ∈ s, (e i + 1) := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Finset.prod_coe_sort s (fun i => e i + 1)
  rwa [hcard] at hpl

/-! ### Section 3: Explicit 14-pair prime-power witness eliminating low-divisor roots -/

private def p14 : ℕ → ℕ
  | 0 => 2 | 1 => 5 | 2 => 11 | 3 => 17 | 4 => 23 | 5 => 31 | 6 => 41
  | 7 => 47 | 8 => 59 | 9 => 67 | 10 => 73 | 11 => 83 | 12 => 97 | 13 => 103 | _ => 2

private def q14 : ℕ → ℕ
  | 0 => 3 | 1 => 7 | 2 => 13 | 3 => 19 | 4 => 29 | 5 => 37 | 6 => 43
  | 7 => 53 | 8 => 61 | 9 => 71 | 10 => 79 | 11 => 89 | 12 => 101 | 13 => 107 | _ => 3

private def e14 : ℕ → ℕ
  | 0 => 4 | 1 => 2 | 2 => 2 | 3 => 2 | _ => 1

private def A0 : ℕ := ∏ i ∈ Finset.range 14, p14 i ^ e14 i
private def C0 : ℕ := ∏ i ∈ Finset.range 14, q14 i ^ e14 i
private def B0 : ℕ := A0 * C0
private def N0 : ℕ := ∏ i ∈ Finset.range 14, (e14 i + 1)

private lemma A0_val : A0 = 4598870439742662077073200 := by decide +kernel
private lemma C0_val : C0 = 194863045447491903406058589 := by decide +kernel
private lemma N0_val : N0 = 138240 := by decide +kernel

private lemma B0_lower : A0 * N0 ^ 2 ≤ 328 * S1 B0 := by
  have hpp : ∀ i ∈ Finset.range 14, (p14 i).Prime := by
    intro i hi; have hlt := Finset.mem_range.mp hi; interval_cases i <;> decide
  have hqp : ∀ i ∈ Finset.range 14, (q14 i).Prime := by
    intro i hi; have hlt := Finset.mem_range.mp hi; interval_cases i <;> decide
  have hpi_chk : (List.range 14).all (fun i => (List.range 14).all (fun j => decide (i = j ∨ p14 i ≠ p14 j))) = true := by
    decide +kernel
  have hqi_chk : (List.range 14).all (fun i => (List.range 14).all (fun j => decide (i = j ∨ q14 i ≠ q14 j))) = true := by
    decide +kernel
  have hdisj_chk : (List.range 14).all (fun i => (List.range 14).all (fun j => decide (p14 i ≠ q14 j))) = true := by
    decide +kernel
  have hpi : Set.InjOn p14 (Finset.range 14 : Set ℕ) := by
    intro i hi j hj heq
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hpi_chk i (List.mem_range.mpr (Finset.mem_range.mp hi)))
      j (List.mem_range.mpr (Finset.mem_range.mp hj))
    rcases of_decide_eq_true h1 with rfl | hne
    · rfl
    · exact False.elim (hne heq)
  have hqi : Set.InjOn q14 (Finset.range 14 : Set ℕ) := by
    intro i hi j hj heq
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hqi_chk i (List.mem_range.mpr (Finset.mem_range.mp hi)))
      j (List.mem_range.mpr (Finset.mem_range.mp hj))
    rcases of_decide_eq_true h1 with rfl | hne
    · rfl
    · exact False.elim (hne heq)
  have hdisj : ∀ i ∈ Finset.range 14, ∀ j ∈ Finset.range 14, p14 i ≠ q14 j := by
    intro i hi j hj
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdisj_chk i (List.mem_range.mpr (Finset.mem_range.mp hi)))
      j (List.mem_range.mpr (Finset.mem_range.mp hj))
    exact of_decide_eq_true h1
  have hord : ∀ i ∈ Finset.range 14, p14 i ≤ q14 i := by
    intro i hi; have hlt := Finset.mem_range.mp hi; interval_cases i <;> decide
  have hodd : ∃ i ∈ Finset.range 14, Odd (e14 i) := ⟨4, by decide, ⟨0, rfl⟩⟩
  have hpl : A0 * N0 ^ 2 ≤ 4 * (Nat.log 2 A0 + 1) * S1 B0 := by
    have hA : A0 = ∏ i ∈ Finset.range 14, p14 i ^ e14 i := rfl
    have hC : C0 = ∏ i ∈ Finset.range 14, q14 i ^ e14 i := rfl
    have hB : B0 = A0 * C0 := rfl
    have hN : N0 = ∏ i ∈ Finset.range 14, (e14 i + 1) := rfl
    rw [hB, hA, hC, hN]
    exact prime_power_blocks (Finset.range 14) p14 q14 e14 hpp hqp hpi hqi hdisj hord hodd
  have hlog : Nat.log 2 A0 ≤ 81 := by
    have hlt : A0 < 2 ^ 82 := by rw [A0_val]; decide
    have := Nat.log_lt_of_lt_pow (by rw [A0_val]; decide : A0 ≠ 0) hlt
    omega
  have h4 : 4 * (Nat.log 2 A0 + 1) ≤ 328 := by omega
  exact hpl.trans (Nat.mul_le_mul_right (S1 B0) h4)

private lemma B0_density (k : ℕ) (hk : 2 ^ 88 ≤ k) :
    0 < B0 ∧ B0.sqrt + 1 ≤ k ∧ 8000000 * k ≤ (k / (B0.sqrt + 1)) * S1 B0 := by
  have hB0_val : B0 = 896149899506701435342809964805133824419752841714800 := by
    unfold B0; rw [A0_val, C0_val]
  have hv_eq : B0.sqrt + 1 = 29935762884995956543965156 := by
    have hlo : 29935762884995956543965155 * 29935762884995956543965155 ≤ B0 := by
      rw [hB0_val]; decide
    have hhi : B0 < 29935762884995956543965156 * 29935762884995956543965156 := by
      rw [hB0_val]; decide
    have hs : B0.sqrt = 29935762884995956543965155 :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hhi)) (Nat.le_sqrt.mpr hlo)
    rw [hs]
  set v := 29935762884995956543965156
  have hv_pos : 0 < v := by decide
  have h10v : 10 * v ≤ 2 ^ 88 := by decide
  have hstart : B0.sqrt + 1 ≤ k := (by rw [hv_eq]; decide : B0.sqrt + 1 ≤ 2 ^ 88).trans hk
  refine ⟨by rw [hB0_val]; decide, hstart, ?_⟩
  rw [hv_eq]
  have hq10 : 10 ≤ k / v := (Nat.le_div_iff_mul_le hv_pos).mpr (h10v.trans hk)
  have hrem : k < (k / v + 1) * v := by
    have h1 := Nat.div_add_mod k v
    have h2 := Nat.mod_lt k hv_pos
    linarith only [h1, h2]
  have h1011 : 10 * k ≤ 11 * (k / v) * v := by nlinarith only [hq10, hrem]
  have hnum : 328 * 11 * v * 8000000 ≤ 10 * A0 * N0 ^ 2 := by
    rw [A0_val, N0_val]; decide
  have hS1 := B0_lower
  have h3280 : 3280 * (8000000 * k) ≤ 3280 * ((k / v) * S1 B0) := by
    calc 3280 * (8000000 * k)
      _ = 328 * 8000000 * (10 * k) := by ring
      _ ≤ 328 * 8000000 * (11 * (k / v) * v) := Nat.mul_le_mul_left _ h1011
      _ = (k / v) * (328 * 11 * v * 8000000) := by ring
      _ ≤ (k / v) * (10 * A0 * N0 ^ 2) := Nat.mul_le_mul_left _ hnum
      _ = 10 * (k / v) * (A0 * N0 ^ 2) := by ring
      _ ≤ 10 * (k / v) * (328 * S1 B0) := Nat.mul_le_mul_left _ hS1
      _ = 3280 * ((k / v) * S1 B0) := by ring
  exact Nat.le_of_mul_le_mul_left h3280 (by decide)

/-! ### Section 4: Remaining high-divisor hypotheses and main reduction -/

/-- Scaled witness bound for high-divisor roots in `[2^88, 2^440)` that survive
    14-pair prime-power and one-prime geometric elimination (`τ(k^2) ≥ 16000000`). -/
def H1 : Prop := ∀ k : ℕ, 2 ^ 88 ≤ k → k < 2 ^ 440 →
  16000000 ≤ (k * k).divisors.card →
  (∀ p : ℕ, p.Prime →
    15999999 * (p - 1) < (p + 1) *
      ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card) →
  ∃ B c : ℕ, 0 < B ∧ B.sqrt + 1 ≤ k ∧ c * k ≤ (k / (B.sqrt + 1)) * S1 B ∧
    (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * (c * k)

/-- Scaled witness bound for high-divisor roots in `[2^440, 2^972)` that survive
    14-pair prime-power and one-prime geometric elimination (`τ(k^2) ≥ 16000000`). -/
def H2 : Prop := ∀ k : ℕ, 2 ^ 440 ≤ k → k < 2 ^ 972 →
  16000000 ≤ (k * k).divisors.card →
  (∀ p : ℕ, p.Prime →
    15999999 * (p - 1) < (p + 1) *
      ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card) →
  ∃ B c : ℕ, 0 < B ∧ B.sqrt + 1 ≤ k ∧ c * k ≤ (k / (B.sqrt + 1)) * S1 B ∧
    (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * (c * k)

theorem main : H1 → H2 → OMA.R_oeis_a141406_R2.H2 := by
  intro h1 h2 k hk88 hk972
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk88
  by_cases htau : (k * k).divisors.card ≤ 15999999
  · obtain ⟨hB, hstart, hlo⟩ := B0_density k hk88
    refine ⟨B0, 8000000, hB, hstart, hlo, ?_⟩
    have hup := square_upper k hk_pos
    rw [centered_sum k hk_pos] at hup
    calc (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k
      _ ≤ k * ((k * k).divisors.card + 1) := hup
      _ ≤ k * 16000000 := Nat.mul_le_mul_left k (Nat.add_le_add_right htau 1)
      _ = 2 * (8000000 * k) := by ring
  · have htau_ge : 16000000 ≤ (k * k).divisors.card := Nat.succ_le_of_lt (Nat.lt_of_not_ge htau)
    by_cases h1p : ∃ p : ℕ, p.Prime ∧
        (p + 1) * ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card ≤
          15999999 * (p - 1)
    · obtain ⟨p, hp, hle⟩ := h1p
      obtain ⟨hB, hstart, hlo⟩ := B0_density k hk88
      refine ⟨B0, 8000000, hB, hstart, hlo, ?_⟩
      have hb := one_prime_divisor_bound k p hk_pos hp
      have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      apply Nat.le_of_mul_le_mul_left _ hp1
      calc (p - 1) * ((∑ d ∈ (k * k).divisors, min d (k * k / d)) + k)
        _ = (p - 1) * (∑ d ∈ (k * k).divisors, min d (k * k / d)) + (p - 1) * k := by ring
        _ ≤ (p + 1) * k * ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card +
              (p - 1) * k := Nat.add_le_add_right hb _
        _ = k * ((p + 1) * ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card) +
              (p - 1) * k := by ring
        _ ≤ k * (15999999 * (p - 1)) + (p - 1) * k :=
            Nat.add_le_add_right (Nat.mul_le_mul_left k hle) _
        _ = (p - 1) * (2 * (8000000 * k)) := by ring
    · have h1p' : ∀ p : ℕ, p.Prime →
          15999999 * (p - 1) < (p + 1) *
            ((k / p ^ (k.factorization p)) * (k / p ^ (k.factorization p))).divisors.card := by
        intro p hp
        by_contra hle
        exact h1p ⟨p, hp, Nat.le_of_not_lt hle⟩
      by_cases hmid : k < 2 ^ 440
      · exact h1 k hk88 hmid htau_ge h1p'
      · exact h2 k (Nat.le_of_not_lt hmid) hk972 htau_ge h1p'

end OMA.R_oeis_a141406_R2_H2_R1

import OMAReductions.R_oeis_a086920_R1_H2_R1_H2_R1

/-!
# Proof of step oeis-a086920.R1.H2.R1.H2.R1.H3

Bounds the von Mangoldt mass of proper prime powers q*k+1 = p^e (e >= 2) for k in [10^d, 10^(d+1))
uniformly over 0 < q <= 10*b*10^((d+1)*b) by splitting into large exponents e >= 4*(b+2), small
moduli q <= 10^(d/2), and medium exponents with large moduli where CRT + elementary LTE yields at
most (2*e^2)^omega(q) roots of x^e = 1 in ZMod q and splitting q.primeFactors at a constant
threshold bounds (2*E^2)^omega(q) <= C_b * 10^((d+1)/10 + 1).
-/

-- Step oeis-a086920.R1.H2.R1.H2.R1.H3
-- Credit: @benfavre

open Filter Finset
open scoped BigOperators Classical

section RootsModQ

private lemma card_roots_prime_le {r e : ℕ} [NeZero r] (hr : r.Prime) (he : 1 ≤ e) :
    ((Finset.univ : Finset (ZMod r)).filter (fun y => y ^ e = 1)).card ≤ e := by
  have : Fact r.Prime := ⟨hr⟩
  let P : Polynomial (ZMod r) := Polynomial.X ^ e - 1
  have hP_deg : P.natDegree = e := by
    dsimp [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow e
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
      omega
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  have hsub : (Finset.univ : Finset (ZMod r)).filter (fun y => y ^ e = 1) ⊆ P.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
    exact (mem_filter.mp hy).2
  calc ((Finset.univ : Finset (ZMod r)).filter (fun y => y ^ e = 1)).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = e := hP_deg

private lemma lte_odd_step {r k n : ℕ} (hr : r.Prime) (hodd : r ≠ 2) (hk : 1 ≤ k)
    (hdvd : r ^ k ∣ n) (hndvd : ¬ r ^ (k + 1) ∣ n) :
    r ^ (k + 1) ∣ (1 + n) ^ r - 1 ∧ ¬ r ^ (k + 2) ∣ (1 + n) ^ r - 1 := by
  have hr3 : 3 ≤ r := by
    have := hr.two_le; omega
  have hbin : (1 + n) ^ r = ∑ j ∈ Finset.range (r + 1), r.choose j * n ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [mul_comm]
  have hsplit : (1 + n) ^ r = 1 + r * n +
      (∑ j ∈ Finset.Icc 2 (r - 1), r.choose j * n ^ j) + n ^ r := by
    rw [hbin]
    have h1 : Finset.range (r + 1) = insert 0 (insert 1 (insert r (Finset.Icc 2 (r - 1)))) := by
      ext j
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega)]
    simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one,
      Nat.choose_self, one_mul]
    ring
  have hsub : (1 + n) ^ r - 1 = r * n + (∑ j ∈ Finset.Icc 2 (r - 1), r.choose j * n ^ j) + n ^ r := by
    omega
  have hmid : r ^ (k + 2) ∣ ∑ j ∈ Finset.Icc 2 (r - 1), r.choose j * n ^ j := by
    apply Finset.dvd_sum
    intro j hj
    rcases mem_Icc.mp hj with ⟨hj2, hjr⟩
    have hc : r ∣ r.choose j := hr.dvd_choose_self (by omega) (by omega)
    have hp : r ^ (k + 1) ∣ n ^ j := by
      have h1 : r ^ (2 * k) ∣ n ^ 2 := by
        rw [pow_mul']; exact pow_dvd_pow_of_dvd hdvd 2
      have h2 : r ^ (k + 1) ∣ r ^ (2 * k) := Nat.pow_dvd_pow r (by omega)
      have h3 : n ^ 2 ∣ n ^ j := Nat.pow_dvd_pow n hj2
      exact h2.trans (h1.trans h3)
    have hmul := mul_dvd_mul hc hp
    rwa [show r * r ^ (k + 1) = r ^ (k + 2) by ring] at hmul
  have htop : r ^ (k + 2) ∣ n ^ r := by
    have h1 : r ^ (r * k) ∣ n ^ r := by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd hdvd r
    have h2 : r ^ (k + 2) ∣ r ^ (r * k) := Nat.pow_dvd_pow r (by nlinarith)
    exact h2.trans h1
  have htail : r ^ (k + 2) ∣ (∑ j ∈ Finset.Icc 2 (r - 1), r.choose j * n ^ j) + n ^ r :=
    dvd_add hmid htop
  have htail1 : r ^ (k + 1) ∣ (∑ j ∈ Finset.Icc 2 (r - 1), r.choose j * n ^ j) + n ^ r :=
    (Nat.pow_dvd_pow r (by omega : k + 1 ≤ k + 2)).trans htail
  have hrn1 : r ^ (k + 1) ∣ r * n := by
    rw [show r ^ (k + 1) = r * r ^ k by ring]
    exact mul_dvd_mul_left r hdvd
  have hrn2 : ¬ r ^ (k + 2) ∣ r * n := by
    intro h
    apply hndvd
    rw [show r ^ (k + 2) = r * r ^ (k + 1) by ring] at h
    exact (mul_dvd_mul_iff_left hr.ne_zero).mp h
  rw [hsub, add_assoc]
  refine ⟨dvd_add hrn1 htail1, fun h => hrn2 ((Nat.dvd_add_left htail).mp h)⟩

private lemma lte_odd_iter {r s k n : ℕ} (hr : r.Prime) (hodd : r ≠ 2) (hk : 1 ≤ k)
    (hdvd : r ^ k ∣ n) (hndvd : ¬ r ^ (k + 1) ∣ n) :
    r ^ (k + s) ∣ (1 + n) ^ (r ^ s) - 1 ∧ ¬ r ^ (k + s + 1) ∣ (1 + n) ^ (r ^ s) - 1 := by
  induction s with
  | zero =>
    simpa using ⟨hdvd, hndvd⟩
  | succ s ih =>
    have hpos : 1 ≤ (1 + n) ^ (r ^ s) := Nat.one_le_pow _ _ (by omega)
    have hrew : (1 + n) ^ (r ^ (s + 1)) = (1 + ((1 + n) ^ (r ^ s) - 1)) ^ r := by
      rw [Nat.add_sub_of_le hpos, pow_succ, pow_mul]
    rw [hrew]
    have hstep := lte_odd_step hr hodd (by omega : 1 ≤ k + s) ih.1 ih.2
    simpa [Nat.add_assoc] using hstep

private lemma lte_two_step {k n : ℕ} (hk : 2 ≤ k)
    (hdvd : 2 ^ k ∣ n) (hndvd : ¬ 2 ^ (k + 1) ∣ n) :
    2 ^ (k + 1) ∣ (1 + n) ^ 2 - 1 ∧ ¬ 2 ^ (k + 2) ∣ (1 + n) ^ 2 - 1 := by
  have heq : (1 + n) ^ 2 - 1 = n * (n + 2) := by
    have : (1 + n) ^ 2 = n * (n + 2) + 1 := by ring
    omega
  rw [heq]
  have h4 : 4 ∣ n := (Nat.pow_dvd_pow 2 hk).trans hdvd
  have h2 : 2 ∣ n + 2 := by obtain ⟨m, rfl⟩ := h4; exact ⟨2 * m + 1, by ring⟩
  have hn4 : ¬ 4 ∣ n + 2 := by
    obtain ⟨m, rfl⟩ := h4
    omega
  refine ⟨?_, ?_⟩
  · rw [show 2 ^ (k + 1) = 2 ^ k * 2 by ring]
    exact mul_dvd_mul hdvd h2
  · intro h
    obtain ⟨t, ht⟩ := hdvd
    have ht_odd : ¬ 2 ∣ t := by
      intro ⟨q, hq⟩
      apply hndvd
      refine ⟨q, ?_⟩
      rw [ht, hq]; ring
    rw [ht] at h
    have hdiv : 2 ^ 2 ∣ t * (2 ^ k * t + 2) := by
      rw [show 2 ^ (k + 2) = 2 ^ k * 2 ^ 2 by ring,
        show 2 ^ k * t * (2 ^ k * t + 2) = 2 ^ k * (t * (2 ^ k * t + 2)) by ring] at h
      exact (mul_dvd_mul_iff_left (by positivity)).mp h
    have h4' : 4 ∣ t * (2 ^ k * t + 2) := hdiv
    have h4_n : 4 ∣ 2 ^ k * t := by rw [← ht]; exact h4
    obtain ⟨m, hm⟩ := h4_n
    rw [hm] at h4'
    obtain ⟨w, hw⟩ := h4'
    have ht1 : t % 2 = 1 := by omega
    have hmod4 : (t * (4 * m + 2)) % 4 = 2 := by
      have hts : t = 2 * (t / 2) + 1 := by omega
      rw [hts]
      have : (2 * (t / 2) + 1) * (4 * m + 2) = 4 * (2 * (t / 2) * m + (t / 2) + m) + 2 := by ring
      rw [this]
      omega
    omega

private lemma lte_two_iter {s k n : ℕ} (hk : 2 ≤ k)
    (hdvd : 2 ^ k ∣ n) (hndvd : ¬ 2 ^ (k + 1) ∣ n) :
    2 ^ (k + s) ∣ (1 + n) ^ (2 ^ s) - 1 ∧ ¬ 2 ^ (k + s + 1) ∣ (1 + n) ^ (2 ^ s) - 1 := by
  induction s with
  | zero => simpa using ⟨hdvd, hndvd⟩
  | succ s ih =>
    have hpos : 1 ≤ (1 + n) ^ (2 ^ s) := Nat.one_le_pow _ _ (by omega)
    have hrew : (1 + n) ^ (2 ^ (s + 1)) = (1 + ((1 + n) ^ (2 ^ s) - 1)) ^ 2 := by
      rw [Nat.add_sub_of_le hpos, pow_succ, pow_mul]
    rw [hrew]
    have hstep := lte_two_step (by omega : 2 ≤ k + s) ih.1 ih.2
    simpa [Nat.add_assoc] using hstep

private lemma one_le_and_dvd_of_mod_eq_one {x r : ℕ} (h : x % r = 1) :
    1 ≤ x ∧ r ∣ x - 1 := by
  have hx : 1 ≤ x := by
    by_contra h0
    have : x = 0 := by omega
    rw [this, Nat.zero_mod] at h
    omega
  have hdvd : r ∣ x - 1 := by
    refine ⟨x / r, ?_⟩
    have := Nat.div_add_mod x r
    omega
  exact ⟨hx, hdvd⟩

private lemma card_kernel_roots_le {r a e : ℕ} [NeZero (r ^ a)] (hr : r.Prime) (ha : 1 ≤ a) (he : 1 ≤ e) :
    ((Finset.univ : Finset (ZMod (r ^ a))).filter
      (fun u => u ^ e = 1 ∧ ZMod.castHom (dvd_pow_self r (by omega)) (ZMod r) u = 1)).card ≤
      2 * e := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Fact (1 < r) := ⟨hr.one_lt⟩
  let π : ZMod (r ^ a) →+* ZMod r := ZMod.castHom (dvd_pow_self r (by omega)) (ZMod r)
  let K : Finset (ZMod (r ^ a)) := Finset.univ.filter (fun u => u ^ e = 1 ∧ π u = 1)
  let Hsub : Subgroup (ZMod (r ^ a))ˣ :=
    (Units.map π.toMonoidHom).ker
  have hval_mod : ∀ u : ZMod (r ^ a), π u = 1 → u.val % r = 1 := by
    intro u huπ
    have hcast : ((u.val : ℕ) : ZMod r) = 1 := by
      rw [← map_natCast π, ZMod.natCast_zmod_val, huπ]
    have h1 := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_one] at h1
    exact h1
  have hHsub_card : Fintype.card Hsub = r ^ (a - 1) := by
    let eH : Fin (r ^ (a - 1)) ≃ Hsub :=
      { toFun := fun t =>
          let x : ZMod (r ^ a) := ((1 + r * t.1 : ℕ) : ZMod (r ^ a))
          have hcop : Nat.Coprime (1 + r * t.1) (r ^ a) := by
            apply Nat.Coprime.pow_right
            rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
            intro hdvd
            have h1 : r ∣ 1 := (Nat.dvd_add_left (dvd_mul_right r t.1)).mp hdvd
            exact hr.not_dvd_one h1
          have hx_unit : IsUnit x := (ZMod.isUnit_iff_coprime _ _).mpr hcop
          ⟨hx_unit.unit, by
            rw [MonoidHom.mem_ker]
            apply Units.ext
            change π ((1 + r * t.1 : ℕ) : ZMod (r ^ a)) = 1
            rw [map_natCast]
            simp⟩
        invFun := fun u =>
          have hval_lt : (u.1 : ZMod (r ^ a)).val < r ^ a := ZMod.val_lt _
          have hπ : π (u.1 : ZMod (r ^ a)) = 1 := by
            have hmem : Units.map π.toMonoidHom u.1 = 1 := u.2
            simpa using congrArg Units.val hmem
          have hmod : (u.1 : ZMod (r ^ a)).val % r = 1 := hval_mod _ hπ
          ⟨((u.1 : ZMod (r ^ a)).val - 1) / r, by
            have h1 : (u.1 : ZMod (r ^ a)).val < r * r ^ (a - 1) := by
              rwa [← pow_succ', Nat.sub_add_cancel ha]
            rw [Nat.div_lt_iff_lt_mul hr.pos, mul_comm]
            omega⟩
        left_inv := fun t => by
          apply Fin.ext
          dsimp
          have hlt : 1 + r * t.1 < r ^ a := by
            have h1 : r * t.1 + r ≤ r * r ^ (a - 1) := by
              have := t.2
              nlinarith
            have h2 : r * r ^ (a - 1) = r ^ a := by
              rw [← pow_succ', Nat.sub_add_cancel ha]
            have := hr.two_le
            omega
          rw [ZMod.val_natCast_of_lt hlt, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hr.pos]
        right_inv := fun u => by
          apply Subtype.ext
          apply Units.ext
          dsimp
          have hπ : π (u.1 : ZMod (r ^ a)) = 1 := by
            have hmem : Units.map π.toMonoidHom u.1 = 1 := u.2
            simpa using congrArg Units.val hmem
          have hmod : (u.1 : ZMod (r ^ a)).val % r = 1 := hval_mod _ hπ
          obtain ⟨hge1, hdiv⟩ := one_le_and_dvd_of_mod_eq_one hmod
          rw [Nat.mul_div_cancel' hdiv, Nat.add_sub_of_le hge1, ZMod.natCast_zmod_val] }
    rw [← Fintype.card_congr eH, Fintype.card_fin]
  set s := e.factorization r
  set m := e / r ^ s
  have hem : e = r ^ s * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd e r)).symm
  have hcop_rm : Nat.Coprime m r := by
    rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
    exact Nat.not_dvd_ordCompl hr (by omega)
  have hrs_le : r ^ s ≤ e := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd e r)
  have hpow_rs : ∀ u ∈ K, u ^ (r ^ s) = 1 := by
    intro u hu
    rcases mem_filter.mp hu with ⟨_, hue, huπ⟩
    let uUnit : (ZMod (r ^ a))ˣ :=
      ⟨u, u ^ (e - 1),
        by rw [← pow_succ', Nat.sub_add_cancel he, hue],
        by rw [← pow_succ, Nat.sub_add_cancel he, hue]⟩
    let u' : Hsub := ⟨uUnit, by
      rw [MonoidHom.mem_ker]
      apply Units.ext
      exact huπ⟩
    have hlag : u' ^ (r ^ (a - 1)) = 1 := by
      rw [← hHsub_card]; exact pow_card_eq_one
    have hpow_a : u ^ (r ^ (a - 1)) = 1 := by
      have h1 := congrArg (fun x : Hsub => (x.1 : ZMod (r ^ a))) hlag
      simpa [u', uUnit] using h1
    let v : (ZMod (r ^ a))ˣ := uUnit ^ (r ^ s)
    have hvm : v ^ m = 1 := by
      apply Units.ext
      change (u ^ (r ^ s)) ^ m = 1
      rw [← pow_mul, ← hem, hue]
    have hvra : v ^ (r ^ (a - 1)) = 1 := by
      apply Units.ext
      change (u ^ (r ^ s)) ^ (r ^ (a - 1)) = 1
      rw [← pow_mul, mul_comm (r ^ s), pow_mul, hpow_a, one_pow]
    have hd1 : orderOf v ∣ m := orderOf_dvd_of_pow_eq_one hvm
    have hd2 : orderOf v ∣ r ^ (a - 1) := orderOf_dvd_of_pow_eq_one hvra
    have hd3 : orderOf v ∣ Nat.gcd m (r ^ (a - 1)) := Nat.dvd_gcd hd1 hd2
    rw [hcop_rm.pow_right (a - 1), Nat.dvd_one] at hd3
    have hv1 : v = 1 := orderOf_eq_one_iff.mp hd3
    simpa [v] using congrArg Units.val hv1
  by_cases hs0 : s = 0
  · have hsub : K ⊆ {1} := by
      intro u hu
      have h1 := hpow_rs u hu
      rw [hs0, pow_zero, pow_one] at h1
      exact mem_singleton.mpr h1
    calc K.card ≤ ({1} : Finset (ZMod (r ^ a))).card := Finset.card_le_card hsub
      _ = 1 := by simp
      _ ≤ 2 * e := by omega
  · have hs1 : 1 ≤ s := by omega
    by_cases hodd : r ≠ 2
    · have hdvd_sub : ∀ u ∈ K, r ^ (a - s) ∣ u.val - 1 := by
        intro u hu
        have hmod : u.val % r = 1 := hval_mod u (mem_filter.mp hu).2.2
        obtain ⟨hge1, hr_dvd⟩ := one_le_and_dvd_of_mod_eq_one hmod
        have hpow1 : r ^ a ∣ u.val ^ (r ^ s) - 1 := by
          have h1 : ((u.val ^ (r ^ s) : ℕ) : ZMod (r ^ a)) = 1 := by
            rw [Nat.cast_pow, ZMod.natCast_zmod_val, hpow_rs u hu]
          have hpos : 1 ≤ u.val ^ (r ^ s) := Nat.one_le_pow _ _ hge1
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, h1, Nat.cast_one, sub_self]
        by_contra hndvd
        have hne0 : u.val - 1 ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
        set k := (u.val - 1).factorization r
        have hk_dvd : r ^ k ∣ u.val - 1 := Nat.ordProj_dvd _ _
        have hk_ndvd : ¬ r ^ (k + 1) ∣ u.val - 1 :=
          Nat.pow_succ_factorization_not_dvd hne0 hr
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          rw [this, zero_add, pow_one] at hk_ndvd
          exact hk_ndvd hr_dvd
        have hk_lt : k < a - s := by
          by_contra hge
          exact hndvd ((Nat.pow_dvd_pow r (by omega : a - s ≤ k)).trans hk_dvd)
        have hlte := lte_odd_iter (s := s) hr hodd hk1 hk_dvd hk_ndvd
        rw [Nat.add_sub_of_le hge1] at hlte
        have ha_le : k + s + 1 ≤ a := by omega
        exact hlte.2 ((Nat.pow_dvd_pow r ha_le).trans hpow1)
      have hcard_le : K.card ≤ r ^ s := by
        have hinj : Set.InjOn (fun u : ZMod (r ^ a) => (u.val - 1) / r ^ (a - s)) (K : Set (ZMod (r ^ a))) := by
          intro u hu v hv hq
          dsimp only at hq
          have hu1 : 1 ≤ u.val := (one_le_and_dvd_of_mod_eq_one (hval_mod u (mem_filter.mp hu).2.2)).1
          have hv1 : 1 ≤ v.val := (one_le_and_dvd_of_mod_eq_one (hval_mod v (mem_filter.mp hv).2.2)).1
          have hdu := hdvd_sub u hu
          have hdv := hdvd_sub v hv
          have hval : u.val - 1 = v.val - 1 := by
            rw [← Nat.div_mul_cancel hdu, ← Nat.div_mul_cancel hdv, hq]
          exact ZMod.val_injective (r ^ a) (by omega)
        have himg : K.image (fun u => (u.val - 1) / r ^ (a - s)) ⊆ Finset.range (r ^ s) := by
          intro q hq
          rcases mem_image.mp hq with ⟨u, _, rfl⟩
          rw [mem_range]
          have hlt : u.val < r ^ a := ZMod.val_lt u
          rw [Nat.div_lt_iff_lt_mul (pow_pos hr.pos _)]
          by_cases hsa : s ≤ a
          · rw [← pow_add, show s + (a - s) = a by omega]
            omega
          · have hsub0 : a - s = 0 := by omega
            rw [hsub0, pow_zero, mul_one]
            have hle : r ^ a ≤ r ^ s := Nat.pow_le_pow_right hr.pos (by omega)
            omega
        calc K.card = (K.image (fun u => (u.val - 1) / r ^ (a - s))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (r ^ s)).card := Finset.card_le_card himg
          _ = r ^ s := Finset.card_range _
      exact hcard_le.trans (by omega)
    · have hr2 : r = 2 := not_ne_iff.mp hodd
      subst hr2
      by_cases ha_small : a ≤ s + 1
      · calc K.card ≤ Fintype.card (ZMod (2 ^ a)) := Finset.card_le_univ _
          _ = 2 ^ a := ZMod.card _
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) ha_small
          _ = 2 * 2 ^ s := by ring
          _ ≤ 2 * e := by omega
      · have hdvd_pm : ∀ u ∈ K, 2 ^ (a - s) ∣ u.val - 1 ∨ 2 ^ (a - s) ∣ u.val + 1 := by
          intro u hu
          have hmod : u.val % 2 = 1 := hval_mod u (mem_filter.mp hu).2.2
          have hge1 : 1 ≤ u.val := by omega
          have hpow1 : 2 ^ a ∣ u.val ^ (2 ^ s) - 1 := by
            have h1 : ((u.val ^ (2 ^ s) : ℕ) : ZMod (2 ^ a)) = 1 := by
              rw [Nat.cast_pow, ZMod.natCast_zmod_val, hpow_rs u hu]
            have hpos : 1 ≤ u.val ^ (2 ^ s) := Nat.one_le_pow _ _ hge1
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, h1, Nat.cast_one, sub_self]
          have hsq4 : 4 ∣ u.val ^ 2 - 1 := by
            have h1 : u.val ^ 2 - 1 = (u.val - 1) * (u.val + 1) := by
              have : u.val ^ 2 = (u.val - 1) * (u.val + 1) + 1 := by
                zify [hge1]; ring
              omega
            rw [h1]
            have h2a : 2 ∣ u.val - 1 := by omega
            have h2b : 2 ∣ u.val + 1 := by omega
            have := mul_dvd_mul h2a h2b
            simpa using this
          have hsq_dvd : 2 ^ (a - (s - 1)) ∣ u.val ^ 2 - 1 := by
            by_contra hndvd
            have hne0 : u.val ^ 2 - 1 ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
            set k := (u.val ^ 2 - 1).factorization 2
            have hk_dvd : 2 ^ k ∣ u.val ^ 2 - 1 := Nat.ordProj_dvd _ _
            have hk_ndvd : ¬ 2 ^ (k + 1) ∣ u.val ^ 2 - 1 :=
              Nat.pow_succ_factorization_not_dvd hne0 Nat.prime_two
            have hk2 : 2 ≤ k := by
              by_contra hklt
              have hle1 : k + 1 ≤ 2 := by omega
              exact hk_ndvd ((Nat.pow_dvd_pow 2 hle1).trans hsq4)
            have hk_lt : k < a - (s - 1) := by
              by_contra hge
              exact hndvd ((Nat.pow_dvd_pow 2 (by omega : a - (s - 1) ≤ k)).trans hk_dvd)
            have hlte := lte_two_iter (s := s - 1) hk2 hk_dvd hk_ndvd
            have hpos2 : 1 ≤ u.val ^ 2 := by nlinarith
            rw [Nat.add_sub_of_le hpos2, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hs1] at hlte
            have ha_le : k + (s - 1) + 1 ≤ a := by omega
            exact hlte.2 ((Nat.pow_dvd_pow 2 ha_le).trans hpow1)
          have hprod : u.val ^ 2 - 1 = (u.val - 1) * (u.val + 1) := by
            have : u.val ^ 2 = (u.val - 1) * (u.val + 1) + 1 := by zify [hge1]; ring
            omega
          rw [hprod] at hsq_dvd
          have h4_case : ¬ 4 ∣ u.val - 1 ∨ ¬ 4 ∣ u.val + 1 := by omega
          rcases h4_case with hnm | hnp
          · right
            have h2m : 2 ∣ u.val - 1 := by omega
            obtain ⟨t, ht⟩ := h2m
            have ht_odd : Nat.Coprime (2 ^ (a - s)) t := by
              apply Nat.Coprime.pow_left
              rw [Nat.prime_two.coprime_iff_not_dvd]
              intro h2t; apply hnm; obtain ⟨q, rfl⟩ := h2t; exact ⟨q, by omega⟩
            rw [ht] at hsq_dvd
            have h1 : 2 ^ (a - s) ∣ t * (u.val + 1) := by
              have hexp : a - (s - 1) = (a - s) + 1 := by omega
              rw [hexp, pow_succ', mul_assoc] at hsq_dvd
              exact (mul_dvd_mul_iff_left (by omega : 2 ≠ 0)).mp hsq_dvd
            exact ht_odd.dvd_of_dvd_mul_left h1
          · left
            have h2p : 2 ∣ u.val + 1 := by omega
            obtain ⟨t, ht⟩ := h2p
            have ht_odd : Nat.Coprime (2 ^ (a - s)) t := by
              apply Nat.Coprime.pow_left
              rw [Nat.prime_two.coprime_iff_not_dvd]
              intro h2t; apply hnp; obtain ⟨q, rfl⟩ := h2t; exact ⟨q, by omega⟩
            rw [ht, mul_comm (u.val - 1)] at hsq_dvd
            have h1 : 2 ^ (a - s) ∣ t * (u.val - 1) := by
              have hexp : a - (s - 1) = (a - s) + 1 := by omega
              rw [hexp, pow_succ', mul_assoc] at hsq_dvd
              exact (mul_dvd_mul_iff_left (by omega : 2 ≠ 0)).mp hsq_dvd
            exact ht_odd.dvd_of_dvd_mul_left h1
        let K1 := K.filter (fun u => 2 ^ (a - s) ∣ u.val - 1)
        let K2 := K.filter (fun u => 2 ^ (a - s) ∣ u.val + 1)
        have hKsub : K ⊆ K1 ∪ K2 := by
          intro u hu
          rcases hdvd_pm u hu with h1 | h2
          · exact mem_union_left _ (mem_filter.mpr ⟨hu, h1⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hu, h2⟩)
        have hK1 : K1.card ≤ 2 ^ s := by
          have hinj : Set.InjOn (fun u : ZMod (2 ^ a) => (u.val - 1) / 2 ^ (a - s)) (K1 : Set (ZMod (2 ^ a))) := by
            intro u hu v hv hq
            dsimp only at hq
            have hu1 : 1 ≤ u.val := by have := hval_mod u (mem_filter.mp (mem_filter.mp hu).1).2.2; omega
            have hv1 : 1 ≤ v.val := by have := hval_mod v (mem_filter.mp (mem_filter.mp hv).1).2.2; omega
            have hval : u.val - 1 = v.val - 1 := by
              rw [← Nat.div_mul_cancel (mem_filter.mp hu).2, ← Nat.div_mul_cancel (mem_filter.mp hv).2, hq]
            exact ZMod.val_injective (2 ^ a) (by omega)
          have himg : K1.image (fun u => (u.val - 1) / 2 ^ (a - s)) ⊆ Finset.range (2 ^ s) := by
            intro q hq
            rcases mem_image.mp hq with ⟨u, _, rfl⟩
            rw [mem_range, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
              show s + (a - s) = a by omega]
            have := ZMod.val_lt u; omega
          calc K1.card = (K1.image _).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (2 ^ s)).card := Finset.card_le_card himg
            _ = 2 ^ s := Finset.card_range _
        have hK2 : K2.card ≤ 2 ^ s := by
          have hinj : Set.InjOn (fun u : ZMod (2 ^ a) => (u.val + 1) / 2 ^ (a - s) - 1) (K2 : Set (ZMod (2 ^ a))) := by
            intro u hu v hv hq
            dsimp only at hq
            have hdu : 2 ^ (a - s) ∣ u.val + 1 := (mem_filter.mp hu).2
            have hdv : 2 ^ (a - s) ∣ v.val + 1 := (mem_filter.mp hv).2
            have hqu : 1 ≤ (u.val + 1) / 2 ^ (a - s) :=
              Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdu) (by positivity)
            have hqv : 1 ≤ (v.val + 1) / 2 ^ (a - s) :=
              Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdv) (by positivity)
            have hq' : (u.val + 1) / 2 ^ (a - s) = (v.val + 1) / 2 ^ (a - s) := by omega
            have hval : u.val + 1 = v.val + 1 := by
              rw [← Nat.div_mul_cancel hdu, ← Nat.div_mul_cancel hdv, hq']
            exact ZMod.val_injective (2 ^ a) (by omega)
          have himg : K2.image (fun u => (u.val + 1) / 2 ^ (a - s) - 1) ⊆ Finset.range (2 ^ s) := by
            intro q hq
            rcases mem_image.mp hq with ⟨u, hu, rfl⟩
            rw [mem_range]
            have hdu : 2 ^ (a - s) ∣ u.val + 1 := (mem_filter.mp hu).2
            have hlt : u.val < 2 ^ a := ZMod.val_lt u
            have hpos_pow : 1 ≤ 2 ^ (a - s) := Nat.one_le_pow _ _ (by omega)
            have hle : (u.val + 1) / 2 ^ (a - s) ≤ 2 ^ s := by
              rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
              have : 2 ^ (a - s) * 2 ^ s = 2 ^ a := by rw [← pow_add, show a - s + s = a by omega]
              omega
            have hqu : 1 ≤ (u.val + 1) / 2 ^ (a - s) :=
              Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdu) (by omega)
            omega
          calc K2.card = (K2.image _).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (2 ^ s)).card := Finset.card_le_card himg
            _ = 2 ^ s := Finset.card_range _
        calc K.card ≤ (K1 ∪ K2).card := Finset.card_le_card hKsub
          _ ≤ K1.card + K2.card := Finset.card_union_le _ _
          _ ≤ 2 ^ s + 2 ^ s := Nat.add_le_add hK1 hK2
          _ ≤ 2 * e := by omega

private lemma card_roots_prime_pow_le {r a e : ℕ} [NeZero (r ^ a)] (hr : r.Prime) (ha : 1 ≤ a) (he : 1 ≤ e) :
    ((Finset.univ : Finset (ZMod (r ^ a))).filter (fun x => x ^ e = 1)).card ≤ 2 * e ^ 2 := by
  have : NeZero r := ⟨hr.ne_zero⟩
  let π : ZMod (r ^ a) →+* ZMod r := ZMod.castHom (dvd_pow_self r (by omega)) (ZMod r)
  let S := (Finset.univ : Finset (ZMod (r ^ a))).filter (fun x => x ^ e = 1)
  have hfib : ∀ y ∈ S.image π, (S.filter (fun x => π x = y)).card ≤ 2 * e := by
    intro y hy
    rcases mem_image.mp hy with ⟨x₀, hx₀S, rfl⟩
    have hx₀e : x₀ ^ e = 1 := (mem_filter.mp hx₀S).2
    let K := (Finset.univ : Finset (ZMod (r ^ a))).filter (fun u => u ^ e = 1 ∧ π u = 1)
    have hinv : x₀ * x₀ ^ (e - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel he, hx₀e]
    have hinj : Set.InjOn (fun x : ZMod (r ^ a) => x * x₀ ^ (e - 1))
        ((S.filter (fun x => π x = π x₀)) : Set (ZMod (r ^ a))) := by
      intro x₁ _ x₂ _ h12
      dsimp only at h12
      calc x₁ = x₁ * (x₀ ^ (e - 1) * x₀) := by rw [mul_comm (x₀ ^ (e - 1)), hinv, mul_one]
        _ = (x₁ * x₀ ^ (e - 1)) * x₀ := by ring
        _ = (x₂ * x₀ ^ (e - 1)) * x₀ := by rw [h12]
        _ = x₂ * (x₀ ^ (e - 1) * x₀) := by ring
        _ = x₂ := by rw [mul_comm (x₀ ^ (e - 1)), hinv, mul_one]
    have himg : (S.filter (fun x => π x = π x₀)).image (fun x => x * x₀ ^ (e - 1)) ⊆ K := by
      intro u hu
      rcases mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases mem_filter.mp hx with ⟨hxS, hxπ⟩
      have hxe : x ^ e = 1 := (mem_filter.mp hxS).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · rw [mul_pow, hxe, one_mul, ← pow_mul, mul_comm (e - 1), pow_mul, hx₀e, one_pow]
      · rw [map_mul, map_pow, hxπ, ← map_pow, ← map_mul, hinv, map_one]
    calc (S.filter (fun x => π x = π x₀)).card
        = ((S.filter (fun x => π x = π x₀)).image (fun x => x * x₀ ^ (e - 1))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ K.card := Finset.card_le_card himg
      _ ≤ 2 * e := card_kernel_roots_le hr ha he
  have himg_le : (S.image π).card ≤ e := by
    have hsub : S.image π ⊆ (Finset.univ : Finset (ZMod r)).filter (fun y => y ^ e = 1) := by
      intro y hy
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← map_pow, (mem_filter.mp hx).2, map_one]
    exact (Finset.card_le_card hsub).trans (card_roots_prime_le hr he)
  have hpart : S.card = ∑ y ∈ S.image π, (S.filter (fun x => π x = y)).card := by
    rw [Finset.card_eq_sum_card_image π S]
  calc S.card = ∑ y ∈ S.image π, (S.filter (fun x => π x = y)).card := hpart
    _ ≤ ∑ _y ∈ S.image π, (2 * e) := Finset.sum_le_sum hfib
    _ = (S.image π).card * (2 * e) := by simp
    _ ≤ e * (2 * e) := Nat.mul_le_mul_right _ himg_le
    _ = 2 * e ^ 2 := by ring

private lemma card_roots_le {q e : ℕ} [NeZero q] (he : 1 ≤ e) :
    ((Finset.univ : Finset (ZMod q)).filter (fun x => x ^ e = 1)).card ≤
      (2 * e ^ 2) ^ q.primeFactors.card := by
  have hmain : ∀ n : ℕ, ∀ [NeZero n],
      ((Finset.univ : Finset (ZMod n)).filter (fun x => x ^ e = 1)).card ≤
        (2 * e ^ 2) ^ n.primeFactors.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h q ih =>
      intro hqnz
      have hqpos : 0 < q := Nat.pos_of_ne_zero hqnz.out
      by_cases hq1 : q = 1
      · subst hq1
        calc ((Finset.univ : Finset (ZMod 1)).filter (fun x => x ^ e = 1)).card
            ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
          _ = 1 := by simp
          _ = (2 * e ^ 2) ^ (1 : ℕ).primeFactors.card := by simp
      · have hne : q.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
        obtain ⟨r, hr_mem⟩ := hne
        have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
        have hr_dvd : r ∣ q := Nat.dvd_of_mem_primeFactors hr_mem
        set a := q.factorization r
        have ha1 : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hr (by omega) hr_dvd
        set q₁ := r ^ a
        set q₂ := q / q₁
        have hq1_dvd : q₁ ∣ q := Nat.ordProj_dvd q r
        have hq_eq : q = q₁ * q₂ := (Nat.mul_div_cancel' hq1_dvd).symm
        have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_ordCompl hr (by omega)).pow_left a
        have hq2_pos : 0 < q₂ := Nat.div_pos (Nat.le_of_dvd hqpos hq1_dvd) (pow_pos hr.pos _)
        have hq1_gt1 : 1 < q₁ := one_lt_pow₀ hr.one_lt (by omega)
        have hq2_lt : q₂ < q := by nlinarith
        have : NeZero q₁ := ⟨by positivity⟩
        have : NeZero q₂ := ⟨by omega⟩
        have hr_not_q2 : r ∉ q₂.primeFactors := by
          intro hmem
          have hdvd := Nat.dvd_of_mem_primeFactors hmem
          have h1 := Nat.not_dvd_ordCompl hr (by omega : q ≠ 0)
          exact h1 hdvd
        have hpf_eq : q.primeFactors = insert r q₂.primeFactors := by
          rw [hq_eq, Nat.primeFactors_mul (by positivity) (by omega),
            Nat.primeFactors_pow r (by omega), hr.primeFactors, Finset.singleton_union]
        have hcard_pf : q.primeFactors.card = q₂.primeFactors.card + 1 := by
          rw [hpf_eq, Finset.card_insert_of_notMem hr_not_q2]
        have hcrt : ((Finset.univ : Finset (ZMod q)).filter (fun x => x ^ e = 1)).card =
            ((Finset.univ : Finset (ZMod q₁)).filter (fun x => x ^ e = 1)).card *
            ((Finset.univ : Finset (ZMod q₂)).filter (fun x => x ^ e = 1)).card := by
          let φ : ZMod q ≃+* ZMod q₁ × ZMod q₂ :=
            (ZMod.ringEquivCongr hq_eq).trans (ZMod.chineseRemainder hcop)
          let S := (Finset.univ : Finset (ZMod q)).filter (fun x => x ^ e = 1)
          let S1 := (Finset.univ : Finset (ZMod q₁)).filter (fun x => x ^ e = 1)
          let S2 := (Finset.univ : Finset (ZMod q₂)).filter (fun x => x ^ e = 1)
          have himg : S.image φ = S1 ×ˢ S2 := by
            ext ⟨y₁, y₂⟩
            simp only [mem_image, mem_filter, mem_univ, true_and, mem_product, S, S1, S2]
            constructor
            · rintro ⟨x, hxe, hφ⟩
              have hpow : (φ x) ^ e = 1 := by rw [← map_pow, hxe, map_one]
              rw [hφ] at hpow
              exact ⟨congrArg Prod.fst hpow, congrArg Prod.snd hpow⟩
            · rintro ⟨h1, h2⟩
              refine ⟨φ.symm (y₁, y₂), ?_, φ.apply_symm_apply _⟩
              apply φ.injective
              rw [map_pow, φ.apply_symm_apply, map_one]
              exact Prod.ext h1 h2
          rw [← Finset.card_product, ← himg, Finset.card_image_of_injective _ φ.injective]
        rw [hcrt, hcard_pf, pow_succ']
        exact Nat.mul_le_mul (card_roots_prime_pow_le hr ha1 he) (ih q₂ hq2_lt)
  exact hmain q

private lemma card_mod_range_le {q P : ℕ} (hq : 0 < q) (c : ZMod q) :
    ((Finset.range (P + 1)).filter (fun p : ℕ => (p : ZMod q) = c)).card ≤ P / q + 1 := by
  have : NeZero q := ⟨by omega⟩
  let S : Finset ℕ := (Finset.range (P + 1)).filter (fun p => (p : ZMod q) = c)
  have hinj : Set.InjOn (fun p : ℕ => p / q) (S : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ hdiv
    dsimp only at hdiv
    have hm1 : p₁ % q = c.val := by
      have h := congrArg ZMod.val (mem_filter.mp hp₁).2
      rwa [ZMod.val_natCast] at h
    have hm2 : p₂ % q = c.val := by
      have h := congrArg ZMod.val (mem_filter.mp hp₂).2
      rwa [ZMod.val_natCast] at h
    rw [← Nat.div_add_mod p₁ q, ← Nat.div_add_mod p₂ q, hdiv, hm1, hm2]
  have himg : S.image (fun p => p / q) ⊆ Finset.range (P / q + 1) := by
    intro t ht
    rcases mem_image.mp ht with ⟨p, hp, rfl⟩
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1))
  change S.card ≤ P / q + 1
  calc S.card = (S.image (fun p => p / q)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (P / q + 1)).card := Finset.card_le_card himg
    _ = P / q + 1 := Finset.card_range _

private lemma card_pow_mod_one_le {q P e : ℕ} (hq : 0 < q) (he : 1 ≤ e) :
    ((Finset.range (P + 1)).filter (fun p : ℕ => (p : ZMod q) ^ e = 1)).card ≤
      (2 * e ^ 2) ^ q.primeFactors.card * (P / q + 1) := by
  have : NeZero q := ⟨by omega⟩
  let R := (Finset.univ : Finset (ZMod q)).filter (fun c => c ^ e = 1)
  have hsub : (Finset.range (P + 1)).filter (fun p : ℕ => (p : ZMod q) ^ e = 1) ⊆
      R.biUnion (fun c => (Finset.range (P + 1)).filter (fun p : ℕ => (p : ZMod q) = c)) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpr, hpe⟩
    exact mem_biUnion.mpr ⟨(p : ZMod q), mem_filter.mpr ⟨mem_univ _, hpe⟩,
      mem_filter.mpr ⟨hpr, rfl⟩⟩
  calc ((Finset.range (P + 1)).filter (fun p : ℕ => (p : ZMod q) ^ e = 1)).card
      ≤ (R.biUnion (fun c => (Finset.range (P + 1)).filter (fun p : ℕ => (p : ZMod q) = c))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ c ∈ R, ((Finset.range (P + 1)).filter (fun p : ℕ => (p : ZMod q) = c)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ R, (P / q + 1) := Finset.sum_le_sum (fun c _ => card_mod_range_le hq c)
    _ = R.card * (P / q + 1) := by simp
    _ ≤ (2 * e ^ 2) ^ q.primeFactors.card * (P / q + 1) :=
        Nat.mul_le_mul_right _ (card_roots_le he)

private lemma pow_omega_le {B K M q : ℕ} (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hqM : q ≤ M ^ K) :
    B ^ q.primeFactors.card ≤ B ^ (B ^ K + 1) * M := by
  set T := B ^ K
  let S_small := q.primeFactors.filter (fun r => r ≤ T)
  let S_big := q.primeFactors.filter (fun r => T < r)
  have hdisj : Disjoint S_small S_big := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have hunion : q.primeFactors = S_small ∪ S_big := by
    ext r
    simp only [S_small, S_big, mem_union, mem_filter]
    constructor
    · intro hr; by_cases h : r ≤ T <;> [exact Or.inl ⟨hr, h⟩; exact Or.inr ⟨hr, by omega⟩]
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  have hcard_eq : q.primeFactors.card = S_small.card + S_big.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hsmall_le : S_small.card ≤ T + 1 := by
    have hsub : S_small ⊆ Finset.range (T + 1) := by
      intro r hr; rw [mem_range]; have := (mem_filter.mp hr).2; omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hbig_le : B ^ S_big.card ≤ M := by
    have hpow : (B ^ S_big.card) ^ K ≤ M ^ K := by
      calc (B ^ S_big.card) ^ K = (B ^ K) ^ S_big.card := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ∏ _r ∈ S_big, T := by simp [T]
        _ ≤ ∏ r ∈ S_big, r := Finset.prod_le_prod' (fun r hr => le_of_lt (mem_filter.mp hr).2)
        _ ≤ ∏ r ∈ q.primeFactors, r := by
            apply Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
            intro r hr _; exact (Nat.prime_of_mem_primeFactors hr).one_le
        _ ≤ q := Nat.le_of_dvd hq0 (Nat.prod_primeFactors_dvd q)
        _ ≤ M ^ K := hqM
    exact (Nat.pow_le_pow_iff_left (by omega : K ≠ 0)).mp hpow
  rw [hcard_eq, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hB hsmall_le) hbig_le

end RootsModQ

private lemma pow_five_mul_le_ten_pow (t : ℕ) (ht : 40 ≤ t) : (5 * t) ^ 5 ≤ 10 ^ t := by
  induction t, ht using Nat.le_induction with
  | base =>
    calc (5 * 40) ^ 5 = 320000000000 := by norm_num
      _ ≤ 10 ^ 12 := by norm_num
      _ ≤ 10 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  | succ n hn ih =>
    have hstep : (5 * (n + 1)) ^ 5 ≤ 10 * (5 * n) ^ 5 := by
      have h1 : (n + 1) ^ 5 ≤ 10 * n ^ 5 := by
        have h2 : 2 * (n + 1) ≤ 3 * n := by omega
        have h3 : (2 * (n + 1)) ^ 5 ≤ (3 * n) ^ 5 := Nat.pow_le_pow_left h2 5
        have h4 : 32 * (n + 1) ^ 5 ≤ 243 * n ^ 5 := by
          calc 32 * (n + 1) ^ 5 = (2 * (n + 1)) ^ 5 := by ring
            _ ≤ (3 * n) ^ 5 := h3
            _ = 243 * n ^ 5 := by ring
        omega
      calc (5 * (n + 1)) ^ 5 = 5 ^ 5 * (n + 1) ^ 5 := by ring
        _ ≤ 5 ^ 5 * (10 * n ^ 5) := Nat.mul_le_mul_left _ h1
        _ = 10 * (5 * n) ^ 5 := by ring
    calc (5 * (n + 1)) ^ 5 ≤ 10 * (5 * n) ^ 5 := hstep
      _ ≤ 10 * 10 ^ n := Nat.mul_le_mul_left 10 ih
      _ = 10 ^ (n + 1) := by rw [pow_succ']

private lemma coeff_le_ten_pow {b C d m : ℕ} (hd200 : 200 ≤ d) (hd_big : 200 * (C + b + 2) ≤ d)
    (hm_ge : d / 4 - 3 ≤ m) :
    4 * (d + 1) * (b + 2) * (2 * C) * (10 * (d + 1) * (b + 2)) ≤ 10 ^ m := by
  have hm_ge40 : 40 ≤ m := by omega
  have h1 : 4 * (d + 1) * (b + 2) * (2 * C) * (10 * (d + 1) * (b + 2)) =
      80 * C * (b + 2) ^ 2 * (d + 1) ^ 2 := by ring
  rw [h1]
  have h160C : 160 * C ≤ d := by omega
  have hb_le : b + 2 ≤ d := by omega
  have hd1_le : (d + 1) ^ 2 ≤ 2 * d ^ 2 := by nlinarith
  have hbb : (b + 2) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hb_le 2
  have h2 : 80 * C * (b + 2) ^ 2 * (d + 1) ^ 2 ≤ d ^ 5 := by
    calc 80 * C * (b + 2) ^ 2 * (d + 1) ^ 2
        ≤ 80 * C * d ^ 2 * (2 * d ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hbb) hd1_le
      _ = (160 * C) * d ^ 4 := by ring
      _ ≤ d * d ^ 4 := Nat.mul_le_mul_right _ h160C
      _ = d ^ 5 := by ring
  have h3 : d ≤ 5 * m := by omega
  have h4 : d ^ 5 ≤ 10 ^ m :=
    (Nat.pow_le_pow_left h3 5).trans (pow_five_mul_le_ten_pow m hm_ge40)
  exact h2.trans h4

theorem OMA.solution : OMA.R_oeis_a086920_R1_H2_R1_H2_R1.H3 := by
  intro b hb
  set E : ℕ := 4 * (b + 2)
  set B : ℕ := 2 * E ^ 2
  set K : ℕ := 10 * (b + 1)
  have hB1 : 1 ≤ B := by dsimp [B, E]; nlinarith
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  obtain ⟨C, hC1, hC_bound⟩ : ∃ C : ℕ, 1 ≤ C ∧
      ∀ M q : ℕ, 0 < q → q ≤ M ^ K → B ^ q.primeFactors.card ≤ C * M :=
    ⟨B ^ (B ^ K + 1), Nat.one_le_pow _ _ hB1, fun M q hq0 hqM => pow_omega_le hB1 hK1 hq0 hqM⟩
  let D₀ : ℕ := max 200 (200 * (C + b + 2))
  rw [Filter.eventually_atTop]
  refine ⟨D₀, fun d hd q hqpos hqle => ?_⟩
  have hd200 : 200 ≤ d := le_trans (le_max_left _ _) hd
  have hd_big : 200 * (C + b + 2) ≤ d := le_trans (le_max_right _ _) hd
  let I : Finset ℕ := Finset.Ico (10 ^ d) (10 ^ (d + 1))
  let badK : Finset ℕ := I.filter (fun k => ¬ (q * k + 1).Prime ∧ IsPrimePow (q * k + 1))
  have h10b_le : 10 * b + 1 ≤ 10 ^ (d + 1) := by
    have h1 : 10 * b + 1 ≤ d + 1 := by omega
    have h2 : d + 1 < 10 ^ (d + 1) := Nat.lt_pow_self (by omega : 1 < 10)
    omega
  have hX_bound : ∀ k ∈ I, q * k + 1 ≤ 10 ^ ((d + 1) * (b + 2)) := by
    intro k hk
    have hk_lt : k < 10 ^ (d + 1) := (mem_Ico.mp hk).2
    calc q * k + 1 ≤ q * 10 ^ (d + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left q hk_lt.le) 1
      _ ≤ (10 * b * 10 ^ ((d + 1) * b)) * 10 ^ (d + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hqle) 1
      _ = 10 * b * 10 ^ ((d + 1) * b + (d + 1)) + 1 := by rw [pow_add]; ring
      _ ≤ (10 * b + 1) * 10 ^ ((d + 1) * b + (d + 1)) := by
          have hpos : 1 ≤ 10 ^ ((d + 1) * b + (d + 1)) := Nat.one_le_pow _ _ (by omega)
          nlinarith
      _ ≤ 10 ^ (d + 1) * 10 ^ ((d + 1) * b + (d + 1)) := Nat.mul_le_mul_right _ h10b_le
      _ = 10 ^ ((d + 1) * (b + 2)) := by rw [← pow_add]; congr 1; ring
  have hvm_le : ∀ k ∈ I,
      (if (q * k + 1).Prime then 0 else ArithmeticFunction.vonMangoldt (q * k + 1)) ≤
        if k ∈ badK then ((10 * (d + 1) * (b + 2) : ℕ) : ℝ) else 0 := by
    intro k hk
    by_cases hp : (q * k + 1).Prime
    · simp only [hp, ↓reduceIte]
      split_ifs <;> positivity
    · simp only [hp, ↓reduceIte]
      by_cases hpp : IsPrimePow (q * k + 1)
      · have hmem : k ∈ badK := mem_filter.mpr ⟨hk, hp, hpp⟩
        simp only [hmem, ↓reduceIte]
        have hle1 : ArithmeticFunction.vonMangoldt (q * k + 1) ≤ Real.log ((q * k + 1 : ℕ) : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
        have hle2 : Real.log ((q * k + 1 : ℕ) : ℝ) ≤ Real.log (((10 ^ ((d + 1) * (b + 2)) : ℕ) : ℝ)) := by
          apply Real.log_le_log (by positivity)
          exact_mod_cast hX_bound k hk
        have hle3 : Real.log (((10 ^ ((d + 1) * (b + 2)) : ℕ) : ℝ)) ≤ ((10 * (d + 1) * (b + 2) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
          push_cast
          have hlog10 : Real.log 10 ≤ 10 := Real.log_le_self (by norm_num)
          have hdb : (0 : ℝ) ≤ ((d : ℝ) + 1) * ((b : ℝ) + 2) := by positivity
          nlinarith
        exact hle1.trans (hle2.trans hle3)
      · have hnot : k ∉ badK := by simp [badK, hpp]
        simp only [hnot, ↓reduceIte]
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  have hsum_le :
      (∑ k ∈ I, if (q * k + 1).Prime then 0 else ArithmeticFunction.vonMangoldt (q * k + 1)) ≤
        (badK.card : ℝ) * ((10 * (d + 1) * (b + 2) : ℕ) : ℝ) := by
    calc _ ≤ ∑ k ∈ I, (if k ∈ badK then ((10 * (d + 1) * (b + 2) : ℕ) : ℝ) else 0) :=
          Finset.sum_le_sum hvm_le
      _ = ∑ _k ∈ badK, ((10 * (d + 1) * (b + 2) : ℕ) : ℝ) := by
          rw [← Finset.sum_filter]
          have : I.filter (fun k => k ∈ badK) = badK := by
            ext k; simp only [mem_filter, badK]; tauto
          rw [this]
      _ = (badK.card : ℝ) * ((10 * (d + 1) * (b + 2) : ℕ) : ℝ) := by simp
  set Emax : ℕ := 4 * (d + 1) * (b + 2)
  have hbad_decomp : ∀ k ∈ badK, ∃ e ∈ Finset.Icc 2 Emax,
      ∃ p : ℕ, p.Prime ∧ p ^ e = q * k + 1 := by
    intro k hk
    rcases mem_filter.mp hk with ⟨hkI, hnp, hpp⟩
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, e, hp, hepos, hpe⟩ := hpp
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      rw [he1, pow_one] at hpe
      exact hnp (hpe ▸ hp)
    have he_le : e ≤ Emax := by
      have h1 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      have h2 : p ^ e ≤ 10 ^ ((d + 1) * (b + 2)) := hpe.symm ▸ hX_bound k hkI
      have h3 : 10 ^ ((d + 1) * (b + 2)) ≤ 2 ^ Emax := by
        have h10_16 : 10 ≤ 2 ^ 4 := by norm_num
        calc 10 ^ ((d + 1) * (b + 2)) ≤ (2 ^ 4) ^ ((d + 1) * (b + 2)) := Nat.pow_le_pow_left h10_16 _
          _ = 2 ^ Emax := by rw [← pow_mul]; congr 1; dsimp [Emax]; ring
      have h2e : 2 ^ e ≤ 2 ^ Emax := h1.trans (h2.trans h3)
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2e
    exact ⟨e, mem_Icc.mpr ⟨he2, he_le⟩, p, hp, hpe⟩
  let badKe (e : ℕ) : Finset ℕ :=
    badK.filter (fun k => ∃ p : ℕ, p.Prime ∧ p ^ e = q * k + 1)
  have hbadK_sub : badK ⊆ (Finset.Icc 2 Emax).biUnion badKe := by
    intro k hk
    obtain ⟨e, he, p, hp, hpe⟩ := hbad_decomp k hk
    exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hk, p, hp, hpe⟩⟩
  have hbadKe_le : ∀ e ∈ Finset.Icc 2 Emax,
      (badKe e).card ≤ 2 * C * 10 ^ (3 * d / 4 + 3) := by
    intro e he
    rcases mem_Icc.mp he with ⟨he2, _⟩
    by_cases hbig_e : E ≤ e
    · have hp_le : ∀ k ∈ badKe e, ∃ p ∈ Finset.range (10 ^ ((d + 1) / 4 + 1) + 1), p ^ e = q * k + 1 := by
        intro k hk
        rcases mem_filter.mp hk with ⟨hkbad, p, hp, hpe⟩
        refine ⟨p, mem_range.mpr (Nat.lt_succ_of_le ?_), hpe⟩
        have h1 : p ^ E ≤ 10 ^ ((d + 1) * (b + 2)) := by
          calc p ^ E ≤ p ^ e := Nat.pow_le_pow_right hp.pos hbig_e
            _ = q * k + 1 := hpe
            _ ≤ 10 ^ ((d + 1) * (b + 2)) := hX_bound k (mem_filter.mp hkbad).1
        have h2 : 10 ^ ((d + 1) * (b + 2)) ≤ (10 ^ ((d + 1) / 4 + 1)) ^ E := by
          rw [← pow_mul]
          apply Nat.pow_le_pow_right (by omega)
          have hdiv : d + 1 ≤ 4 * ((d + 1) / 4 + 1) := by omega
          dsimp [E]
          nlinarith
        exact (Nat.pow_le_pow_iff_left (by dsimp [E]; omega : E ≠ 0)).mp (h1.trans h2)
      choose pf hpf_mem hpf_eq using hp_le
      have hcard : (badKe e).card ≤ 10 ^ ((d + 1) / 4 + 1) + 1 := by
        let g : ℕ → ℕ := fun k => if hk : k ∈ badKe e then pf k hk else 0
        have hinj : Set.InjOn g (badKe e : Set ℕ) := by
          intro k₁ hk₁ k₂ hk₂ h12
          have hk₁' : k₁ ∈ badKe e := hk₁
          have hk₂' : k₂ ∈ badKe e := hk₂
          dsimp [g] at h12
          simp only [hk₁', hk₂', ↓reduceDIte] at h12
          have hq1 := hpf_eq k₁ hk₁'
          have hq2 := hpf_eq k₂ hk₂'
          rw [h12] at hq1
          have : q * k₁ + 1 = q * k₂ + 1 := hq1.symm.trans hq2
          exact Nat.eq_of_mul_eq_mul_left hqpos (by omega)
        have himg : (badKe e).image g ⊆ Finset.range (10 ^ ((d + 1) / 4 + 1) + 1) := by
          intro y hy
          rcases mem_image.mp hy with ⟨k, hk, rfl⟩
          simp only [g, hk, ↓reduceDIte]
          exact hpf_mem k hk
        calc (badKe e).card = ((badKe e).image g).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (10 ^ ((d + 1) / 4 + 1) + 1)).card := Finset.card_le_card himg
          _ = 10 ^ ((d + 1) / 4 + 1) + 1 := Finset.card_range _
      have hpow_le : 10 ^ ((d + 1) / 4 + 1) ≤ 10 ^ (3 * d / 4 + 3) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpos10 : 1 ≤ 10 ^ (3 * d / 4 + 3) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · have he_lt : e < E := by omega
      by_cases hq_small : q ≤ 10 ^ (d / 2)
      · have hp_le : ∀ k ∈ badKe e, ∃ p ∈ Finset.range (10 ^ (3 * d / 4 + 2) + 1), p ^ e = q * k + 1 := by
          intro k hk
          rcases mem_filter.mp hk with ⟨hkbad, p, hp, hpe⟩
          have hkI := (mem_filter.mp hkbad).1
          have hk_lt : k < 10 ^ (d + 1) := (mem_Ico.mp hkI).2
          refine ⟨p, mem_range.mpr (Nat.lt_succ_of_le ?_), hpe⟩
          have h1 : p ^ 2 ≤ (10 ^ (3 * d / 4 + 2)) ^ 2 := by
            calc p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
              _ = q * k + 1 := hpe
              _ ≤ 10 ^ (d / 2) * 10 ^ (d + 1) + 1 := by nlinarith
              _ ≤ 2 * 10 ^ (d / 2 + (d + 1)) := by
                  rw [pow_add 10 (d / 2) (d + 1)]
                  have : 1 ≤ 10 ^ (d / 2) * 10 ^ (d + 1) :=
                    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
                  omega
              _ ≤ 10 ^ (d / 2 + d + 2) := by
                  rw [show d / 2 + d + 2 = (d / 2 + (d + 1)) + 1 by omega, pow_succ]; omega
              _ ≤ 10 ^ (2 * (3 * d / 4 + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
              _ = (10 ^ (3 * d / 4 + 2)) ^ 2 := by rw [← pow_mul, mul_comm]
          exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp h1
        choose pf hpf_mem hpf_eq using hp_le
        have hcard : (badKe e).card ≤ 10 ^ (3 * d / 4 + 2) + 1 := by
          let g : ℕ → ℕ := fun k => if hk : k ∈ badKe e then pf k hk else 0
          have hinj : Set.InjOn g (badKe e : Set ℕ) := by
            intro k₁ hk₁ k₂ hk₂ h12
            have hk₁' : k₁ ∈ badKe e := hk₁
            have hk₂' : k₂ ∈ badKe e := hk₂
            dsimp [g] at h12
            simp only [hk₁', hk₂', ↓reduceDIte] at h12
            have hq1 := hpf_eq k₁ hk₁'
            have hq2 := hpf_eq k₂ hk₂'
            rw [h12] at hq1
            exact Nat.eq_of_mul_eq_mul_left hqpos (by omega)
          have himg : (badKe e).image g ⊆ Finset.range (10 ^ (3 * d / 4 + 2) + 1) := by
            intro y hy
            rcases mem_image.mp hy with ⟨k, hk, rfl⟩
            simp only [g, hk, ↓reduceDIte]
            exact hpf_mem k hk
          calc (badKe e).card = ((badKe e).image g).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (10 ^ (3 * d / 4 + 2) + 1)).card := Finset.card_le_card himg
            _ = 10 ^ (3 * d / 4 + 2) + 1 := Finset.card_range _
        have hpow_le : 10 ^ (3 * d / 4 + 2) ≤ 10 ^ (3 * d / 4 + 3) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hpos10 : 1 ≤ 10 ^ (3 * d / 4 + 3) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      · have hq_big : 10 ^ (d / 2) < q := by omega
        set P : ℕ := Nat.sqrt (2 * q * 10 ^ (d + 1))
        have hP_div : P / q ≤ 10 ^ (d / 4 + 2) := by
          have h1 : (P / q) ^ 2 * q ≤ 2 * 10 ^ (d + 1) := by
            have h2 : (P / q) * q ≤ P := Nat.div_mul_le_self P q
            have h3 : ((P / q) * q) ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left h2 2
            have h4 : P ^ 2 ≤ 2 * q * 10 ^ (d + 1) := by rw [sq]; exact Nat.sqrt_le _
            have h5 : (P / q) ^ 2 * q * q ≤ (2 * 10 ^ (d + 1)) * q := by
              calc (P / q) ^ 2 * q * q = ((P / q) * q) ^ 2 := by ring
                _ ≤ P ^ 2 := h3
                _ ≤ 2 * q * 10 ^ (d + 1) := h4
                _ = (2 * 10 ^ (d + 1)) * q := by ring
            exact Nat.le_of_mul_le_mul_right h5 hqpos
          have h2 : (P / q) ^ 2 * 10 ^ (d / 2) ≤ (10 ^ (d / 4 + 2)) ^ 2 * 10 ^ (d / 2) := by
            calc (P / q) ^ 2 * 10 ^ (d / 2) ≤ (P / q) ^ 2 * q := Nat.mul_le_mul_left _ hq_big.le
              _ ≤ 2 * 10 ^ (d + 1) := h1
              _ ≤ 10 ^ (d + 2) := by rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]; omega
              _ ≤ 10 ^ (2 * (d / 4 + 2) + d / 2) := Nat.pow_le_pow_right (by omega) (by omega)
              _ = (10 ^ (d / 4 + 2)) ^ 2 * 10 ^ (d / 2) := by
                  rw [pow_add, ← pow_mul, mul_comm (d / 4 + 2) 2]
          have h3 : (P / q) ^ 2 ≤ (10 ^ (d / 4 + 2)) ^ 2 :=
            Nat.le_of_mul_le_mul_right h2 (pow_pos (by omega) _)
          exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp h3
        have hp_in : ∀ k ∈ badKe e,
            ∃ p ∈ (Finset.range (P + 1)).filter (fun p : ℕ => (p : ZMod q) ^ e = 1), p ^ e = q * k + 1 := by
          intro k hk
          rcases mem_filter.mp hk with ⟨hkbad, p, hp, hpe⟩
          have hkI := (mem_filter.mp hkbad).1
          have hk_lt : k < 10 ^ (d + 1) := (mem_Ico.mp hkI).2
          have hpP : p ≤ P := by
            rw [Nat.le_sqrt]
            have h1 : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
            have h2 : q * k + 1 ≤ 2 * q * 10 ^ (d + 1) := by
              have : 1 ≤ q * 10 ^ (d + 1) := Nat.mul_pos hqpos (pow_pos (by omega) _)
              nlinarith
            nlinarith
          have hpmod : (p : ZMod q) ^ e = 1 := by
            rw [← Nat.cast_pow, hpe, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
              zero_mul, zero_add, Nat.cast_one]
          exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpP), hpmod⟩, hpe⟩
        choose pf hpf_mem hpf_eq using hp_in
        have hcard_le : (badKe e).card ≤
            ((Finset.range (P + 1)).filter (fun p : ℕ => (p : ZMod q) ^ e = 1)).card := by
          let g : ℕ → ℕ := fun k => if hk : k ∈ badKe e then pf k hk else 0
          have hinj : Set.InjOn g (badKe e : Set ℕ) := by
            intro k₁ hk₁ k₂ hk₂ h12
            have hk₁' : k₁ ∈ badKe e := hk₁
            have hk₂' : k₂ ∈ badKe e := hk₂
            dsimp [g] at h12
            simp only [hk₁', hk₂', ↓reduceDIte] at h12
            have hq1 := hpf_eq k₁ hk₁'
            have hq2 := hpf_eq k₂ hk₂'
            rw [h12] at hq1
            exact Nat.eq_of_mul_eq_mul_left hqpos (by omega)
          have himg : (badKe e).image g ⊆
              (Finset.range (P + 1)).filter (fun p : ℕ => (p : ZMod q) ^ e = 1) := by
            intro y hy
            rcases mem_image.mp hy with ⟨k, hk, rfl⟩
            simp only [g, hk, ↓reduceDIte]
            exact hpf_mem k hk
          calc (badKe e).card = ((badKe e).image g).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ _ := Finset.card_le_card himg
        have hqMK : q ≤ (10 ^ ((d + 1) / 10 + 1)) ^ K := by
          calc q ≤ 10 * b * 10 ^ ((d + 1) * b) := hqle
            _ ≤ 10 ^ (d + 1) * 10 ^ ((d + 1) * b) := Nat.mul_le_mul_right _ (by omega)
            _ = 10 ^ ((d + 1) * (b + 1)) := by rw [← pow_add]; congr 1; ring
            _ ≤ 10 ^ (((d + 1) / 10 + 1) * K) := by
                apply Nat.pow_le_pow_right (by omega)
                have hdiv : d + 1 ≤ 10 * ((d + 1) / 10 + 1) := by omega
                dsimp [K]
                nlinarith
            _ = (10 ^ ((d + 1) / 10 + 1)) ^ K := by rw [pow_mul]
        have homega : (2 * e ^ 2) ^ q.primeFactors.card ≤ C * 10 ^ ((d + 1) / 10 + 1) := by
          have h2e : 2 * e ^ 2 ≤ B := by dsimp [B]; nlinarith
          calc (2 * e ^ 2) ^ q.primeFactors.card ≤ B ^ q.primeFactors.card :=
                Nat.pow_le_pow_left h2e _
            _ ≤ C * 10 ^ ((d + 1) / 10 + 1) := hC_bound _ _ hqpos hqMK
        have hstep := card_pow_mod_one_le (P := P) hqpos (by omega : 1 ≤ e)
        have hexp_le : ((d + 1) / 10 + 1) + (d / 4 + 2) ≤ 3 * d / 4 + 3 := by omega
        calc (badKe e).card ≤ (2 * e ^ 2) ^ q.primeFactors.card * (P / q + 1) := hcard_le.trans hstep
          _ ≤ (C * 10 ^ ((d + 1) / 10 + 1)) * (10 ^ (d / 4 + 2) + 1) :=
              Nat.mul_le_mul homega (Nat.add_le_add_right hP_div 1)
          _ ≤ (C * 10 ^ ((d + 1) / 10 + 1)) * (2 * 10 ^ (d / 4 + 2)) := by
              have : 1 ≤ 10 ^ (d / 4 + 2) := Nat.one_le_pow _ _ (by omega)
              exact Nat.mul_le_mul_left _ (by omega)
          _ = 2 * C * (10 ^ ((d + 1) / 10 + 1) * 10 ^ (d / 4 + 2)) := by ring
          _ = 2 * C * 10 ^ (((d + 1) / 10 + 1) + (d / 4 + 2)) := by rw [← pow_add]
          _ ≤ 2 * C * 10 ^ (3 * d / 4 + 3) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_le)
  have hbadK_card : badK.card ≤ Emax * (2 * C * 10 ^ (3 * d / 4 + 3)) := by
    calc badK.card ≤ ((Finset.Icc 2 Emax).biUnion badKe).card := Finset.card_le_card hbadK_sub
      _ ≤ ∑ e ∈ Finset.Icc 2 Emax, (badKe e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ Finset.Icc 2 Emax, (2 * C * 10 ^ (3 * d / 4 + 3)) := Finset.sum_le_sum hbadKe_le
      _ = (Finset.Icc 2 Emax).card * (2 * C * 10 ^ (3 * d / 4 + 3)) := by simp
      _ ≤ Emax * (2 * C * 10 ^ (3 * d / 4 + 3)) := by
          apply Nat.mul_le_mul_right
          rw [Nat.card_Icc]; omega
  have hnat_final : badK.card * (10 * (d + 1) * (b + 2)) ≤ 10 ^ d := by
    set m : ℕ := d - (3 * d / 4 + 3)
    have hm_ge : d / 4 - 3 ≤ m := by omega
    have hsplit_pow : 10 ^ d = 10 ^ m * 10 ^ (3 * d / 4 + 3) := by
      rw [← pow_add, show m + (3 * d / 4 + 3) = d by omega]
    have hcoeff_le : Emax * (2 * C) * (10 * (d + 1) * (b + 2)) ≤ 10 ^ m :=
      coeff_le_ten_pow hd200 hd_big hm_ge
    calc badK.card * (10 * (d + 1) * (b + 2))
        ≤ Emax * (2 * C * 10 ^ (3 * d / 4 + 3)) * (10 * (d + 1) * (b + 2)) :=
          Nat.mul_le_mul_right _ hbadK_card
      _ = (Emax * (2 * C) * (10 * (d + 1) * (b + 2))) * 10 ^ (3 * d / 4 + 3) := by ring
      _ ≤ 10 ^ m * 10 ^ (3 * d / 4 + 3) := Nat.mul_le_mul_right _ hcoeff_le
      _ = 10 ^ d := hsplit_pow.symm
  calc (∑ k ∈ I, if (q * k + 1).Prime then 0 else ArithmeticFunction.vonMangoldt (q * k + 1))
      ≤ (badK.card : ℝ) * ((10 * (d + 1) * (b + 2) : ℕ) : ℝ) := hsum_le
    _ = ((badK.card * (10 * (d + 1) * (b + 2)) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((10 ^ d : ℕ) : ℝ) := by exact_mod_cast hnat_final
    _ = (10 : ℝ) ^ d := by push_cast; rfl

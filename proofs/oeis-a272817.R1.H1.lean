import OMAReductions.R_oeis_a272817_R1

-- Step oeis-a272817.R1.H1: hypothesis H1 of reduction oeis-a272817.R1
-- Credit: @ebastos

section OeisA272817H1

open OMA.S_oeis_a272817

private lemma card_divisors_mul_of_coprime {a b : ℕ} (h : a.Coprime b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun (p : ℕ × ℕ) _ => p.1 * p.2) ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors h1) (Nat.dvd_of_mem_divisors h2),
        mul_ne_zero ha hb⟩
  · rintro ⟨d₁, d₂⟩ hp ⟨e₁, e₂⟩ hq heq
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases Finset.mem_product.mp hq with ⟨k1, k2⟩
    have hd1 : d₁ ∣ a := Nat.dvd_of_mem_divisors h1
    have hd2 : d₂ ∣ b := Nat.dvd_of_mem_divisors h2
    have he1 : e₁ ∣ a := Nat.dvd_of_mem_divisors k1
    have he2 : e₂ ∣ b := Nat.dvd_of_mem_divisors k2
    have hcop12 : d₁.Coprime e₂ := h.coprime_dvd_left hd1 |>.coprime_dvd_right he2
    have hcop21 : e₁.Coprime d₂ := h.coprime_dvd_left he1 |>.coprime_dvd_right hd2
    have hd1e1 : d₁ ∣ e₁ := hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right d₁ d₂)
    have he1d1 : e₁ ∣ d₁ := hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right e₁ e₂)
    have h1eq : d₁ = e₁ := Nat.dvd_antisymm hd1e1 he1d1
    have hd1ne : d₁ ≠ 0 := ne_zero_of_dvd_ne_zero ha hd1
    have h2eq : d₂ = e₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd1ne) (h1eq ▸ heq)
    exact Prod.ext h1eq h2eq
  · intro d hd
    have hddvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb⟩⟩, ?_⟩
    exact (h.gcd_mul d).symm.trans (Nat.gcd_eq_left hddvd)

private lemma card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma card_divisors_pos {n : ℕ} (hn : 0 < n) : 0 < n.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

private lemma infinite_isHighlyComposite : {h : ℕ | IsHighlyComposite h}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨N, hN⟩
  let M := max N 1
  let D := (Finset.Icc 1 M).sup (fun m => m.divisors.card)
  have hex : ∃ k : ℕ, 0 < k ∧ D < k.divisors.card := by
    refine ⟨2 ^ D, by positivity, ?_⟩
    rw [card_divisors_prime_pow Nat.prime_two D]
    omega
  classical
  let h := Nat.find hex
  have hh : 0 < h ∧ D < h.divisors.card := Nat.find_spec hex
  have hhc : IsHighlyComposite h := by
    refine ⟨hh.1, fun m hm0 hmh => ?_⟩
    have hnot := Nat.find_min hex hmh
    have hle : m.divisors.card ≤ D := by
      by_contra hgt
      exact hnot ⟨hm0, Nat.lt_of_not_ge hgt⟩
    exact lt_of_le_of_lt hle hh.2
  have hleN : h ≤ N := hN hhc
  have hmem : h ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hh.1, le_trans hleN (le_max_left N 1)⟩
  have hleD : h.divisors.card ≤ D := Finset.le_sup (f := fun m => m.divisors.card) hmem
  omega

private def isHC48 (h : ℕ) : Bool :=
  decide (0 < h ∧ ∀ m ∈ Finset.range h, 0 < m → m.divisors.card < h.divisors.card)

private lemma isHC48_eq_true_iff {h : ℕ} : isHC48 h = true ↔ IsHighlyComposite h := by
  unfold isHC48 IsHighlyComposite
  simp only [decide_eq_true_eq, Finset.mem_range]
  constructor
  · rintro ⟨h0, hall⟩
    exact ⟨h0, fun m hm0 hmh => hall m hmh hm0⟩
  · rintro ⟨h0, hall⟩
    exact ⟨h0, fun m hmh hm0 => hall m hm0 hmh⟩

private lemma card_hc_lt_48 : ((Finset.range 48).filter (fun h => isHC48 h)).card = 7 := by
  decide

private lemma le_nth_isHighlyComposite_of_gt_seven {n : ℕ} (hn : 7 < n) :
    48 ≤ Nat.nth IsHighlyComposite (n - 1) := by
  by_contra hlt
  push Not at hlt
  have hinf := infinite_isHighlyComposite
  have hmono : StrictMono (Nat.nth IsHighlyComposite) := Nat.nth_strictMono hinf
  let S := (Finset.range 48).filter (fun h => isHC48 h)
  have hsub : (Finset.range 8).image (Nat.nth IsHighlyComposite) ⊆ S := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hi_le : i ≤ n - 1 := by
      have := Finset.mem_range.mp hi
      omega
    have hlt48 : Nat.nth IsHighlyComposite i < 48 :=
      lt_of_le_of_lt (hmono.monotone hi_le) hlt
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hlt48, isHC48_eq_true_iff.mpr (Nat.nth_mem_of_infinite hinf i)⟩
  have hcard : ((Finset.range 8).image (Nat.nth IsHighlyComposite)).card ≤ S.card :=
    Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_range, card_hc_lt_48] at hcard
  omega

private lemma factor_out_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    ∃ r : ℕ, n = p ^ (n.factorization p) * r ∧ p.Coprime r ∧ 0 < r := by
  have hdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨r, hr, ?_, ?_⟩
  · refine hp.coprime_iff_not_dvd.mpr ?_
    intro hpr
    have hmul : p ^ (n.factorization p + 1) ∣ n := by
      rw [pow_succ]
      conv_rhs => rw [hr]
      exact Nat.mul_dvd_mul_left _ hpr
    have hle := (hp.pow_dvd_iff_le_factorization hn.ne').mp hmul
    omega
  · by_contra hr0
    have : r = 0 := by omega
    rw [this, mul_zero] at hr
    omega

private lemma four_dvd_of_hc {h : ℕ} (hhc : IsHighlyComposite h) (h48 : 48 ≤ h) : 4 ∣ h := by
  by_contra hndvd4
  have hpos : 0 < h := hhc.1
  obtain ⟨m, hm_eq, h2m, hm_pos⟩ := factor_out_prime hpos Nat.prime_two
  set a := h.factorization 2
  have ha_le : a ≤ 1 := by
    by_contra ha2
    have h2 : 2 ≤ a := by omega
    have : 2 ^ 2 ∣ 2 ^ a := Nat.pow_dvd_pow 2 h2
    have : 4 ∣ h := dvd_trans this (hm_eq ▸ dvd_mul_right _ _)
    exact hndvd4 this
  have h2a_le : 2 ^ a ≤ 2 := by
    interval_cases a <;> decide
  have hm_ge : 24 ≤ m := by nlinarith
  by_cases hhas5 : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ m
  · obtain ⟨p, hp, hp5, hpm⟩ := hhas5
    obtain ⟨r, hr_eq, hpr, hr_pos⟩ := factor_out_prime hm_pos hp
    set b := m.factorization p
    have hb_ge : 1 ≤ b := (hp.dvd_iff_one_le_factorization hm_pos.ne').mp hpm
    have h2p : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p => by
        have := hp.eq_one_or_self_of_dvd 2 h2p
        omega
    have h2r : Nat.Coprime 2 r := h2m.coprime_dvd_right (hr_eq ▸ dvd_mul_left _ _)
    have h2a_p : Nat.Coprime (2 ^ a) (p ^ b * r) := by
      have hc := h2m.pow_left a
      rwa [hr_eq] at hc
    have hpb_r : Nat.Coprime (p ^ b) r := hpr.pow_left b
    have hd_h : h.divisors.card = (a + 1) * ((b + 1) * r.divisors.card) := by
      rw [hm_eq, hr_eq, card_divisors_mul_of_coprime h2a_p,
        card_divisors_mul_of_coprime hpb_r,
        card_divisors_prime_pow Nat.prime_two a,
        card_divisors_prime_pow hp b]
    let h' := 2 ^ (a + 2) * (p ^ (b - 1) * r)
    have hh'_pos : 0 < h' := by positivity
    have hh'_lt : h' < h := by
      have hpb : p ^ b = p * p ^ (b - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hb_ge]
      have h2a2 : 2 ^ (a + 2) = 4 * 2 ^ a := by ring
      have hpos_rest : 0 < 2 ^ a * (p ^ (b - 1) * r) := by positivity
      calc h' = 4 * (2 ^ a * (p ^ (b - 1) * r)) := by dsimp only [h']; rw [h2a2]; ring
        _ < p * (2 ^ a * (p ^ (b - 1) * r)) := Nat.mul_lt_mul_of_pos_right (by omega) hpos_rest
        _ = h := by rw [hm_eq, hr_eq, hpb]; ring
    have h2_pb1r : Nat.Coprime (2 ^ (a + 2)) (p ^ (b - 1) * r) :=
      ((h2p.pow_right (b - 1)).mul_right h2r).pow_left (a + 2)
    have hpb1_r : Nat.Coprime (p ^ (b - 1)) r := hpr.pow_left (b - 1)
    have hd_h' : h'.divisors.card = (a + 3) * (b * r.divisors.card) := by
      dsimp only [h']
      rw [card_divisors_mul_of_coprime h2_pb1r,
        card_divisors_mul_of_coprime hpb1_r,
        card_divisors_prime_pow Nat.prime_two (a + 2),
        card_divisors_prime_pow hp (b - 1),
        Nat.sub_add_cancel hb_ge]
    have hlt := hhc.2 h' hh'_pos hh'_lt
    rw [hd_h', hd_h] at hlt
    have hr_dpos := card_divisors_pos hr_pos
    have hineq : (a + 1) * (b + 1) ≤ (a + 3) * b := by
      interval_cases a <;> omega
    nlinarith
  · push Not at hhas5
    obtain ⟨r, hr_eq, h3r, hr_pos⟩ := factor_out_prime hm_pos Nat.prime_three
    set b := m.factorization 3
    have hr_eq_one : r = 1 := by
      by_contra hr1
      have hr2 : 2 ≤ r := by omega
      let q := r.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqr : q ∣ r := Nat.minFac_dvd r
      have hqm : q ∣ m := dvd_trans hqr (hr_eq ▸ dvd_mul_left _ _)
      have hq2 : q ≠ 2 := by
        intro hq2
        rw [hq2] at hqm
        exact (Nat.prime_two.coprime_iff_not_dvd.mp h2m) hqm
      have hq3 : q ≠ 3 := by
        intro hq3
        rw [hq3] at hqr
        exact (Nat.prime_three.coprime_iff_not_dvd.mp h3r) hqr
      have hq5 : 5 ≤ q := by
        have := hq.two_le
        have h4 : q ≠ 4 := fun h4 => by rw [h4] at hq; exact absurd hq (by decide)
        omega
      exact hhas5 q hq hq5 hqm
    rw [hr_eq_one, mul_one] at hr_eq
    have hb_ge3 : 3 ≤ b := by
      by_contra hb2
      have h3b : 3 ^ b ≤ 9 := by
        interval_cases b <;> decide
      rw [hr_eq] at hm_ge
      omega
    have h23 : Nat.Coprime 2 3 := by decide
    have hd_h : h.divisors.card = (a + 1) * (b + 1) := by
      rw [hm_eq, hr_eq, card_divisors_mul_of_coprime ((h23.pow_left a).pow_right b),
        card_divisors_prime_pow Nat.prime_two a,
        card_divisors_prime_pow Nat.prime_three b]
    let h' := 2 ^ (a + 3) * 3 ^ (b - 2)
    have hh'_pos : 0 < h' := by positivity
    have hh'_lt : h' < h := by
      have h3b : 3 ^ b = 9 * 3 ^ (b - 2) := by
        have : b = (b - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      have h2a3 : 2 ^ (a + 3) = 8 * 2 ^ a := by ring
      have hpos_rest : 0 < 2 ^ a * 3 ^ (b - 2) := by positivity
      calc h' = 8 * (2 ^ a * 3 ^ (b - 2)) := by dsimp only [h']; rw [h2a3]; ring
        _ < 9 * (2 ^ a * 3 ^ (b - 2)) := Nat.mul_lt_mul_of_pos_right (by omega) hpos_rest
        _ = h := by rw [hm_eq, hr_eq, h3b]; ring
    have hd_h' : h'.divisors.card = (a + 4) * (b - 1) := by
      dsimp only [h']
      rw [card_divisors_mul_of_coprime ((h23.pow_left (a + 3)).pow_right (b - 2)),
        card_divisors_prime_pow Nat.prime_two (a + 3),
        card_divisors_prime_pow Nat.prime_three (b - 2)]
      have : b - 2 + 1 = b - 1 := by omega
      rw [this]
    have hlt := hhc.2 h' hh'_pos hh'_lt
    rw [hd_h', hd_h] at hlt
    interval_cases a <;> omega

private lemma three_dvd_of_hc {h : ℕ} (hhc : IsHighlyComposite h) (h48 : 48 ≤ h) : 3 ∣ h := by
  by_contra hndvd3
  have hpos : 0 < h := hhc.1
  by_cases hhas5 : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ h
  · obtain ⟨p, hp, hp5, hph⟩ := hhas5
    obtain ⟨r, hr_eq, hpr, hr_pos⟩ := factor_out_prime hpos hp
    set b := h.factorization p
    have hb_ge : 1 ≤ b := (hp.dvd_iff_one_le_factorization hpos.ne').mp hph
    have h3r : Nat.Coprime 3 r :=
      Nat.prime_three.coprime_iff_not_dvd.mpr fun h3r =>
        hndvd3 (dvd_trans h3r (hr_eq ▸ dvd_mul_left _ _))
    have h3p : Nat.Coprime 3 p :=
      Nat.prime_three.coprime_iff_not_dvd.mpr fun h3p => by
        have := hp.eq_one_or_self_of_dvd 3 h3p
        omega
    have hd_h : h.divisors.card = (b + 1) * r.divisors.card := by
      rw [hr_eq, card_divisors_mul_of_coprime (hpr.pow_left b), card_divisors_prime_pow hp b]
    let h' := 3 * (p ^ (b - 1) * r)
    have hh'_pos : 0 < h' := by positivity
    have hh'_lt : h' < h := by
      have hpb : p ^ b = p * p ^ (b - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hb_ge]
      have hpos_rest : 0 < p ^ (b - 1) * r := by positivity
      calc h' = 3 * (p ^ (b - 1) * r) := rfl
        _ < p * (p ^ (b - 1) * r) := Nat.mul_lt_mul_of_pos_right (by omega) hpos_rest
        _ = h := by rw [hr_eq, hpb]; ring
    have h3_rest : Nat.Coprime 3 (p ^ (b - 1) * r) := (h3p.pow_right (b - 1)).mul_right h3r
    have hd_h' : h'.divisors.card = 2 * (b * r.divisors.card) := by
      dsimp only [h']
      rw [card_divisors_mul_of_coprime h3_rest,
        card_divisors_mul_of_coprime (hpr.pow_left (b - 1)),
        show (3 : ℕ).divisors.card = 2 by decide,
        card_divisors_prime_pow hp (b - 1),
        Nat.sub_add_cancel hb_ge]
    have hlt := hhc.2 h' hh'_pos hh'_lt
    rw [hd_h', hd_h] at hlt
    have hr_dpos := card_divisors_pos hr_pos
    nlinarith
  · push Not at hhas5
    obtain ⟨r, hr_eq, h2r, hr_pos⟩ := factor_out_prime hpos Nat.prime_two
    set a := h.factorization 2
    have hr_eq_one : r = 1 := by
      by_contra hr1
      have hr2 : 2 ≤ r := by omega
      let q := r.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqr : q ∣ r := Nat.minFac_dvd r
      have hqh : q ∣ h := dvd_trans hqr (hr_eq ▸ dvd_mul_left _ _)
      have hq2 : q ≠ 2 := by
        intro hq2
        rw [hq2] at hqr
        exact (Nat.prime_two.coprime_iff_not_dvd.mp h2r) hqr
      have hq3 : q ≠ 3 := by
        intro hq3
        rw [hq3] at hqh
        exact hndvd3 hqh
      have hq5 : 5 ≤ q := by
        have := hq.two_le
        have h4 : q ≠ 4 := fun h4 => by rw [h4] at hq; exact absurd hq (by decide)
        omega
      exact hhas5 q hq hq5 hqh
    rw [hr_eq_one, mul_one] at hr_eq
    have ha_ge6 : 6 ≤ a := by
      by_contra ha5
      have h2a : 2 ^ a ≤ 32 := by
        interval_cases a <;> decide
      rw [hr_eq] at h48
      omega
    have hd_h : h.divisors.card = a + 1 := by
      rw [hr_eq, card_divisors_prime_pow Nat.prime_two a]
    let h' := 3 * 2 ^ (a - 2)
    have hh'_pos : 0 < h' := by positivity
    have hh'_lt : h' < h := by
      have h2a : 2 ^ a = 4 * 2 ^ (a - 2) := by
        have : a = (a - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      have hpos_rest : 0 < 2 ^ (a - 2) := by positivity
      calc h' = 3 * 2 ^ (a - 2) := rfl
        _ < 4 * 2 ^ (a - 2) := Nat.mul_lt_mul_of_pos_right (by omega) hpos_rest
        _ = h := by rw [hr_eq, h2a]
    have h32 : Nat.Coprime 3 2 := by decide
    have hd_h' : h'.divisors.card = 2 * (a - 1) := by
      dsimp only [h']
      rw [card_divisors_mul_of_coprime (h32.pow_right (a - 2)),
        show (3 : ℕ).divisors.card = 2 by decide,
        card_divisors_prime_pow Nat.prime_two (a - 2)]
      have : a - 2 + 1 = a - 1 := by omega
      rw [this]
    have hlt := hhc.2 h' hh'_pos hh'_lt
    rw [hd_h', hd_h] at hlt
    omega

theorem OMA.solution : OMA.R_oeis_a272817_R1.H1 := by
  intro n hn
  have hhc : IsHighlyComposite (Nat.nth IsHighlyComposite (n - 1)) :=
    Nat.nth_mem_of_infinite infinite_isHighlyComposite (n - 1)
  have h48 : 48 ≤ Nat.nth IsHighlyComposite (n - 1) :=
    le_nth_isHighlyComposite_of_gt_seven hn
  have h4 : 4 ∣ Nat.nth IsHighlyComposite (n - 1) := four_dvd_of_hc hhc h48
  have h3 : 3 ∣ Nat.nth IsHighlyComposite (n - 1) := three_dvd_of_hc hhc h48
  exact ⟨hhc, h48, (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4 h3⟩

end OeisA272817H1

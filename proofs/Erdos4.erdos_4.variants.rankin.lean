import FormalConjectures.ErdosProblems.«4»

namespace OMA.E4
open Finset Filter Real

noncomputable section

def euler (N : ℕ) (s : ℝ) : ℝ := ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ s)⁻¹
def survivors (S P : Finset ℕ) (a : ℕ → ℕ) : Finset ℕ := S.filter fun i => ∀ p ∈ P, i % p ≠ a p
def scale (x : ℝ) : ℝ := x * log x ^ 2 * log (log (log x)) / log (log x) ^ 2
def η0 : ℝ := (1 + 360 * exp 12)⁻¹

lemma log4 : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num

lemma eulerSum (N : ℕ) {s : ℝ} (hs : s < 0) : HasSum (fun n : (N + 1).smoothNumbers => (n.val : ℝ) ^ s) (euler N s) :=
  (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := ⟨⟨fun n => (n : ℝ) ^ s, by simp⟩, fun a b => by simp [Nat.cast_mul, mul_rpow]⟩)
    (fun {p} hp => by change ‖(p : ℝ) ^ s‖ < 1; rw [norm_of_nonneg (by positivity)]; exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) hs) (N + 1)).2

lemma eulerSmooth {N : ℕ} {s : ℝ} (hs : s < 0) (S : Finset ℕ) (hS : ∀ n ∈ S, n ∈ (N + 1).smoothNumbers) :
    (∑ n ∈ S, (n : ℝ) ^ s) ≤ euler N s := by
  classical rw [← sum_subtype_of_mem _ hS]; exact sum_le_hasSum _ (fun _ _ => by positivity) (eulerSum N hs)

lemma eulerUpper {N : ℕ} {u t : ℝ} (hN : 2 ≤ N) (hu : 0 < u) (hNu : log N ≤ u) (ht : t ≤ 1 / 2) :
    euler N (t - 1) ≤ (1 + u) * exp (12 * exp (t * u)) := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpls : (∑ p ∈ N.primesLE, log p / p) ≤ 3 * log N := by
    have hf : N.factorial.primeFactors = N.primesLE := by
      ext p; simp only [Nat.mem_primeFactors, Nat.mem_primesLE]
      exact ⟨fun ⟨hp, hd, _⟩ => ⟨hp.dvd_factorial.1 hd, hp⟩, fun ⟨hpN, hp⟩ => ⟨hp, hp.dvd_factorial.2 hpN, N.factorial_ne_zero⟩⟩
    have hs : ∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) * log p ≤ log N.factorial := by
      rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, hf]
      gcongr with p hp
      obtain ⟨hpn, hpp⟩ := Nat.mem_primesLE.1 hp
      have hl : 1 ≤ p.log N := Nat.le_log_of_pow_le hpp.one_lt (by simpa using hpn)
      rw [Nat.factorization_factorial hpp (Nat.lt_succ_self (p.log N))]
      simpa using single_le_sum (f := fun i : ℕ => N / p ^ i) (fun _ _ => Nat.zero_le _) (mem_Ico.2 (show 1 ≤ 1 ∧ 1 < p.log N + 1 by omega))
    have hfact : log N.factorial ≤ (N : ℝ) * log N := (log_le_log (by positivity) (by exact_mod_cast N.factorial_le_pow)).trans_eq (log_pow ..)
    have htheta := Chebyshev.theta_le_log4_mul_x hN₀.le; rw [Chebyshev.theta_eq_sum_primesLE_log] at htheta
    have hlog4 : log 4 ≤ 2 * log N := by rw [log4]; gcongr; exact_mod_cast hN
    refine (mul_le_mul_iff_right₀ hN₀).1 (calc _ = ∑ p ∈ N.primesLE, (N : ℝ) * (log p / p) := mul_sum ..
      _ ≤ ∑ p ∈ N.primesLE, (((N / p : ℕ) : ℝ) * log p + log p) := sum_le_sum fun p _ => by
          have h : (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using (Nat.sub_one_lt_floor ((N : ℝ) / p)).le
          rw [div_eq_mul_inv] at h ⊢; nlinarith only [mul_le_mul_of_nonneg_right h (log_natCast_nonneg p)]
      _ ≤ _ := by rw [sum_add_distrib]; nlinarith only [hs, hfact, htheta, mul_le_mul_of_nonneg_right hlog4 hN₀.le])
  have hsum : (∑ p ∈ N.primesLE, log p / p) ≤ 3 * u := hpls.trans (by linarith)
  have hrs : -u⁻¹ - 1 < -1 := by linarith [inv_pos.2 hu]
  have hpos : ∀ p ∈ N.primesLE, (2 : ℝ) ≤ p := fun _ hp => by exact_mod_cast Nat.two_le_of_mem_primesLE hp
  have hzeta : euler N (-u⁻¹ - 1) ≤ 1 + u := by
    have hsumm := summable_nat_rpow.2 hrs
    have hsum' := Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ (-u⁻¹ - 1)) (N + 1).smoothNumbers (fun _ => by positivity) hsumm
    rw [(eulerSum N (by linarith)).tsum_eq, hsumm.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 hsumm).tsum_eq_zero_add] at hsum'
    simp only [Nat.cast_zero, zero_rpow (by linarith : -u⁻¹ - 1 ≠ 0), zero_add, Nat.cast_one, one_rpow] at hsum'
    have htail := AntitoneOn.tsum_comp_add_le_integral 1 (f := fun x : ℝ => x ^ (-u⁻¹ - 1))
      (fun _ ha _ _ hab => rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (by simpa using ha)) hab (by linarith))
      (integrableOn_Ioi_rpow_of_lt hrs (by norm_num)) (fun _ hx => rpow_nonneg (zero_le_one.trans (by simpa using (Set.mem_Ioi.1 hx).le)) _)
    rw [integral_Ioi_rpow_of_lt hrs (by norm_num), Nat.cast_one, one_rpow,
      show -1 / (-u⁻¹ - 1 + 1) = u by rw [show -u⁻¹ - 1 + 1 = -u⁻¹ by ring, div_neg, neg_div, neg_neg, one_div, inv_inv]] at htail
    exact hsum'.trans (add_le_add le_rfl htail)
  have hfc : ∀ {p : ℝ}, 2 ≤ p → log p ≤ u → (1 - p ^ (t - 1))⁻¹ ≤ (1 - p ^ (-u⁻¹ - 1))⁻¹ * exp ((log p / p) * (4 * exp (t * u) / u)) := fun {p} hp hpu => by
    have hp₀ : 0 < p := by linarith
    have hp₁ : 1 < p := by linarith
    let a := p ^ (t - 1); let b := p ^ (-u⁻¹ - 1); let q := log p / u; let d := q * exp (t * u) / p
    have ha : 1 / 4 ≤ 1 - a := by
      have h := (rpow_le_rpow_of_exponent_le hp₁.le (by linarith : t - 1 ≤ -(1 / 2 : ℝ))).trans (rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hp (by norm_num))
      rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← sqrt_eq_rpow] at h
      have h' := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) (by rw [le_sqrt] <;> norm_num : 4 / 3 ≤ √(2 : ℝ))
      norm_num at h'; change a ≤ (√2)⁻¹ at h; linarith
    have hb : 0 < 1 - b := sub_pos.2 (rpow_lt_one_of_one_lt_of_neg hp₁ (by linarith [inv_pos.2 hu]))
    have hd : 0 ≤ d := by dsimp [d, q]; exact div_nonneg (mul_nonneg (div_nonneg (log_pos hp₁).le hu.le) (exp_pos _).le) hp₀.le
    have hab : a - b ≤ d := by
      have hq : 0 ≤ q := div_nonneg (log_pos hp₁).le hu.le
      have hq₁ : q ≤ 1 := (div_le_one hu).2 hpu
      have h := convexOn_exp.2 (Set.mem_univ (t * u)) (Set.mem_univ (0 : ℝ)) hq (sub_nonneg.2 hq₁) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
      rw [show q * (t * u) = log p * t by dsimp [q]; field_simp] at h
      have h' : -q + 1 ≤ exp (log p * -u⁻¹) := by simpa [show log p * -u⁻¹ = -q by simp [q, div_eq_mul_inv]] using add_one_le_exp (-q)
      change p ^ (t - 1) - p ^ (-u⁻¹ - 1) ≤ q * exp (t * u) / p
      rw [rpow_sub_one hp₀.ne', rpow_sub_one hp₀.ne', rpow_def_of_pos hp₀ t, rpow_def_of_pos hp₀ (-u⁻¹), ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith only [h, h']) hp₀.le
    change (1 - a)⁻¹ ≤ (1 - b)⁻¹ * _
    have hden : (0 : ℝ) < 1 / 4 := by norm_num
    rw [← div_eq_inv_mul, le_div_iff₀ hb, show log p / p * (4 * exp (t * u) / u) = d / (1 / 4) by dsimp [d, q]; ring]
    calc _ = (a - b) / (1 - a) + 1 := by field_simp [(hden.trans_le ha).ne']; ring
      _ ≤ d / (1 / 4) + 1 := add_le_add ((div_le_div_of_nonneg_right hab (hden.trans_le ha).le).trans (div_le_div_of_nonneg_left hd hden ha)) le_rfl
      _ ≤ _ := add_one_le_exp _
  calc _ ≤ ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-u⁻¹ - 1))⁻¹ * exp ((log p / p) * (4 * exp (t * u) / u)) :=
        prod_le_prod (fun p hp => inv_nonneg.2 (sub_pos.2 (rpow_lt_one_of_one_lt_of_neg (by linarith [hpos p hp]) (by linarith))).le)
          fun p hp => hfc (hpos p hp) ((log_le_log (by linarith [hpos p hp]) (by exact_mod_cast Nat.le_of_mem_primesLE hp)).trans hNu)
    _ = euler N (-u⁻¹ - 1) * exp ((∑ p ∈ N.primesLE, log p / p) * (4 * exp (t * u) / u)) := by rw [euler, prod_mul_distrib, ← exp_sum, ← sum_mul]
    _ ≤ _ := mul_le_mul hzeta (exp_le_exp.2 ((mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by field_simp [hu.ne']; ring))) (exp_pos _).le (by positivity)

lemma greedy (S P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    ∃ a, ((survivors S P a).card : ℝ) ≤ (S.card : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [survivors]⟩
  | @insert p P hp ih =>
    have hp₀ := hP p (mem_insert_self ..)
    obtain ⟨a, ha⟩ := ih fun q hq => hP q (mem_insert_of_mem hq)
    let T := survivors S P a
    have hsum : (∑ r ∈ range p, ((T.filter (· % p = r)).card : ℝ)) = T.card := by
      exact_mod_cast (card_eq_sum_card_fiberwise (f := (· % p)) (s := T) fun n _ => mem_range.2 (Nat.mod_lt n hp₀)).symm
    obtain ⟨r, _, hr⟩ : ∃ r ∈ range p, (T.card : ℝ) / p ≤ ((T.filter (· % p = r)).card : ℝ) :=
      exists_le_of_sum_le (nonempty_range_iff.2 hp₀.ne') (by simp only [hsum, sum_const, card_range, nsmul_eq_mul]; field_simp; rfl)
    have hsplit : ((T.filter (· % p = r)).card : ℝ) + ((T.filter (· % p ≠ r)).card : ℝ) = T.card := by
      exact_mod_cast T.card_filter_add_card_filter_not (· % p = r)
    have hstep : ((T.filter (· % p ≠ r)).card : ℝ) ≤ T.card * (1 - (p : ℝ)⁻¹) := by rw [div_eq_mul_inv] at hr; linarith only [hr, hsplit]
    have hT : survivors S (insert p P) (Function.update a p r) = T.filter (· % p ≠ r) := by
      ext n; simp +contextual only [survivors, mem_filter, mem_insert, forall_eq_or_imp, Function.update_self, T,
        fun q (hq : q ∈ P) => Function.update_of_ne (ne_of_mem_of_not_mem hq hp) r a]; tauto
    refine ⟨Function.update a p r, ?_⟩; rw [hT, prod_insert hp]
    exact (hstep.trans (mul_le_mul_of_nonneg_right ha (sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast hp₀))))).trans_eq (by ring)

lemma sieve : ∀ᶠ x : ℝ in atTop, ∃ a, ((survivors (Icc 1 ⌊η0 * scale x⌋₊) ⌊x⌋₊.primesLE a).card : ℝ) ≤ x := by
  classical
  have hη : 0 < η0 := by unfold η0; positivity
  have hη₁ : η0 ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hηK : η0 * (360 * exp 12) ≤ 1 := by unfold η0; rw [inv_mul_eq_div, div_le_one (by positivity)]; linarith
  obtain ⟨b, hb⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hll := tendsto_log_atTop.comp tendsto_log_atTop
  have hsmall : ∀ᶠ x : ℝ in atTop, 30 * log (log x) ^ 2 ≤ log x := by
    filter_upwards [((tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_log_atTop).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 30),
      tendsto_log_atTop.eventually_gt_atTop 0] with x h hx
    change log (log x) ^ 2 / (1 * log x + 0) ≤ 1 / 30 at h; rw [one_mul, add_zero, div_le_iff₀ hx] at h; linarith
  filter_upwards [eventually_ge_atTop (max 2 b), tendsto_log_atTop.eventually_ge_atTop (max 2 η0⁻¹),
    hll.eventually_ge_atTop 2, (tendsto_log_atTop.comp hll).eventually_ge_atTop 1, hsmall] with x hx hl hB hT hsmall
  let L := log x; let B := log L; let T := log B
  change 2 ≤ B at hB; change 1 ≤ T at hT; change 30 * B ^ 2 ≤ L at hsmall
  have hx₂ : 2 ≤ x := (le_max_left ..).trans hx; have hL : 2 ≤ L := (le_max_left ..).trans hl
  have hηL : 1 ≤ η0 * L := (inv_le_iff_one_le_mul₀' hη).1 ((le_max_right ..).trans hl)
  have hx₀ : 0 < x := by linarith
  have hL₀ : 0 < L := by linarith
  have hB₀ : 0 < B := by linarith
  have hT₀ : 0 < T := by linarith
  have hTB : T ≤ B := by linarith [log_le_sub_one_of_pos hB₀]
  let z := L * T / (15 * B); let t := 15 * B / L
  have hz₁ : 2 * B ≤ z := (le_div_iff₀ (by positivity)).2 (calc 2 * B * (15 * B) = 30 * B ^ 2 := by ring
    _ ≤ L := hsmall
    _ ≤ L * T := le_mul_of_one_le_right hL₀.le hT)
  have hz₀ : 0 < z := by linarith
  have hzL : z ≤ L := (div_le_iff₀ (by positivity)).2 (by gcongr; linarith)
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht : t ≤ 1 / 2 := (div_le_iff₀ hL₀).2 (by nlinarith only [hsmall, mul_nonneg hB₀.le (by linarith : 0 ≤ B - 1)])
  have htz : t * z = T := by dsimp [t, z]; field_simp
  let W := ⌊L ^ 2⌋₊; let Z := ⌊exp z⌋₊; let X := ⌊x⌋₊
  have hW : 2 ≤ W := Nat.le_floor (by simpa using hL.trans (le_self_pow₀ (by linarith : 1 ≤ L) (by decide : 2 ≠ 0)))
  have hWZ : W ≤ Z := Nat.floor_mono (calc L ^ 2 = exp ((2 : ℕ) * B) := by rw [exp_nat_mul, exp_log hL₀]
    _ ≤ exp z := exp_le_exp.2 (by simpa using hz₁))
  have hZX : Z ≤ X := Nat.floor_mono ((exp_le_exp.2 hzL).trans_eq (exp_log hx₀))
  have hW₀ : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  have hZ₀ : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have hlogW : 1 + log W ≤ 3 * B := by
    have h := log_le_log hW₀ (Nat.floor_le (by positivity : 0 ≤ L ^ 2)); change log W ≤ log (L ^ 2) at h; rw [log_pow] at h; push_cast at h; linarith
  have hlogZ₁ : z / 2 ≤ log Z := by
    have hf : exp z / 2 ≤ (Z : ℝ) := by linarith [add_one_le_exp z, Nat.lt_floor_add_one (exp z)]
    have hl := log_le_log (by positivity) hf; rw [log_div (exp_pos z).ne' (by norm_num), log_exp] at hl; linarith [log_two_lt_d9]
  have hlogZ₂ : log Z ≤ z := (log_le_log hZ₀ (Nat.floor_le (exp_pos z).le)).trans_eq (log_exp z)
  let R := η0 * scale x; let H := ⌊R⌋₊
  have hR : x ≤ R := by
    change x ≤ η0 * (x * L ^ 2 * T / B ^ 2); rw [← mul_div_assoc]; apply (le_div_iff₀ (by positivity)).2
    have hBsq : B ^ 2 ≤ L := by nlinarith only [hsmall, sq_nonneg B]
    calc _ ≤ (x * L) * (η0 * L) * T := by grw [hBsq, ← hηL, ← hT]; simp
      _ = _ := by ring
  have hR₀ := hx₀.trans_le hR; have hHR : (H : ℝ) ≤ R := Nat.floor_le hR₀.le
  have hR' : R ≤ x * L ^ 2 := by
    change η0 * (x * L ^ 2 * T / B ^ 2) ≤ x * L ^ 2; rw [mul_div_assoc]
    grw [hη₁, (div_le_one (by positivity : 0 < B ^ 2)).2 (hTB.trans (le_self_pow₀ (by linarith : 1 ≤ B) (by decide : 2 ≠ 0)))]; simp
  have hHW : H < (X + 1) * (W + 1) := by
    exact_mod_cast (hHR.trans hR').trans_lt (mul_lt_mul_of_pos_of_nonneg' (Nat.lt_floor_add_one x) (Nat.lt_floor_add_one (L ^ 2)).le (by positivity) (by positivity))
  let P := Z.primesLE \ W.primesLE; let S := survivors (Icc 1 H) (X.primesLE \ P) (fun _ => 0)
  let Q := (Icc 1 H).filter (· ∈ (Z + 1).smoothNumbers)
  have hsub : S ⊆ H.primesLE ∪ Q := fun n hn => by
    obtain ⟨hnI, hh⟩ := mem_filter.1 hn; obtain ⟨hn₁, hnH⟩ := mem_Icc.1 hnI
    by_cases hnp : n.Prime; · exact mem_union_left _ (Nat.mem_primesLE.2 ⟨hnH, hnp⟩)
    refine mem_union_right _ (mem_filter.2 ⟨hnI, Nat.mem_smoothNumbers.2 ⟨by omega, fun p hpf => ?_⟩⟩)
    obtain ⟨hp, hpn⟩ := (Nat.mem_primeFactorsList (by omega)).1 hpf
    by_contra! hpZ
    have hpX : X < p := by_contra fun h => hh p (by simp [P, Nat.mem_primesLE, hp, show p ≤ X by omega, show ¬ p ≤ Z by omega]) (Nat.mod_eq_zero_of_dvd hpn)
    obtain ⟨k, rfl⟩ := hpn
    have hk : k ≠ 1 := by rintro rfl; simp [hp] at hnp
    have hk₀ : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hn₁
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk
    have hqW : W < q := by_contra fun h => hh q (by simp [P, Nat.mem_primesLE, hq, show q ≤ W by omega, (show q ≤ W by omega).trans (hWZ.trans hZX)])
      (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hqk p))
    exact (not_lt_of_ge hnH) (hHW.trans_le (Nat.mul_le_mul hpX (hqW.trans_le (Nat.le_of_dvd hk₀ hqk))))
  have hpcount := hb R (((le_max_right ..).trans hx).trans hR); rw [← Nat.primesLE_card_eq_primeCounting] at hpcount
  have hpc : (H.primesLE.card : ℝ) ≤ 3 * R / L := hpcount.trans (by gcongr; rw [log4]; linarith [log_two_lt_d9]; exact log_le_log hx₀ hR)
  have hE : euler Z (t - 1) ≤ exp (14 * B) := by
    have h := eulerUpper (hW.trans hWZ) hz₀ hlogZ₂ ht; rw [htz, exp_log hB₀] at h
    calc _ ≤ (1 + z) * exp (12 * B) := h
      _ ≤ L ^ 2 * exp (12 * B) := by gcongr; nlinarith
      _ = _ := by rw [show 14 * B = 2 * B + 12 * B by ring, exp_add]; congr 1; simpa [show exp B = L from exp_log hL₀] using (exp_nat_mul B 2).symm
  have hpow : R ^ (1 - t) ≤ R * exp (-15 * B) := by
    rw [sub_eq_add_neg, rpow_add hR₀, rpow_one]; gcongr
    exact (rpow_le_rpow_of_nonpos hx₀ hR (neg_nonpos.2 ht₀)).trans_eq (by rw [rpow_def_of_pos hx₀]; congr 1; change L * -(15 * B / L) = _; field_simp [hL₀.ne'])
  have hqc : (Q.card : ℝ) ≤ R / L := by
    have hsm : (Q.card : ℝ) ≤ R ^ (1 - t) * euler Z (t - 1) :=
      calc (Q.card : ℝ) = ∑ _ ∈ Q, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ Q, R ^ (1 - t) * (n : ℝ) ^ (t - 1) := sum_le_sum fun n hn => by
            obtain ⟨hn₁, hnH⟩ := mem_Icc.1 (filter_subset _ _ hn)
            have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            rw [show t - 1 = -(1 - t) by ring, rpow_neg hn₀.le, ← div_eq_mul_inv]
            exact (one_le_div (rpow_pos_of_pos hn₀ _)).2 (rpow_le_rpow hn₀.le ((Nat.cast_le.2 hnH).trans hHR) (by linarith))
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (eulerSmooth (by linarith) Q fun n hn => (mem_filter.1 hn).2) (rpow_nonneg hR₀.le _)
    calc _ ≤ (R * exp (-15 * B)) * exp (14 * B) := hsm.trans (mul_le_mul hpow hE (prod_pos fun p hp => inv_pos.2 (sub_pos.2 (rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp) (by linarith)))).le (by positivity))
      _ = _ := by rw [mul_assoc, ← exp_add, show -15 * B + 14 * B = -B by ring, exp_neg, exp_log hL₀, div_eq_mul_inv]
  have hSc : (S.card : ℝ) ≤ 4 * R / L := by
    have he : (S.card : ℝ) ≤ (H.primesLE.card : ℝ) + Q.card := by exact_mod_cast (card_le_card hsub).trans (card_union_le ..)
    exact (he.trans (add_le_add hpc hqc)).trans_eq (by ring)
  have hP : P ⊆ X.primesLE := fun p hp => Nat.primesLE_mono hZX (mem_sdiff.1 hp).1
  obtain ⟨a, ha⟩ := greedy S P fun p hp => (Nat.prime_of_mem_primesLE (hP hp)).pos
  let r (p : ℕ) := if p ∈ P then a p else 0
  have hsurv : survivors (Icc 1 H) X.primesLE r ⊆ survivors S P a := fun n hn => by
    obtain ⟨hn, h⟩ := mem_filter.1 hn
    exact mem_filter.2 ⟨mem_filter.2 ⟨hn, fun p hp => by obtain ⟨hp, hp'⟩ := mem_sdiff.1 hp; simpa [r, hp'] using h p hp⟩,
      fun p hp => by simpa [r, hp] using h p (hP hp)⟩
  have hprod : (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) ≤ 6 * exp 12 * B / z := by
    have hf : ∀ p ∈ P, 0 < 1 - (p : ℝ)⁻¹ := fun p hp => sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE (mem_sdiff.1 hp).1))
    have heZ : log Z ≤ euler Z (-1) := by
      have h := eulerSmooth (N := Z) (by norm_num : (-1 : ℝ) < 0) (Icc 1 Z) fun n hn => Nat.mem_smoothNumbers_of_lt (by have := mem_Icc.1 hn; omega) (by have := mem_Icc.1 hn; omega)
      have hlog := log_le_harmonic_floor (Z : ℝ) (Nat.cast_nonneg _); rw [Nat.floor_natCast, harmonic_eq_sum_Icc] at hlog
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hlog; simp only [rpow_neg_one] at h; exact hlog.trans h
    have hgp : (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) ≤ exp 12 * (1 + log W) / log Z := (le_div_iff₀ (log_pos (by exact_mod_cast (by omega : 1 < Z)))).2 (
      calc _ ≤ (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) * euler Z (-1) := mul_le_mul_of_nonneg_left heZ (prod_pos hf).le
        _ = euler W (-1) := by
            simp only [euler, rpow_neg_one, prod_inv_distrib]
            rw [← prod_sdiff (Nat.primesLE_mono hWZ) (f := fun p : ℕ => 1 - (p : ℝ)⁻¹), mul_inv_rev, ← mul_assoc, mul_right_comm, mul_inv_cancel₀ (prod_pos hf).ne', one_mul]
        _ ≤ _ := by simpa [mul_comm] using eulerUpper hW (log_pos (by exact_mod_cast (by omega : 1 < W))) le_rfl (t := 0) (by norm_num))
    exact hgp.trans (by calc _ ≤ exp 12 * (3 * B) / (z / 2) := by gcongr
      _ = _ := by ring)
  refine ⟨r, ?_⟩
  calc _ ≤ (S.card : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := (Nat.cast_le.2 (card_le_card hsurv)).trans ha
    _ ≤ (4 * R / L) * (6 * exp 12 * B / z) := mul_le_mul hSc hprod (prod_nonneg fun p hp => sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_lt_of_mem_primesLE (hP hp)).le))) (by positivity)
    _ = η0 * (360 * exp 12) * x := by change (4 * (η0 * (x * L ^ 2 * T / B ^ 2)) / L) * (6 * exp 12 * B / (L * T / (15 * B))) = _; field_simp [hL₀.ne', hB₀.ne', hT₀.ne']; ring
    _ ≤ x := mul_le_of_le_one_left hx₀.le hηK

lemma largeGaps : ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, x ≤ n ∧
    η0 / 256 * log (log n) * log (log (log (log n))) / log (log (log n)) ^ 2 * log n <
      (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n := by
  classical
  have hll := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [sieve, eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop 2,
    hll.eventually_ge_atTop 2, (tendsto_log_atTop.comp hll).eventually_ge_atTop 1,
    isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 64)] with x ⟨a, ha⟩ hx hl hb ht hsmall
  let L := log x; let B := log L; let T := log B
  change 2 ≤ B at hb; change 1 ≤ T at ht
  have hx₀ : 0 < x := by linarith
  have hL₀ : 0 < L := by linarith
  have hB₀ : 0 < B := by linarith
  let y := ⌈16 * x * L⌉₊
  have hy₁ : 16 * x * L ≤ (y : ℝ) := Nat.le_ceil _
  have hxL : 2 * x ≤ x * L := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hl hx₀.le
  have hy₂ : 2 * (y : ℝ) + 3 ≤ 64 * x * L := by nlinarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * x * L), hx, hxL]
  have hxy : x ≤ (y : ℝ) := by nlinarith only [hy₁, hx₀, hxL]
  have hsmall' : L ≤ 1 / 64 * x := by simpa [abs_of_nonneg (show 0 ≤ log x from hL₀.le), norm_of_nonneg hx₀.le] using hsmall
  have hlogSq : ∀ {a : ℝ}, 0 < a → a ≤ 64 * x * L → log a ≤ 2 * L := fun ha' hu =>
    (log_le_log ha' (hu.trans (by nlinarith only [mul_le_mul_of_nonneg_left hsmall' hx₀.le] : 64 * x * L ≤ x ^ 2))).trans_eq (by simp [log_pow, L])
  have hyℓ : log y ≤ 2 * L := hlogSq (hx₀.trans_le hxy) (by linarith only [hy₂, Nat.cast_nonneg (α := ℝ) y])
  have hyπ : 2 * x ≤ (y.primeCounting : ℝ) := by
    have hy₀ : (0 : ℝ) < y := hx₀.trans_le hxy
    have hπ := (div_le_iff₀ (log_pos (by linarith : 1 < (y : ℝ)))).1 (Chebyshev.pi_ge y)
    have hlog := log_le_log (by positivity : 0 < (y : ℝ) + 1) (by linarith : (y : ℝ) + 1 ≤ 2 * y)
    rw [log_mul (by norm_num) hy₀.ne'] at hlog
    refine (mul_le_mul_iff_right₀ hL₀).1 ?_
    nlinarith only [hy₁, hπ, hlog, log_two_lt_d9, hyℓ, hl, mul_le_mul_of_nonneg_right hx hL₀.le,
      mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : 1 / 2 ≤ log 2) hy₀.le,
      mul_le_mul_of_nonneg_left hyℓ (Nat.cast_nonneg (α := ℝ) y.primeCounting)]
  let X := ⌊x⌋₊; let H := ⌊η0 * scale x⌋₊
  have hXy : X ≤ y := by exact_mod_cast (Nat.floor_le hx₀.le).trans hxy
  have hX : (X.primesLE.card : ℝ) ≤ x := (Nat.cast_le.2 (by rw [Nat.primesLE_eq_filter_Icc_one]; simpa using card_filter_le (s := Icc 1 X) (p := Nat.Prime))).trans (Nat.floor_le hx₀.le)
  have hcard : (survivors (Icc 1 H) X.primesLE a).card ≤ (y.primesLE \ X.primesLE).card := (Nat.cast_le (α := ℝ)).1 (by
    have hc := card_le_card_sdiff_add_card (s := y.primesLE) (t := X.primesLE); rw [Nat.primesLE_card_eq_primeCounting] at hc
    have hc' := (Nat.cast_le (α := ℝ)).2 hc; push_cast at hc'; linarith only [ha, hX, hc', hyπ])
  have ⟨r, hr⟩ : ∃ r : ℕ, ∀ i ∈ Icc 1 H, ∃ p ∈ y.primesLE, p ∣ r + i := by
    let S := survivors (Icc 1 H) X.primesLE a
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := S) (s := y.primesLE \ X.primesLE) (by simpa [S] using hcard)
    have hem (s : S) := mem_sdiff.1 (he ⟨s, rfl⟩)
    let b (p : ℕ) := if h : ∃ s : S, e s = p then h.choose.val else a p
    let r := Nat.chineseRemainderOfFinset (fun p => p - b p % p) id y.primesLE (fun _ hp => (Nat.prime_of_mem_primesLE hp).ne_zero)
      (fun _ hp _ hq hpq => (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).2 hpq)
    refine ⟨r.val, fun i hi => ?_⟩
    have ⟨p, hp, hmod⟩ : ∃ p ∈ y.primesLE, i % p = b p % p := by
      by_cases hs : i ∈ S
      · let s : S := ⟨i, hs⟩; have h : ∃ u : S, e u = e s := ⟨s, rfl⟩
        refine ⟨e s, (hem s).1, ?_⟩; simp only [b, dif_pos h, e.injective h.choose_spec]; rfl
      · obtain ⟨p, hp, hi⟩ : ∃ p ∈ X.primesLE, i % p = a p := by simpa [S, survivors, hi] using hs
        refine ⟨p, Nat.primesLE_mono hXy hp, ?_⟩
        rw [show b p = a p from dif_neg fun ⟨s, hs'⟩ => (hem s).2 (hs' ▸ hp), ← hi, Nat.mod_mod]
    refine ⟨p, hp, ((r.property p hp).add_right i |>.dvd_iff (dvd_refl p)).2 ?_⟩
    rw [(((show i ≡ b p % p [MOD p] by simpa [Nat.ModEq] using hmod).add_left (p - b p % p)).dvd_iff (dvd_refl p)),
      Nat.sub_add_cancel (Nat.mod_lt _ (Nat.prime_of_mem_primesLE hp).pos).le]
  let N := 4 ^ (y + 1); let P := primorial y; let p := Nat.nth Nat.Prime N; let m := r % P + P * (p / P + 1)
  have hP : 0 < P := primorial_pos y
  have hPN : 2 * P ≤ N := by dsimp [P, N]; rw [pow_succ]; have := primorial_le_four_pow y; omega
  have hdist : p ≤ m ∧ m < p + 2 * P := by
    have := Nat.div_add_mod p P; have := Nat.mod_lt p hP; have := Nat.mod_lt r hP
    dsimp only [m]; rw [mul_add, mul_one]; exact ⟨by omega, by omega⟩
  have hmhi : m < Nat.nth Nat.Prime (2 * N) := by
    have hspread : N + p ≤ Nat.nth Nat.Prime (N + N) := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat N N
    rw [two_mul]; omega
  let k := Nat.primeCounting m; let n := k - 1
  have hk : N + 1 ≤ k := (Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime N).ge.trans (Nat.monotone_primeCounting hdist.1)
  have hn : n + 1 = k := by dsimp [n]; omega
  have hnext : m + H + 1 ≤ Nat.nth Nat.Prime k := by
    have h : m + 1 ≤ Nat.nth Nat.Prime k := Nat.le_nth_count Nat.infinite_setOfPred_prime (m + 1)
    by_contra! hc
    let i := Nat.nth Nat.Prime k - m
    have he : m + i = Nat.nth Nat.Prime k := by dsimp [i]; omega
    obtain ⟨q, hq, hd⟩ := hr i (mem_Icc.2 ⟨by omega, by omega⟩)
    have hqP : q ∣ P := by simpa [P, primorial_eq_prod_primesLE] using dvd_prod_of_mem id hq
    have hd' := ((((show m ≡ r [MOD P] by simp [Nat.ModEq, m]).add_right i).dvd_iff hqP).2 hd)
    have heq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primesLE hq) (he.symm ▸ Nat.prime_nth_prime k)).1 hd'
    have hyN : y ≤ N := (Nat.le_succ y).trans (Nat.lt_pow_self (by decide : 1 < 4)).le
    have := Nat.le_of_mem_primesLE hq; have := Nat.add_two_le_nth_prime N; omega
  have hprev : Nat.nth Nat.Prime n ≤ m := by
    have := Nat.nth_lt_of_lt_count (p := Nat.Prime) (show n < Nat.count Nat.Prime (m + 1) from lt_of_lt_of_eq (Nat.lt_succ_self n) hn); omega
  have hupper : k ≤ 2 * N := Nat.le_nth_of_count_le (Nat.succ_le_of_lt hmhi)
  have hgap : (H : ℝ) + 1 ≤ (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n := by
    rw [hn]; have : (m : ℝ) + H + 1 ≤ Nat.nth Nat.Prime k := by exact_mod_cast hnext
    have : (Nat.nth Nat.Prime n : ℝ) ≤ m := by exact_mod_cast hprev
    linarith
  have hlo : (4 : ℝ) ^ (y + 1) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  have hhi : (n : ℝ) ≤ 2 * 4 ^ (y + 1) := by exact_mod_cast (by omega : n ≤ 2 * N)
  have hloglo := log_le_log (by positivity) hlo; rw [log_pow] at hloglo; push_cast at hloglo
  have hloghi := log_le_log ((by positivity : 0 < (4 : ℝ) ^ (y + 1)).trans_le hlo) hhi
  rw [log_mul (by norm_num) (by positivity), log_pow] at hloghi; push_cast at hloghi
  have h4 : 1 ≤ log 4 := by rw [log4]; linarith [log_two_gt_d9]
  have h4' : log 4 ≤ 2 := by rw [log4]; linarith [log_two_lt_d9]
  let A := log (n : ℝ)
  have hiny : (y : ℝ) ≤ A := by nlinarith only [hloglo, mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (y : ℝ) + 1)]
  have hina : A ≤ 2 * y + 3 := by nlinarith only [hloghi, log_two_lt_d9, mul_le_mul_of_nonneg_left h4' (by positivity : 0 ≤ (y : ℝ) + 1)]
  have hxA : x ≤ A := hxy.trans hiny; have hA := hina.trans hy₂
  have hlogA : L ≤ log A := log_le_log hx₀ hxA
  have hlogA' := hlogSq (hx₀.trans_le hxA) hA; have hlogA₀ : 0 < log A := hL₀.trans_le hlogA
  have hloglogA : B ≤ log (log A) := log_le_log hL₀ hlogA
  have hloglogA' : log (log A) ≤ 2 * B := by have h := log_le_log hlogA₀ hlogA'; rw [log_mul (by norm_num) hL₀.ne'] at h; linarith only [h, hb, log_two_lt_d9]
  have hlog3A : log (log (log A)) ≤ 2 * T := by have h := log_le_log (hB₀.trans_le hloglogA) hloglogA'; rw [log_mul (by norm_num) hB₀.ne'] at h; linarith only [h, ht, log_two_lt_d9]
  have hlog3A₀ : 0 ≤ log (log (log A)) := (by linarith : 0 ≤ T).trans (log_le_log hB₀ hloglogA)
  have hηpos : 0 < η0 := by unfold η0; positivity
  have hscale : η0 / 256 * log A * log (log (log A)) / log (log A) ^ 2 * A ≤ η0 * scale x :=
    (by gcongr : _ ≤ η0 / 256 * (2 * L) * (2 * T) / B ^ 2 * (64 * x * L)).trans_eq (by change _ = η0 * (x * L ^ 2 * T / B ^ 2); ring)
  exact ⟨n, hxA.trans (log_le_self (Nat.cast_nonneg _)), hscale.trans_lt ((Nat.lt_floor_add_one _).trans_le hgap)⟩

end
end OMA.E4

open Filter OMA.E4 in
theorem OMA.solution : type_of% @Erdos4.erdos_4.variants.rankin := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 largeGaps
  refine ⟨η0 / 256, div_pos (by unfold η0; positivity) (by norm_num), Set.infinite_of_forall_exists_gt fun k => ?_⟩
  obtain ⟨n, hn, hgap⟩ := hb (max b (k + 1)) (le_max_left ..)
  exact ⟨n, hgap, by exact_mod_cast ((by linarith : (k : ℝ) < k + 1).trans_le ((le_max_right ..).trans hn))⟩

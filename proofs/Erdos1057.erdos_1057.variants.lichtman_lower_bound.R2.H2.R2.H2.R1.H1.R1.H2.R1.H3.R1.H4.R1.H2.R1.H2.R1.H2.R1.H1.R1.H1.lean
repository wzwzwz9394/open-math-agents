import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1


private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def modulus (u : Quad) : ℕ := u.1 * u.2.1 * u.2.2.1 * u.2.2.2

private noncomputable def smoothSlice (x a b α : ℝ) : Finset ℕ :=
  let z₀ := ⌊x ^ ((1 : ℝ) / log (log x) ^ 3)⌋₊
  let y₁ := ⌊x ^ ((1 : ℝ) / (4 * log (log x)))⌋₊
  (Ioc ⌊a * x ^ α⌋₊ ⌊b * x ^ α⌋₊).filter
    (fun n => (∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p) < y₁)

private noncomputable def moduli (x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ) (rough : Bool) : Finset Quad :=
  let I := smoothSlice x
  let Im0 := I m₁ m₂ (293 / 625)
  let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
  I r₁ r₂ (1249 / 40000) ×ˢ (I s₁ s₂ (1247 / 80000) ×ˢ (I t₁ t₂ (1247 / 80000) ×ˢ Im))

private def largeFactor (u : Quad) : ℕ := u.2.2.2

private noncomputable def hitCount (box : Finset Quad) (n m : ℕ) : ℕ :=
  (box.filter fun u => n ≡ 1 [MOD modulus u] ∧ largeFactor u = m).card

private noncomputable def gapLimit (A : ℕ) (x : ℝ) (N' : ℕ) : ℕ :=
  ⌊(N' : ℝ) / (x ^ (293 / 625 : ℝ) * log x ^ (65535 + 2 * A + 8))⌋₊

private def closePair (L m b c : ℕ) : Prop :=
  b ≠ c ∧ b ≡ c [MOD m] ∧ Nat.dist b c ≤ m * L

private noncomputable def weightedHit (box : Finset Quad) (β : ℕ → ℝ) (a m b : ℕ) : ℝ :=
  β b * (hitCount box (a * b) m : ℝ)

private noncomputable def pairMoment (P : ℕ → ℕ → ℕ → Prop)
    (box : Finset Quad) (K J : Finset ℕ) (β : ℕ → ℝ) : ℝ :=
  let G := box.image largeFactor
  (K.card : ℝ) * ((G.card : ℝ) *
    ∑ a ∈ K, ∑ m ∈ G, ∑ b ∈ J, ∑ c ∈ J,
      if P m b c then weightedHit box β a m b * weightedHit box β a m c else 0)

private def tau : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 0 else 1
  | k + 1, n => ∑ d ∈ n.divisors, tau k d

private lemma tau_zero_right (k : ℕ) : tau k 0 = 0 := by
  cases k with
  | zero => simp [tau]
  | succ k => simp [tau]

private lemma tau_one_eq_card_divisors (n : ℕ) : tau 1 n = n.divisors.card := by
  simp only [tau]
  by_cases hn : n = 0
  · simp [hn]
  · have : ∀ d ∈ n.divisors, (if d = 0 then 0 else 1) = 1 := by
      intro d hd
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hn))
      simp [hd0]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]

private lemma tau_mul_le (k a b : ℕ) : tau k (a * b) ≤ tau k a * tau k b := by
  induction k generalizing a b with
  | zero =>
    simp only [tau]
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp [ha, hb]
  | succ k ih =>
    simp only [tau]
    have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      obtain ⟨hdab, hab0⟩ := hd
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hdab
      exact Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd₁, ha0⟩, Nat.mem_divisors.mpr ⟨hd₂, hb0⟩⟩, rfl⟩
    calc ∑ d ∈ (a * b).divisors, tau k d
        ≤ ∑ d ∈ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2), tau k d :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, tau k (p.1 * p.2) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, tau k p.1 * tau k p.2 :=
          Finset.sum_le_sum (fun p _ => ih p.1 p.2)
      _ = (∑ x ∈ a.divisors, tau k x) * (∑ y ∈ b.divisors, tau k y) := by
          rw [Finset.sum_product, Finset.sum_mul]
          congr 1; ext x; rw [Finset.mul_sum]

private lemma tau_conv (A B n : ℕ) :
    ∑ d ∈ n.divisors, tau A d * tau B (n / d) = tau (A + B + 1) n := by
  induction B generalizing n with
  | zero =>
    simp only [tau]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
      ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)),
       Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd⟩
    simp [hnd0]
  | succ B ih =>
    have hstep : A + (B + 1) + 1 = (A + B + 1) + 1 := by omega
    rw [hstep]
    change ∑ d ∈ n.divisors, tau A d * (∑ e ∈ (n / d).divisors, tau B e) =
      ∑ m ∈ n.divisors, tau (A + B + 1) m
    have h1 : ∑ m ∈ n.divisors, tau (A + B + 1) m =
        ∑ m ∈ n.divisors, ∑ d ∈ m.divisors, tau A d * tau B (m / d) :=
      Finset.sum_congr rfl (fun m _ => (ih m).symm)
    rw [h1]
    have h2 : ∑ d ∈ n.divisors, tau A d * (∑ e ∈ (n / d).divisors, tau B e) =
        ∑ d ∈ n.divisors, ∑ e ∈ (n / d).divisors, tau A d * tau B ((n / d) / e) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [Finset.mul_sum]
      have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd⟩
      refine Finset.sum_bij (fun e _ => (n / d) / e) ?_ ?_ ?_ ?_
      · intro e he
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1, hnd0⟩
      · intro e₁ he₁ e₂ he₂ heq
        have h1d : e₁ ∣ n / d := (Nat.mem_divisors.mp he₁).1
        have h2d : e₂ ∣ n / d := (Nat.mem_divisors.mp he₂).1
        calc e₁ = (n / d) / ((n / d) / e₁) := (Nat.div_div_self h1d hnd0).symm
          _ = (n / d) / ((n / d) / e₂) := by rw [heq]
          _ = e₂ := Nat.div_div_self h2d hnd0
      · intro e he
        refine ⟨(n / d) / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1, hnd0⟩,
          Nat.div_div_self (Nat.mem_divisors.mp he).1 hnd0⟩
      · intro e he
        rw [Nat.div_div_self (Nat.mem_divisors.mp he).1 hnd0]
    rw [h2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨n / p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, e⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hdn, hn0⟩, ⟨hend, hnd0⟩⟩ := hp
      have he_dvd_n : e ∣ n := dvd_trans hend (Nat.div_dvd_of_dvd hdn)
      have hne0 : n / e ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos he_dvd_n (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) he_dvd_n⟩
      obtain ⟨k, hk⟩ := hend
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd_n (Nat.pos_of_ne_zero hn0)
      have hn_eq : n = e * (d * k) := by
        calc n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
          _ = d * (e * k) := by rw [hk]
          _ = e * (d * k) := by ring
      have hne_eq : n / e = d * k := by rw [hn_eq, Nat.mul_div_cancel_left _ he_pos]
      exact ⟨⟨Nat.div_dvd_of_dvd he_dvd_n, hn0⟩, ⟨hne_eq ▸ dvd_mul_right d k, hne0⟩⟩
    · intro ⟨d₁, e₁⟩ hp₁ ⟨d₂, e₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨hdiv, hd⟩ := heq
      have hd_eq : d₁ = d₂ := eq_of_heq hd
      subst hd_eq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have he₁ : e₁ ∣ n := dvd_trans hp₁.2.1 (Nat.div_dvd_of_dvd hp₁.1.1)
      have he₂ : e₂ ∣ n := dvd_trans hp₂.2.1 (Nat.div_dvd_of_dvd hp₂.1.1)
      have he_eq : e₁ = e₂ := by
        calc e₁ = n / (n / e₁) := (Nat.div_div_self he₁ hp₁.1.2).symm
          _ = n / (n / e₂) := by rw [hdiv]
          _ = e₂ := Nat.div_div_self he₂ hp₂.1.2
      subst he_eq; rfl
    · intro ⟨m, d⟩ hmd
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hmd
      obtain ⟨⟨hmn, hn0⟩, ⟨hdm, hm0⟩⟩ := hmd
      have hdn : d ∣ n := dvd_trans hdm hmn
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn⟩
      refine ⟨⟨d, n / m⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Nat.mem_divisors]
        refine ⟨⟨hdn, hn0⟩, ⟨?_, hnd0⟩⟩
        obtain ⟨k, hk⟩ := hdm
        obtain ⟨j, hj⟩ := hmn
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hm_pos
        have hnm : n / m = j := by rw [hj, Nat.mul_div_cancel_left _ hm_pos]
        have hnd : n / d = k * j := by
          rw [hj, hk, show d * k * j = d * (k * j) by ring, Nat.mul_div_cancel_left _ hd_pos]
        rw [hnm, hnd]; exact dvd_mul_left j k
      · simp only [Sigma.mk.inj_iff]
        exact ⟨Nat.div_div_self hmn hn0, HEq.rfl⟩
    · intro ⟨d, e⟩ _
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d e]

private lemma tau_mul_tau_le (a b n : ℕ) : tau a n * tau b n ≤ tau (a * (b + 1) + b) n := by
  induction a generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [tau_zero_right, hn]
    · simp [tau, hn]
  | succ a ih =>
    change (∑ d ∈ n.divisors, tau a d) * tau b n ≤ tau ((a + 1) * (b + 1) + b) n
    rw [Finset.sum_mul]
    have hstep : (a + 1) * (b + 1) + b = (a * (b + 1) + b) + b + 1 := by ring
    rw [hstep, ← tau_conv]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    calc tau a d * tau b n
        = tau a d * tau b (d * (n / d)) := by rw [hmul]
      _ ≤ tau a d * (tau b d * tau b (n / d)) := Nat.mul_le_mul_left _ (tau_mul_le b d (n / d))
      _ = (tau a d * tau b d) * tau b (n / d) := (Nat.mul_assoc _ _ _).symm
      _ ≤ tau (a * (b + 1) + b) d * tau b (n / d) := Nat.mul_le_mul_right _ (ih d)

private lemma sum_tau_le (k N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (tau k n : ℝ)) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k := by
  induction k generalizing N with
  | zero =>
    have hsum : (∑ n ∈ Finset.Icc 1 N, (tau 0 n : ℝ)) = (N : ℝ) := by
      have : ∀ n ∈ Finset.Icc 1 N, (tau 0 n : ℝ) = 1 := by
        intro n hn; have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1; simp [tau, hn0]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc]
      simp [show N + 1 - 1 = N by omega]
    simp [hsum]
  | succ k ih =>
    have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Real.log_nonneg h1]
    have hswap : (∑ n ∈ Finset.Icc 1 N, (tau (k + 1) n : ℝ)) =
        ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ) := by
      have hnat : ∑ n ∈ Finset.Icc 1 N, tau (k + 1) n =
          ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), tau k d := by
        simp only [tau]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨n, d⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
          obtain ⟨⟨hn1, hnN⟩, ⟨hdn, hn0⟩⟩ := hp
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
          exact ⟨⟨hq_pos, le_trans (Nat.div_le_self n d) hnN⟩,
            ⟨hd_pos, (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [Nat.mul_div_cancel' hdn]; exact hnN)⟩⟩
        · intro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
          simp only [Sigma.mk.inj_iff] at heq
          obtain ⟨hq, hd⟩ := heq; have hd_eq : d₁ = d₂ := eq_of_heq hd; subst hd_eq
          simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
          have hn_eq : n₁ = n₂ := by
            calc n₁ = d₁ * (n₁ / d₁) := (Nat.mul_div_cancel' hp₁.2.1).symm
              _ = d₁ * (n₂ / d₁) := by rw [hq]
              _ = n₂ := Nat.mul_div_cancel' hp₂.2.1
          subst hn_eq; rfl
        · intro ⟨q, d⟩ hqd
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hqd
          obtain ⟨⟨hq1, hqN⟩, ⟨hd1, hdq⟩⟩ := hqd
          have hdqN : d * q ≤ N := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hdq
          refine ⟨⟨d * q, d⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨⟨Nat.mul_pos hd1 hq1, hdqN⟩, ⟨dvd_mul_right d q, by nlinarith⟩⟩
          · simp only [Sigma.mk.inj_iff]; exact ⟨Nat.mul_div_cancel_left q hd1, HEq.rfl⟩
        · intro _ _; rfl
      exact_mod_cast hnat
    rw [hswap]
    have hinner : ∀ q ∈ Finset.Icc 1 N,
        (∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ)) ≤
          ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      by_cases hNq : 1 ≤ N / q
      · have h1 := ih (N / q) hNq
        have hNq_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
        have hNq_leN : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N q
        have hNq_pos : (0 : ℝ) < ((N / q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / q)
        have hlog_le : 1 + Real.log ((N / q : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
          linarith [Real.log_le_log hNq_pos hNq_leN]
        have hlog_nn' : 0 ≤ 1 + Real.log ((N / q : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((N / q : ℕ) : ℝ) := by exact_mod_cast hNq
          linarith [Real.log_nonneg this]
        calc (∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ))
            ≤ ((N / q : ℕ) : ℝ) * (1 + Real.log ((N / q : ℕ) : ℝ)) ^ k := h1
          _ ≤ ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k := by gcongr
      · have hNq0 : N / q = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hNq)
        rw [hNq0]; simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]; positivity
    calc (∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ))
        ≤ ∑ q ∈ Finset.Icc 1 N, ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k :=
          Finset.sum_le_sum hinner
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * ∑ q ∈ Finset.Icc 1 N, (q : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun q _ => by ring)
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * ((harmonic N : ℚ) : ℝ) := by
          congr 1; rw [harmonic_eq_sum_Icc]; push_cast; rfl
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * (1 + Real.log (N : ℝ)) := by
          gcongr; exact harmonic_le_one_add_log N
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k + 1) := by ring

private theorem hitCount_square_sum (box : Finset Quad) {n : ℕ} (hn : 2 ≤ n) :
    ∑ m ∈ box.image largeFactor, (hitCount box n m : ℝ) ^ 2 ≤
      ((n - 1).divisors.card : ℝ) ^ 8 := by
  let T := box.filter (fun u => n ≡ 1 [MOD modulus u])
  let D := (n - 1).divisors
  let G := box.image largeFactor
  have he (m : ℕ) : hitCount box n m = (T.filter (fun u => largeFactor u = m)).card := by
    simp [T, hitCount, filter_filter, and_comm]
  have hs : ∑ m ∈ G, hitCount box n m = T.card := by
    simp_rw [he]
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    refine filter_eq_self.mpr ?_
    exact fun u hu => mem_image_of_mem _ (mem_filter.mp hu).1
  have hsub : T ⊆ D ×ˢ (D ×ˢ (D ×ˢ D)) := by
    intro u hu
    have hq : modulus u ∣ n - 1 := (Nat.modEq_iff_dvd' (by omega)).mp (mem_filter.mp hu).2.symm
    obtain ⟨r, s, t, m⟩ := u
    simp only [modulus] at hq
    have h (d : ℕ) (hd : d ∣ r * s * t * m) : d ∈ D :=
      Nat.mem_divisors.mpr ⟨hd.trans hq, by omega⟩
    simp only [mem_product]
    exact ⟨h r (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right r s) t) m),
      h s (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left s r) t) m),
      h t (dvd_mul_of_dvd_left (dvd_mul_left t (r * s)) m),
      h m (dvd_mul_left m (r * s * t))⟩
  have hcard : T.card ≤ D.card ^ 4 := by
    simpa only [card_product, pow_succ, pow_zero, one_mul, mul_assoc] using card_le_card hsub
  have hs' : (∑ m ∈ G, (hitCount box n m : ℝ)) ≤ (D.card : ℝ) ^ 4 := by
    exact_mod_cast hs.trans_le hcard
  calc
    _ ≤ (∑ m ∈ G, (hitCount box n m : ℝ)) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)
    _ ≤ ((D.card : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hs' 2
    _ = _ := by dsimp [D]; ring

private theorem tau_square_of_bound {j k n : ℕ}
    (h : n.divisors.card ^ j ≤ tau k n) :
    n.divisors.card ^ (j + j) ≤ tau (k * (k + 1) + k) n := by
  rw [pow_add]
  exact (Nat.mul_le_mul h h).trans (tau_mul_tau_le k k n)

private theorem divisor_power_sixteen (n : ℕ) :
    (n.divisors.card : ℝ) ^ 16 ≤ (tau 65535 n : ℝ) := by
  have h1 : n.divisors.card ^ 1 ≤ tau 1 n := by simp [tau_one_eq_card_divisors]
  exact_mod_cast tau_square_of_bound (tau_square_of_bound (tau_square_of_bound (tau_square_of_bound h1)))

private theorem raw_repeated_bound (box : Finset Quad) (K J : Finset ℕ) (β : ℕ → ℝ)
    (X k : ℕ) (hX : 1 ≤ X) (hk : 3 ≤ k)
    (hpower : ∀ n : ℕ, (n.divisors.card : ℝ) ^ 16 ≤ (tau k n : ℝ))
    (hpos : ∀ a ∈ K, ∀ b ∈ J, 2 ≤ a * b)
    (hprod : ∀ a ∈ K, ∀ b ∈ J, a * b ≤ X)
    (hβ : ∀ b ∈ J, |β b| ≤ 1) :
    (∑ a ∈ K, ∑ b ∈ J, β b ^ 2 * ∑ m ∈ box.image largeFactor,
      (hitCount box (a * b) m : ℝ) ^ 2) ≤
      2 * (X : ℝ) * (1 + log (X : ℝ)) ^ k := by
  let F := fun n : ℕ => ((n - 1).divisors.card : ℝ) ^ 8
  let V := K ×ˢ J
  let g := fun v : ℕ × ℕ => v.1 * v.2
  let H := Icc 2 X
  have hmaps (v) (hv : v ∈ V) : g v ∈ H := by
    obtain ⟨ha, hb⟩ := mem_product.mp hv
    exact mem_Icc.mpr ⟨hpos v.1 ha v.2 hb, hprod v.1 ha v.2 hb⟩
  have hpoint : ∀ a ∈ K, ∀ b ∈ J,
      β b ^ 2 * (∑ m ∈ box.image largeFactor, (hitCount box (a * b) m : ℝ) ^ 2) ≤ F (a * b) := by
    intro a ha b hb
    have hβ' : β b ^ 2 ≤ 1 := by
      rw [← sq_abs (β b), ← one_pow 2]
      exact pow_le_pow_left₀ (abs_nonneg _) (hβ b hb) 2
    refine (mul_le_mul hβ' (hitCount_square_sum box (hpos a ha b hb))
      (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hcard (n) (hn : n ∈ H) : (V.filter (fun v => g v = n)).card ≤ n.divisors.card := by
    have ha : (V.filter (fun v => g v = n)) ⊆ n.divisorsAntidiagonal := by
      intro v hv
      exact Nat.mem_divisorsAntidiagonal.mpr
        ⟨(mem_filter.mp hv).2, Nat.ne_of_gt ((by omega : 0 < 2).trans_le (mem_Icc.mp hn).1)⟩
    have he : n.divisorsAntidiagonal.card = n.divisors.card := by
      simpa using Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℕ)) (n := n)
    exact (card_le_card ha).trans_eq he
  have hshift : (∑ n ∈ H, (tau k (n - 1) : ℝ)) =
      ∑ j ∈ Icc 1 (X - 1), (tau k j : ℝ) := by
    refine sum_bij (fun n _ => n - 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n hn
      have hh := mem_Icc.mp hn
      exact mem_Icc.mpr (by omega)
    · intro a ha b hb hab
      have hha := mem_Icc.mp ha
      have hhb := mem_Icc.mp hb
      omega
    · intro j hj
      have hh := mem_Icc.mp hj
      exact ⟨j + 1, mem_Icc.mpr (by omega), by omega⟩
  have hxlog : 1 ≤ 1 + log (X : ℝ) :=
    le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hX))
  calc
    _ ≤ ∑ a ∈ K, ∑ b ∈ J, F (a * b) := sum_le_sum fun a ha => sum_le_sum (hpoint a ha)
    _ = ∑ v ∈ V, F (g v) := by rw [show V = K ×ˢ J from rfl, sum_product]
    _ = ∑ n ∈ H, ((V.filter (fun v => g v = n)).card : ℝ) * F n := by
      rw [← sum_fiberwise_of_maps_to' (g := g) hmaps F]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ H, ((tau 3 n : ℝ) + (tau k (n - 1) : ℝ)) := by
      refine sum_le_sum fun n hn => ?_
      have hcnt : ((V.filter (fun v => g v = n)).card : ℝ) ≤ n.divisors.card :=
        Nat.cast_le.mpr (hcard n hn)
      have hd : (n.divisors.card : ℝ) ^ 2 ≤ (tau 3 n : ℝ) := by
        exact_mod_cast (by simpa only [pow_two, tau_one_eq_card_divisors] using tau_mul_tau_le 1 1 n)
      have hF : (F n) ^ 2 ≤ (tau k (n - 1) : ℝ) := by
        simpa only [F, ← pow_mul] using hpower (n - 1)
      calc
        _ ≤ (n.divisors.card : ℝ) * F n := mul_le_mul_of_nonneg_right hcnt (by dsimp [F]; positivity)
        _ ≤ (n.divisors.card : ℝ) ^ 2 + (F n) ^ 2 := by
          nlinarith [sq_nonneg ((n.divisors.card : ℝ) - F n)]
        _ ≤ _ := add_le_add hd hF
    _ ≤ _ := by
      rw [sum_add_distrib, hshift]
      have hh₁ : H ⊆ Icc 1 X := Icc_subset_Icc_left (by omega)
      have hh₂ : Icc 1 (X - 1) ⊆ Icc 1 X := Icc_subset_Icc_right (Nat.sub_le ..)
      have hm₁ := (sum_le_sum_of_subset_of_nonneg hh₁ (fun _ _ _ => Nat.cast_nonneg _)).trans
        (sum_tau_le 3 X hX)
      have hm₂ := (sum_le_sum_of_subset_of_nonneg hh₂ (fun _ _ _ => Nat.cast_nonneg _)).trans
        (sum_tau_le k X hX)
      have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hxlog hk)
        (Nat.cast_nonneg X)
      exact (add_le_add (hm₁.trans hp) hm₂).trans_eq (by rw [← two_mul, mul_assoc])
private theorem close_symm {L m b c : ℕ} (h : closePair L m b c) : closePair L m c b :=
  ⟨h.1.symm, h.2.1.symm, by simpa only [Nat.dist_comm c b] using h.2.2⟩

private theorem close_card (J : Finset ℕ) {L m b : ℕ} (hm : 0 < m) :
    (J.filter (closePair L m b)).card ≤ 2 * L := by
  let f (c : ℕ) : Bool × ℕ := (decide (b ≤ c), Nat.dist b c / m)
  have hdvd (c : ℕ) (hc : closePair L m b c) : m ∣ Nat.dist b c := by
    by_cases h : b ≤ c
    · have hdist : Nat.dist b c = c - b := by unfold Nat.dist; omega
      rw [hdist]
      exact (Nat.modEq_iff_dvd' h).mp hc.2.1
    · have hdist : Nat.dist b c = b - c := by unfold Nat.dist; omega
      rw [hdist]
      exact (Nat.modEq_iff_dvd' (by omega)).mp hc.2.1.symm
  have hmap (c : ℕ) (hc : c ∈ J.filter (closePair L m b)) :
      f c ∈ (univ : Finset Bool) ×ˢ Icc 1 L := by
    have h := (mem_filter.mp hc).2
    have he := Nat.div_mul_cancel (hdvd c h)
    have hpos : 0 < Nat.dist b c := by
      have := h.1
      unfold Nat.dist
      omega
    refine mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨?_, ?_⟩⟩
    · change 1 ≤ Nat.dist b c / m
      exact Nat.div_pos (Nat.le_of_dvd hpos (hdvd c h)) hm
    · change Nat.dist b c / m ≤ L
      apply Nat.le_of_mul_le_mul_right _ hm
      rw [he]
      simpa only [Nat.mul_comm] using h.2.2
  have hinj : Set.InjOn f ↑(J.filter (closePair L m b)) := by
    intro c hc d hd he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change decide (b ≤ c) = decide (b ≤ d) at h₁
    change Nat.dist b c / m = Nat.dist b d / m at h₂
    have hd₁ := Nat.div_mul_cancel (hdvd c (mem_filter.mp hc).2)
    have hd₂ := Nat.div_mul_cancel (hdvd d (mem_filter.mp hd).2)
    rw [h₂, hd₂] at hd₁
    have hs : b ≤ c ↔ b ≤ d := by simpa using h₁
    unfold Nat.dist at hd₁
    omega
  refine (card_le_card_of_injOn f hmap hinj).trans_eq ?_
  simp [Nat.card_Icc]

private theorem small_pairs (J : Finset ℕ) {L m : ℕ} (hm : 0 < m) (f : ℕ → ℝ) :
    (∑ b ∈ J, ∑ c ∈ J, if closePair L m b c then f b * f c else 0) ≤
       (2 * (L : ℝ)) * ∑ b ∈ J, f b ^ 2 := by
  have h₁ : (∑ b ∈ J, ∑ c ∈ J, if closePair L m b c then f b ^ 2 else 0) ≤
      (2 * (L : ℝ)) * ∑ b ∈ J, f b ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast close_card J (L := L) (b := b) hm)
      (sq_nonneg _)
  have hs (b c : ℕ) : closePair L m b c ↔ closePair L m c b :=
    ⟨close_symm, close_symm⟩
  have h₂ : (∑ b ∈ J, ∑ c ∈ J, if closePair L m b c then f c ^ 2 else 0) ≤
      (2 * (L : ℝ)) * ∑ b ∈ J, f b ^ 2 := by
    rw [sum_comm]
    exact (sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      if_congr (hs c b) rfl rfl).trans_le h₁
  have hb : 2 * (∑ b ∈ J, ∑ c ∈ J, if closePair L m b c then f b * f c else 0) ≤
      (∑ b ∈ J, ∑ c ∈ J, if closePair L m b c then f b ^ 2 else 0) +
      (∑ b ∈ J, ∑ c ∈ J, if closePair L m b c then f c ^ 2 else 0) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
    by_cases h : closePair L m b c
    · simp only [if_pos h]
      nlinarith only [sq_nonneg (f b - f c)]
    · simp [h]
  linarith only [h₁, h₂, hb]

private theorem close_moment_bound (L : ℕ) (box : Finset Quad) (K J : Finset ℕ)
    (β : ℕ → ℝ) (hm : ∀ m ∈ box.image largeFactor, 0 < m) :
    pairMoment (closePair L) box K J β ≤
      ((K.card : ℝ) * (box.image largeFactor).card * (2 * (L : ℝ))) *
        (∑ a ∈ K, ∑ b ∈ J, β b ^ 2 *
          ∑ m ∈ box.image largeFactor, (hitCount box (a * b) m : ℝ) ^ 2) := by
  let G := box.image largeFactor
  let f := weightedHit box β
  have h := sum_le_sum (s := K) (f := fun a => ∑ m ∈ G, ∑ b ∈ J, ∑ c ∈ J,
    if closePair L m b c then f a m b * f a m c else 0)
    (fun a _ => sum_le_sum fun m hmem => small_pairs J (hm m hmem) (f a m))
  have he (a : ℕ) :
      (∑ m ∈ G, ∑ b ∈ J, (f a m b) ^ 2) =
        ∑ b ∈ J, β b ^ 2 * ∑ m ∈ G, (hitCount box (a * b) m : ℝ) ^ 2 := by
    rw [sum_comm]
    simp only [f, weightedHit, mul_pow, mul_sum]
  have hr :
      (∑ a ∈ K, ∑ m ∈ G, (2 * (L : ℝ)) * ∑ b ∈ J, (f a m b) ^ 2) =
        (2 * (L : ℝ)) * ∑ a ∈ K, ∑ b ∈ J, β b ^ 2 *
          ∑ m ∈ G, (hitCount box (a * b) m : ℝ) ^ 2 := by
    simp only [← mul_sum, he]
  rw [hr] at h
  unfold pairMoment
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq (by ring)

private theorem lastFactor_subset {x m₁ m₂ : ℝ}
    (hx : 1 ≤ x) (hm₁ : 1 ≤ m₁) (hm₂ : m₂ ≤ 9 / 8)
    (r₁ r₂ s₁ s₂ t₁ t₂ : ℝ) (rough : Bool) :
    (moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough).image largeFactor ⊆
      Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊ := by
  intro m hm
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hm
  simp only [moduli, mem_product] at hu
  have h := hu.2.2.2
  have hs : largeFactor u ∈ smoothSlice x m₁ m₂ (293 / 625) := by
    cases rough with
    | false => exact h
    | true => exact (mem_filter.mp h).1
  obtain ⟨hl, hh⟩ := mem_Ioc.mp (mem_filter.mp hs).1
  have hy : 0 ≤ x ^ (293 / 625 : ℝ) := by positivity
  exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.floor_mono (le_mul_of_one_le_left hy hm₁)) hl,
    hh.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hm₂ hy))⟩

private theorem budget {x : ℝ} {A : ℕ}
    (hx : 1 ≤ x) (hlog : 1 ≤ log x) (hc : 32 * 2 ^ (65535 : ℕ) ≤ log x) :
    (8 * x / log x ^ (65535 + 2 * A + 8)) * (4 * x * (2 * log x) ^ (65535 : ℕ)) ≤
      (x / log x ^ A) ^ 2 := by
  generalize (65535 : ℕ) = k at *
  have hl : 0 < log x := by linarith
  have hC : (32 : ℝ) * 2 ^ k ≤ log x ^ (8 : ℕ) :=
    hc.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hlog (by omega : 1 ≤ 8)))
  rw [div_mul_eq_mul_div, div_pow, pow_add, pow_add, mul_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hp : 0 ≤ x ^ (2 : ℕ) * log x ^ k * (log x ^ A) ^ (2 : ℕ) := by positivity
  have he : log x ^ (2 * A) = (log x ^ A) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  rw [he]
  calc
    _ = (32 * 2 ^ k) * (x ^ 2 * log x ^ k * (log x ^ A) ^ 2) := by ring
    _ ≤ log x ^ (8 : ℕ) * (x ^ 2 * log x ^ k * (log x ^ A) ^ 2) :=
      mul_le_mul_of_nonneg_right hC hp
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem close_estimate : OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro A r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂
    ht₁ ht₁₂ ht₂ hm₁ hm₁₂ hm₂ rough
  refine ⟨0, 0, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop (32 * 2 ^ (65535 : ℕ)),
    tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℝ)] with x hc hl hx
  dsimp only
  intro M M' N N' β hM hMM' hM'2M hN hNhalf hNN' hN'2N hprodlo hprodhi hβ hsw
  let box := moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough
  let K := Ioc M M'
  let J := Ioc N N'
  let U := x ^ (293 / 625 : ℝ)
  let G := box.image largeFactor
  let X := ⌊2 * x⌋₊
  let L := gapLimit A x N'
  let p := 65535 + 2 * A + 8
  have hU : 0 < U := by dsimp [U]; positivity
  have hlog : 0 < log x := by linarith only [hl]
  have hsub := lastFactor_subset hx hm₁ hm₂ r₁ r₂ s₁ s₂ t₁ t₂ rough
  have hG : (G.card : ℝ) ≤ 2 * U := by
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans
      ((Nat.floor_le (by positivity)).trans (by linarith only [hU]))
  have hm (m : ℕ) (hm : m ∈ G) : 0 < m := by
    have hh := (mem_Ioc.mp (hsub hm)).1
    omega
  have hK : (K.card : ℝ) ≤ (M' : ℝ) := by
    rw [show K = Ioc M M' from rfl, Nat.card_Ioc]
    exact_mod_cast Nat.sub_le M' M
  have hX : 1 ≤ X := Nat.le_floor (by norm_num; linarith only [hx])
  have hXx : (X : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  have hlogX : 1 + log (X : ℝ) ≤ 2 * log x := by
    have hp : (0 : ℝ) < X := by exact_mod_cast hX
    have hh := log_le_log hp hXx
    rw [log_mul (by norm_num) (by linarith only [hx] : x ≠ 0)] at hh
    linarith only [hh, hl, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogX₀ : 0 ≤ 1 + log (X : ℝ) := by
    linarith only [log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ X)]
  have hprod : M' * N' ≤ X := Nat.le_floor hprodhi
  have hMpos : 1 ≤ M := by
    exact_mod_cast (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 3 / 7 - 1 / 500)).trans hM
  have hNpos : 1 ≤ N := by
    exact_mod_cast (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 293 / 625 + 1 / 100000)).trans hN
  have hraw := raw_repeated_bound box K J β X 65535 hX (by omega) divisor_power_sixteen (by
    intro a ha b hb
    have ha' := (mem_Ioc.mp ha).1
    have hb' := (mem_Ioc.mp hb).1
    exact (show 2 ≤ 2 * 1 by omega).trans (Nat.mul_le_mul (by omega) (by omega))) (by
    intro a ha b hb
    exact (Nat.mul_le_mul (mem_Ioc.mp ha).2 (mem_Ioc.mp hb).2).trans hprod) hβ
  have hL : (L : ℝ) ≤ (N' : ℝ) / (U * log x ^ p) := Nat.floor_le (by positivity)
  have hconst : (K.card : ℝ) * G.card * (2 * (L : ℝ)) ≤ 8 * x / log x ^ p := by
    calc
      _ ≤ (M' : ℝ) * (2 * U) * (2 * ((N' : ℝ) / (U * log x ^ p))) := by gcongr
      _ = 4 * ((M' : ℝ) * N') / log x ^ p := by field_simp; ring
      _ ≤ _ := by
        have hh : (M' : ℝ) * N' ≤ 2 * x := by exact_mod_cast hprodhi
        exact div_le_div_of_nonneg_right (by linarith only [hh]) (by positivity)
  let R := ∑ a ∈ K, ∑ b ∈ J, β b ^ 2 * ∑ m ∈ G, (hitCount box (a * b) m : ℝ) ^ 2
  have hR : 0 ≤ R := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hb : R ≤ 4 * x * (2 * log x) ^ (65535 : ℕ) :=
    hraw.trans (mul_le_mul (by linarith only [hXx]) (pow_le_pow_left₀ hlogX₀ hlogX _)
      (pow_nonneg hlogX₀ _) (by positivity))
  exact (close_moment_bound L box K J β hm).trans
    ((mul_le_mul hconst hb hR (by positivity)).trans (budget hx (by linarith only [hl]) hc))

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1.close_estimate

import OMAReductions.R_Erdos975_erdos_975_R2

-- Step Erdos975.erdos_975.R2.H1: hypothesis H1 of reduction Erdos975.erdos_975.R2
-- Credit: @csjune
-- H1 := ∀ f : ℤ[X], f.natDegree = 1 → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →     ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)

open Filter Real Polynomial Topology Erdos975 Finset
open scoped ArithmeticFunction.sigma

namespace OMA.R_Erdos975_erdos_975_R2_H1_Proof

private lemma linear_poly_decomp (f : ℤ[X]) (hdeg : f.natDegree = 1) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ a b₀ N : ℕ, 0 < a ∧ 0 < b₀ ∧ Nat.Coprime a b₀ ∧
      ∀ k : ℕ, f.eval ((N + k : ℕ) : ℤ) = ((a * k + b₀ : ℕ) : ℤ) := by
  have hf : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  set a_int : ℤ := f.coeff 1
  set b_int : ℤ := f.coeff 0
  have ha_ne : a_int ≠ 0 := by
    have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; simp [h0] at hdeg)
    simpa [a_int, Polynomial.leadingCoeff, hdeg] using hlc
  have heval : ∀ n : ℤ, f.eval n = a_int * n + b_int := by
    intro n
    conv_lhs => rw [hf]
    simp [a_int, b_int]
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hpos
  have ha_pos : 0 < a_int := by
    by_contra hle
    push_neg at hle
    have hle1 : a_int ≤ -1 := by omega
    set n₀ : ℤ := max M₀ (|b_int| + 1)
    have h1 : 1 ≤ f.eval n₀ := hM₀ n₀ (le_max_left _ _)
    rw [heval] at h1
    have hn₀ : |b_int| + 1 ≤ n₀ := le_max_right _ _
    have hbn : b_int ≤ |b_int| := le_abs_self b_int
    have habs : 0 ≤ |b_int| := abs_nonneg b_int
    nlinarith
  have hgcd_one : Int.gcd a_int b_int = 1 := by
    set g : ℕ := Int.gcd a_int b_int
    have hga : (g : ℤ) ∣ a_int := Int.gcd_dvd_left a_int b_int
    have hgb : (g : ℤ) ∣ b_int := Int.gcd_dvd_right a_int b_int
    obtain ⟨a', ha'⟩ := hga
    obtain ⟨b', hb'⟩ := hgb
    have hfac : f = C (g : ℤ) * (C a' * X + C b') := by
      rw [hf, ha', hb']
      simp [map_mul, mul_add, mul_assoc]
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · have hu' : IsUnit (g : ℤ) := Polynomial.isUnit_C.mp hu
      rw [Int.isUnit_iff] at hu'
      omega
    · exfalso
      have hdeg0 : (C a' * X + C b').natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hc1 : (C a' * X + C b').coeff 1 = a' := by
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C, if_neg one_ne_zero, add_zero]
      have hc0 : (C a' * X + C b').coeff 1 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have ha'0 : a' = 0 := hc1.symm.trans hc0
      rw [ha'0, mul_zero] at ha'
      exact ha_ne ha'
  set a : ℕ := a_int.toNat
  have ha_cast : (a : ℤ) = a_int := Int.toNat_of_nonneg (le_of_lt ha_pos)
  have ha_nat_pos : 0 < a := by omega
  set N : ℕ := M₀.toNat
  have hMN : M₀ ≤ (N : ℤ) := by
    by_cases h0 : 0 ≤ M₀
    · simp [N, Int.toNat_of_nonneg h0]
    · have : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
      omega
  have h1N : 1 ≤ a_int * (N : ℤ) + b_int := by
    simpa [heval] using hM₀ (N : ℤ) hMN
  set b₀ : ℕ := (a_int * (N : ℤ) + b_int).toNat
  have hb₀_cast : (b₀ : ℤ) = a_int * (N : ℤ) + b_int :=
    Int.toNat_of_nonneg (by omega)
  have hb₀_pos : 0 < b₀ := by omega
  have hcop : Nat.Coprime a b₀ := by
    rw [Nat.Coprime]
    set d := Nat.gcd a b₀
    have hda : (d : ℤ) ∣ a_int := by
      rw [← ha_cast]
      exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left a b₀)
    have hdb₀ : (d : ℤ) ∣ a_int * (N : ℤ) + b_int := by
      rw [← hb₀_cast]
      exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right a b₀)
    have hdb : (d : ℤ) ∣ b_int := by
      have h1 : (d : ℤ) ∣ a_int * (N : ℤ) := dvd_mul_of_dvd_left hda (N : ℤ)
      have h2 := dvd_sub hdb₀ h1
      simpa using h2
    have hdg : d ∣ Int.gcd a_int b_int := Int.dvd_gcd hda hdb
    rw [hgcd_one] at hdg
    exact Nat.eq_one_of_dvd_one hdg
  refine ⟨a, b₀, N, ha_nat_pos, hb₀_pos, hcop, fun k => ?_⟩
  rw [heval]
  push_cast
  rw [ha_cast, hb₀_cast]
  ring

private lemma sigma_zero_eq_card_divisors (m : ℕ) : σ 0 m = m.divisors.card := by
  simp [ArithmeticFunction.sigma_apply]

private lemma divisors_split_bounds {m U : ℕ} (hm : 0 < m) (hmU : m < (U + 1) ^ 2) :
    m.divisors.card ≤ 2 * (m.divisors.filter (· ≤ U)).card ∧
    2 * (m.divisors.filter (· ≤ U)).card ≤
      m.divisors.card + (m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ U)).card := by
  have card_split : ∀ (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p],
      (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
    intro s p _
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _ ∈ s, 1
    · refine Finset.sum_congr rfl fun x _ => by by_cases hx : p x <;> simp [hx]
    · simp
  have hpart :
      (m.divisors.filter (· ≤ U)).card + (m.divisors.filter (fun d => ¬ d ≤ U)).card =
        m.divisors.card :=
    card_split m.divisors (· ≤ U)
  have hle_right :
      (m.divisors.filter (fun d => ¬ d ≤ U)).card ≤ (m.divisors.filter (· ≤ U)).card := by
    refine Finset.card_le_card_of_injOn (fun d => m / d) ?_ ?_
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdvd, hne⟩, hgt⟩ := hd
      refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hne⟩, ?_⟩
      by_contra hq
      have h1 : U + 1 ≤ d := by omega
      have h2 : U + 1 ≤ m / d := by omega
      have h3 : (U + 1) ^ 2 ≤ m / d * d := by
        rw [sq]
        exact Nat.mul_le_mul h2 h1
      rw [Nat.div_mul_cancel hdvd] at h3
      omega
    · intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 : m / d₁ * d₁ = m := Nat.div_mul_cancel hd₁.1.1
      have h2 : m / d₂ * d₂ = m := Nat.div_mul_cancel hd₂.1.1
      have hqpos : 0 < m / d₁ :=
        Nat.div_pos (Nat.le_of_dvd hm hd₁.1.1) (Nat.pos_of_dvd_of_pos hd₁.1.1 hm)
      have hqpos2 : 0 < m / d₂ := heq ▸ hqpos
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_left hqpos2 (h1.trans h2.symm)
  have hpart2 :
      (m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ U)).card +
      (m.divisors.filter (fun d => d ≤ U ∧ ¬ m / d ≤ U)).card =
        (m.divisors.filter (· ≤ U)).card := by
    have := card_split (m.divisors.filter (· ≤ U)) (fun d => m / d ≤ U)
    simpa [Finset.filter_filter] using this
  have hle_left :
      (m.divisors.filter (fun d => d ≤ U ∧ ¬ m / d ≤ U)).card ≤
        (m.divisors.filter (fun d => ¬ d ≤ U)).card := by
    refine Finset.card_le_card_of_injOn (fun d => m / d) ?_ ?_
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, hd.2.2⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 : m / d₁ * d₁ = m := Nat.div_mul_cancel hd₁.1.1
      have h2 : m / d₂ * d₂ = m := Nat.div_mul_cancel hd₂.1.1
      have hqpos : 0 < m / d₁ :=
        Nat.div_pos (Nat.le_of_dvd hm hd₁.1.1) (Nat.pos_of_dvd_of_pos hd₁.1.1 hm)
      have hqpos2 : 0 < m / d₂ := heq ▸ hqpos
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_left hqpos2 (h1.trans h2.symm)
  omega

private lemma divisor_hyperbola_bounds (a b₀ L U : ℕ) (ha : 0 < a) (hb₀ : 0 < b₀)
    (hU : a * L + b₀ < (U + 1) ^ 2) :
    (∑ k ∈ Finset.range L, σ 0 (a * k + b₀)) ≤
      2 * ∑ k ∈ Finset.range L, ((a * k + b₀).divisors.filter (· ≤ U)).card ∧
    2 * (∑ k ∈ Finset.range L, ((a * k + b₀).divisors.filter (· ≤ U)).card) ≤
      (∑ k ∈ Finset.range L, σ 0 (a * k + b₀)) + U ^ 2 := by
  have hterm : ∀ k ∈ Finset.range L,
      σ 0 (a * k + b₀) ≤ 2 * ((a * k + b₀).divisors.filter (· ≤ U)).card ∧
      2 * ((a * k + b₀).divisors.filter (· ≤ U)).card ≤
        σ 0 (a * k + b₀) +
          ((a * k + b₀).divisors.filter (fun d => d ≤ U ∧ (a * k + b₀) / d ≤ U)).card := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [sigma_zero_eq_card_divisors]
    have hlt : a * k + b₀ < (U + 1) ^ 2 := by
      have : a * k ≤ a * L := Nat.mul_le_mul_left a (le_of_lt hk)
      omega
    exact divisors_split_bounds (by omega) hlt
  have hupper : (∑ k ∈ Finset.range L, σ 0 (a * k + b₀)) ≤
      2 * ∑ k ∈ Finset.range L, ((a * k + b₀).divisors.filter (· ≤ U)).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => (hterm k hk).1
  have hoverlap :
      ∑ k ∈ Finset.range L,
        ((a * k + b₀).divisors.filter (fun d => d ≤ U ∧ (a * k + b₀) / d ≤ U)).card ≤ U ^ 2 := by
    rw [← Finset.card_sigma]
    have hcard_sq : (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).card = U ^ 2 := by
      simp [sq]
    rw [← hcard_sq]
    refine Finset.card_le_card_of_injOn
      (fun p : Σ _ : ℕ, ℕ => (p.2, (a * p.1 + b₀) / p.2)) ?_ ?_
    · rintro ⟨k, d⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Nat.mem_divisors, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      obtain ⟨hk, ⟨hdvd, hne⟩, hdU, hqU⟩ := hp
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hqpos : 1 ≤ (a * k + b₀) / d :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
      exact ⟨⟨hdpos, hdU⟩, ⟨hqpos, hqU⟩⟩
    · rintro ⟨k₁, d₁⟩ hp₁ ⟨k₂, d₂⟩ hp₂ heq
      dsimp only at heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hd_eq, hq_eq⟩ := heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
      have hm1 : (a * k₁ + b₀) / d₁ * d₁ = a * k₁ + b₀ := Nat.div_mul_cancel hp₁.2.1.1
      have hm2 : (a * k₂ + b₀) / d₂ * d₂ = a * k₂ + b₀ := Nat.div_mul_cancel hp₂.2.1.1
      have hmeq : a * k₁ + b₀ = a * k₂ + b₀ := by rw [← hm1, ← hm2, hq_eq, hd_eq]
      have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left ha (by omega)
      subst hk_eq
      subst hd_eq
      rfl
  have hlower :
      2 * (∑ k ∈ Finset.range L, ((a * k + b₀).divisors.filter (· ≤ U)).card) ≤
        (∑ k ∈ Finset.range L, σ 0 (a * k + b₀)) + U ^ 2 := by
    calc 2 * (∑ k ∈ Finset.range L, ((a * k + b₀).divisors.filter (· ≤ U)).card)
        = ∑ k ∈ Finset.range L, 2 * ((a * k + b₀).divisors.filter (· ≤ U)).card := by
            rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range L,
            (σ 0 (a * k + b₀) +
              ((a * k + b₀).divisors.filter (fun d => d ≤ U ∧ (a * k + b₀) / d ≤ U)).card) :=
            Finset.sum_le_sum fun k hk => (hterm k hk).2
      _ = (∑ k ∈ Finset.range L, σ 0 (a * k + b₀)) +
            ∑ k ∈ Finset.range L,
              ((a * k + b₀).divisors.filter (fun d => d ≤ U ∧ (a * k + b₀) / d ≤ U)).card :=
            Finset.sum_add_distrib
      _ ≤ (∑ k ∈ Finset.range L, σ 0 (a * k + b₀)) + U ^ 2 := by omega
  exact ⟨hupper, hlower⟩

private lemma swap_sum_divisors (a b₀ L U : ℕ) (hb₀ : 0 < b₀) :
    ∑ k ∈ Finset.range L, ((a * k + b₀).divisors.filter (· ≤ U)).card =
      ∑ d ∈ Finset.Icc 1 U, ((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card := by
  have hinner : ∀ k ∈ Finset.range L,
      ((a * k + b₀).divisors.filter (· ≤ U)).card =
        ∑ d ∈ Finset.Icc 1 U, if d ∣ a * k + b₀ then 1 else 0 := by
    intro k _
    rw [← Finset.card_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hdvd, hne⟩, hdU⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), hdU⟩, hdvd⟩
    · rintro ⟨⟨hd1, hdU⟩, hdvd⟩
      exact ⟨⟨hdvd, by omega⟩, hdU⟩
  calc ∑ k ∈ Finset.range L, ((a * k + b₀).divisors.filter (· ≤ U)).card
      = ∑ k ∈ Finset.range L, ∑ d ∈ Finset.Icc 1 U, if d ∣ a * k + b₀ then 1 else 0 :=
          Finset.sum_congr rfl hinner
    _ = ∑ d ∈ Finset.Icc 1 U, ∑ k ∈ Finset.range L, if d ∣ a * k + b₀ then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 U, ((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.card_filter]

private lemma count_mod_eq (L d r : ℕ) (hd : 0 < d) (hr : r < d) :
    L / d ≤ ((Finset.range L).filter (fun k => k % d = r)).card ∧
    ((Finset.range L).filter (fun k => k % d = r)).card ≤ L / d + 1 := by
  constructor
  · rw [← Finset.card_range (L / d)]
    refine Finset.card_le_card_of_injOn (fun q => q * d + r) ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter] at hq ⊢
      have h1 : (q + 1) * d ≤ L / d * d := Nat.mul_le_mul_right d hq
      have h2 : L / d * d ≤ L := Nat.div_mul_le_self L d
      refine ⟨by nlinarith, ?_⟩
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
    · intro q₁ _ q₂ _ heq
      dsimp only at heq
      have : q₁ * d = q₂ * d := by omega
      exact Nat.eq_of_mul_eq_mul_right hd this
  · rw [← Finset.card_range (L / d + 1)]
    refine Finset.card_le_card_of_injOn (fun k => k / d) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
      have : k / d ≤ L / d := Nat.div_le_div_right (le_of_lt hk.1)
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      have h1 := Nat.div_add_mod k₁ d
      have h2 := Nat.div_add_mod k₂ d
      rw [← h1, ← h2, heq, hk₁.2, hk₂.2]

private lemma count_dvd_linear_not_coprime (a b₀ L d : ℕ) (hcop : Nat.Coprime a b₀)
    (hnc : ¬ Nat.Coprime a d) :
    ((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hdvd
  set g := Nat.gcd a d
  have hga : g ∣ a := Nat.gcd_dvd_left a d
  have hgd : g ∣ d := Nat.gcd_dvd_right a d
  have hgab : g ∣ a * k + b₀ := dvd_trans hgd hdvd
  have hgb : g ∣ b₀ := (Nat.dvd_add_right (dvd_mul_of_dvd_left hga k)).mp hgab
  have hg1 : g ∣ Nat.gcd a b₀ := Nat.dvd_gcd hga hgb
  rw [hcop] at hg1
  exact hnc (Nat.eq_one_of_dvd_one hg1)

private lemma count_dvd_linear_coprime (a b₀ L d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime a d) :
    L / d ≤ ((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card ∧
    ((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card ≤ L / d + 1 := by
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime a hcop
  let rz : ZMod d := -(u⁻¹ : (ZMod d)ˣ) * (b₀ : ZMod d)
  let r : ℕ := rz.val
  have hr : r < d := rz.val_lt
  have hiff : ∀ k : ℕ, d ∣ a * k + b₀ ↔ k % d = r := by
    intro k
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hua : (u : ZMod d) = (a : ZMod d) := ZMod.coe_unitOfCoprime a hcop
    rw [← hua]
    constructor
    · intro h0
      have h1 : (u : ZMod d) * (k : ZMod d) = -(b₀ : ZMod d) := eq_neg_of_add_eq_zero_left h0
      have h2 : (k : ZMod d) = rz := by
        calc (k : ZMod d) = (u⁻¹ : (ZMod d)ˣ) * ((u : ZMod d) * (k : ZMod d)) := by
              rw [← mul_assoc]; simp
          _ = (u⁻¹ : (ZMod d)ˣ) * -(b₀ : ZMod d) := by rw [h1]
          _ = rz := by simp [rz]
      have h3 := congrArg ZMod.val h2
      simpa [r, ZMod.val_natCast] using h3
    · intro hmod
      have h2 : (k : ZMod d) = rz := by
        apply ZMod.val_injective d
        simpa [r, ZMod.val_natCast] using hmod
      rw [h2]
      simp [rz, ← mul_assoc]
  have hfilt : (Finset.range L).filter (fun k => d ∣ a * k + b₀) =
      (Finset.range L).filter (fun k => k % d = r) :=
    Finset.filter_congr fun k _ => hiff k
  rw [hfilt]
  exact count_mod_eq L d r hd hr

private lemma sum_count_bounds (a b₀ L U : ℕ) (hcop : Nat.Coprime a b₀) :
    let H : ℝ := ∑ d ∈ (Finset.Icc 1 U).filter (Nat.Coprime a), (1 : ℝ) / (d : ℝ)
    (L : ℝ) * H - (U : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 U, (((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card : ℝ)) ∧
    (∑ d ∈ Finset.Icc 1 U, (((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card : ℝ)) ≤
      (L : ℝ) * H + (U : ℝ) := by
  intro H
  have hsplit :
      ∑ d ∈ Finset.Icc 1 U, (((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card : ℝ) =
      ∑ d ∈ (Finset.Icc 1 U).filter (Nat.Coprime a),
        (((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hc : Nat.Coprime a d
    · simp [hc]
    · simp [hc, count_dvd_linear_not_coprime a b₀ L d hcop hc]
  rw [hsplit]
  set S := (Finset.Icc 1 U).filter (Nat.Coprime a)
  have hScard : (S.card : ℝ) ≤ (U : ℝ) := by
    have h1 : S.card ≤ (Finset.Icc 1 U).card := Finset.card_filter_le _ _
    simp only [Nat.card_Icc, add_tsub_cancel_right] at h1
    exact_mod_cast h1
  have hterm : ∀ d ∈ S,
      (L : ℝ) * ((1 : ℝ) / (d : ℝ)) - 1 ≤
        (((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card : ℝ) ∧
      (((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card : ℝ) ≤
        (L : ℝ) * ((1 : ℝ) / (d : ℝ)) + 1 := by
    intro d hd
    have hdIcc := (Finset.mem_filter.mp hd).1
    have hcd := (Finset.mem_filter.mp hd).2
    have hdpos : 0 < d := by have := (Finset.mem_Icc.mp hdIcc).1; omega
    have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
    obtain ⟨hlo, hhi⟩ := count_dvd_linear_coprime a b₀ L d hdpos hcd
    have hdiv_lo : (L : ℝ) / (d : ℝ) - 1 ≤ ((L / d : ℕ) : ℝ) := by
      have hdm : L < (L / d + 1) * d := by
        have := Nat.div_add_mod L d
        have := Nat.mod_lt L hdpos
        nlinarith
      have hdmr : (L : ℝ) < ((L / d : ℕ) + 1) * (d : ℝ) := by exact_mod_cast hdm
      rw [sub_le_iff_le_add, div_le_iff₀ hdr]
      linarith
    have hdiv_hi : ((L / d : ℕ) : ℝ) ≤ (L : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdr]
      exact_mod_cast Nat.div_mul_le_self L d
    have hlo' : ((L / d : ℕ) : ℝ) ≤
        (((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card : ℝ) := by exact_mod_cast hlo
    have hhi' : (((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card : ℝ) ≤
        ((L / d : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
    rw [mul_one_div]
    exact ⟨by linarith, by linarith⟩
  constructor
  · have h1 : ∑ d ∈ S, ((L : ℝ) * ((1 : ℝ) / (d : ℝ)) - 1) ≤
        ∑ d ∈ S, (((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card : ℝ) :=
      Finset.sum_le_sum fun d hd => (hterm d hd).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    linarith
  · have h1 : ∑ d ∈ S, (((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card : ℝ) ≤
        ∑ d ∈ S, ((L : ℝ) * ((1 : ℝ) / (d : ℝ)) + 1) :=
      Finset.sum_le_sum fun d hd => (hterm d hd).2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    linarith

private lemma harmonic_log_bounds (Q : ℕ) (hQ : 1 ≤ Q) :
    Real.log ((Q : ℝ) + 1) ≤ ∑ j ∈ Finset.Icc 1 Q, (1 : ℝ) / (j : ℝ) ∧
    ∑ j ∈ Finset.Icc 1 Q, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (Q : ℝ) := by
  induction Q with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [zero_add, Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, div_one,
        Real.log_one, add_zero]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      exact ⟨by norm_num at h ⊢; linarith, le_rfl⟩
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      obtain ⟨hlo, hhi⟩ := ih hk
      have hsum : ∑ j ∈ Finset.Icc 1 (k + 2), (1 : ℝ) / (j : ℝ) =
          (∑ j ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / (j : ℝ)) + 1 / ((k + 2 : ℕ) : ℝ) := by
        have hmem : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
        have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert hmem, add_comm]
      rw [hsum]
      have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hpos3 : (0 : ℝ) < (k + 3 : ℕ) := by positivity
      have hstep_lo : Real.log ((k + 2 : ℕ) + 1 : ℝ) - Real.log ((k + 1 : ℕ) + 1 : ℝ) ≤
          1 / ((k + 2 : ℕ) : ℝ) := by
        have heq1 : ((k + 2 : ℕ) + 1 : ℝ) = ((k + 3 : ℕ) : ℝ) := by push_cast; ring
        have heq2 : ((k + 1 : ℕ) + 1 : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [heq1, heq2, ← Real.log_div hpos3.ne' hpos2.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hpos3 hpos2)
        have hsub : ((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = 1 / ((k + 2 : ℕ) : ℝ) := by
          field_simp [hpos2.ne']
          push_cast; ring
        linarith
      have hstep_hi : 1 / ((k + 2 : ℕ) : ℝ) ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at h
        have hsub : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -(1 / ((k + 2 : ℕ) : ℝ)) := by
          field_simp [hpos2.ne']
          push_cast; ring
        linarith
      exact ⟨by linarith, by linarith⟩

private lemma card_Icc_coprime (a : ℕ) (ha : 0 < a) :
    ((Finset.Icc 1 a).filter (Nat.Coprime a)).card = Nat.totient a := by
  rw [Nat.totient_eq_card_coprime]
  by_cases ha1 : a = 1
  · subst ha1; decide
  · congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨hr1, hra⟩, hcop⟩
      refine ⟨?_, hcop⟩
      by_contra hge
      have hreq : r = a := by omega
      subst hreq
      rw [Nat.coprime_self] at hcop
      omega
    · rintro ⟨hra, hcop⟩
      refine ⟨⟨?_, le_of_lt hra⟩, hcop⟩
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      rw [Nat.coprime_zero_right] at hcop
      omega

private lemma coprime_harmonic_bounds (a U : ℕ) (ha : 0 < a) (hU : a ≤ U) :
    let H : ℝ := ∑ d ∈ (Finset.Icc 1 U).filter (Nat.Coprime a), (1 : ℝ) / (d : ℝ)
    let Q : ℕ := U / a
    (Nat.totient a : ℝ) / (a : ℝ) * (Real.log ((Q : ℝ) + 1) - 1) ≤ H ∧
    H ≤ (Nat.totient a : ℝ) / (a : ℝ) * (1 + Real.log (Q : ℝ)) + (a : ℝ) := by
  intro H Q
  have hQ : 1 ≤ Q := Nat.div_pos hU ha
  set R := (Finset.Icc 1 a).filter (Nat.Coprime a)
  have hRcard : R.card = Nat.totient a := card_Icc_coprime a ha
  set D := (Finset.Icc 1 U).filter (Nat.Coprime a)
  have har : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  obtain ⟨hHlo, hHhi⟩ := harmonic_log_bounds Q hQ
  constructor
  · -- Lower bound via injection (q, r) ↦ q * a + r from Ico 1 Q ×ˢ R into D
    set img := (Finset.Ico 1 Q ×ˢ R).image (fun p : ℕ × ℕ => p.1 * a + p.2)
    have hsub : img ⊆ D := by
      intro d hd
      obtain ⟨⟨q, r⟩, hp, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hq, hr⟩ := Finset.mem_product.mp hp
      have hq' := Finset.mem_Ico.mp hq
      have hrI := (Finset.mem_filter.mp hr).1
      have hrc := (Finset.mem_filter.mp hr).2
      have hr' := Finset.mem_Icc.mp hrI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, ?_⟩, ?_⟩
      · dsimp only
        have h1 : q * a + a ≤ Q * a := by
          have : q + 1 ≤ Q := hq'.2
          calc q * a + a = (q + 1) * a := by ring
            _ ≤ Q * a := Nat.mul_le_mul_right a this
        have h2 : Q * a ≤ U := Nat.div_mul_le_self U a
        omega
      · dsimp only
        rw [add_comm]
        exact (Nat.coprime_add_mul_right_right a r q).mpr hrc
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * a + p.2)
        ((Finset.Ico 1 Q ×ˢ R : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨q₁, r₁⟩ hp₁ ⟨q₂, r₂⟩ hp₂ heq
      dsimp only at heq
      have hr₁ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2).1
      have hr₂ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).2).1
      have hsub1 : q₁ * a + (r₁ - 1) = q₂ * a + (r₂ - 1) := by omega
      have hqeq : q₁ = q₂ := by
        have h1 : (q₁ * a + (r₁ - 1)) / a = q₁ := by
          rw [mul_comm q₁ a, Nat.mul_add_div ha, Nat.div_eq_of_lt (by omega), add_zero]
        have h2 : (q₂ * a + (r₂ - 1)) / a = q₂ := by
          rw [mul_comm q₂ a, Nat.mul_add_div ha, Nat.div_eq_of_lt (by omega), add_zero]
        rw [← h1, ← h2, hsub1]
      subst hqeq
      have hreq : r₁ = r₂ := by omega
      subst hreq
      rfl
    have hle1 : ∑ d ∈ img, (1 : ℝ) / (d : ℝ) ≤ H :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by positivity
    rw [Finset.sum_image hinj, Finset.sum_product] at hle1
    have hle2 :
        ∑ q ∈ Finset.Ico 1 Q, ∑ _r ∈ R, (1 : ℝ) / (((q + 1 : ℕ) : ℝ) * (a : ℝ)) ≤
          ∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ R, (1 : ℝ) / ((q * a + r : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => ?_
      have hr' := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
      have hpos : (0 : ℝ) < ((q * a + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      refine one_div_le_one_div_of_le hpos ?_
      have hnat : q * a + r ≤ (q + 1) * a := by nlinarith
      exact_mod_cast hnat
    have hcalc :
        ∑ q ∈ Finset.Ico 1 Q, ∑ _r ∈ R, (1 : ℝ) / (((q + 1 : ℕ) : ℝ) * (a : ℝ)) =
          (Nat.totient a : ℝ) / (a : ℝ) *
            ((∑ j ∈ Finset.Icc 1 Q, (1 : ℝ) / (j : ℝ)) - 1) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, hRcard]
      have hfact : ∀ q ∈ Finset.Ico 1 Q,
          (Nat.totient a : ℝ) * ((1 : ℝ) / (((q + 1 : ℕ) : ℝ) * (a : ℝ))) =
            ((Nat.totient a : ℝ) / (a : ℝ)) * ((1 : ℝ) / ((q + 1 : ℕ) : ℝ)) := by
        intro q _; ring
      rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum]
      congr 1
      have hshift : ∑ q ∈ Finset.Ico 1 Q, (1 : ℝ) / ((q + 1 : ℕ) : ℝ) =
          ∑ j ∈ Finset.Icc 2 Q, (1 : ℝ) / (j : ℝ) := by
        refine Finset.sum_bij (fun q _ => q + 1) ?_ ?_ ?_ ?_
        · intro q hq; simp only [Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
        · intro q₁ _ q₂ _ heq; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hshift]
      have hIcc : Finset.Icc 1 Q = insert 1 (Finset.Icc 2 Q) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1not : (1 : ℕ) ∉ Finset.Icc 2 Q := by simp
      rw [hIcc, Finset.sum_insert h1not]
      norm_num
    have hnonneg : (0 : ℝ) ≤ (Nat.totient a : ℝ) / (a : ℝ) := by positivity
    calc (Nat.totient a : ℝ) / (a : ℝ) * (Real.log ((Q : ℝ) + 1) - 1)
        ≤ (Nat.totient a : ℝ) / (a : ℝ) *
            ((∑ j ∈ Finset.Icc 1 Q, (1 : ℝ) / (j : ℝ)) - 1) := by
            exact mul_le_mul_of_nonneg_left (by linarith) hnonneg
      _ = ∑ q ∈ Finset.Ico 1 Q, ∑ _r ∈ R, (1 : ℝ) / (((q + 1 : ℕ) : ℝ) * (a : ℝ)) := hcalc.symm
      _ ≤ ∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ R, (1 : ℝ) / ((q * a + r : ℕ) : ℝ) := hle2
      _ ≤ H := hle1
  · -- Upper bound via surjection from range (Q + 1) ×ˢ R onto D
    set img := (Finset.range (Q + 1) ×ˢ R).image (fun p : ℕ × ℕ => p.1 * a + p.2)
    have hsub : D ⊆ img := by
      intro d hd
      have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      have hdc := (Finset.mem_filter.mp hd).2
      refine Finset.mem_image.mpr ⟨((d - 1) / a, (d - 1) % a + 1), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · rw [Finset.mem_range]
          have : (d - 1) / a ≤ U / a := Nat.div_le_div_right (by omega)
          omega
        · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
          · have := Nat.mod_lt (d - 1) ha; omega
          · have hdeq : (d - 1) / a * a + ((d - 1) % a + 1) = d := by
              have hdm := Nat.div_add_mod (d - 1) a
              rw [mul_comm] at hdm
              omega
            rw [← hdeq, add_comm] at hdc
            exact (Nat.coprime_add_mul_right_right a ((d - 1) % a + 1) ((d - 1) / a)).mp hdc
      · dsimp only
        have hdm := Nat.div_add_mod (d - 1) a
        rw [mul_comm] at hdm
        omega
    have hle1 : H ≤ ∑ d ∈ img, (1 : ℝ) / (d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by positivity
    have hle2 : ∑ d ∈ img, (1 : ℝ) / (d : ℝ) ≤
        ∑ p ∈ Finset.range (Q + 1) ×ˢ R, (1 : ℝ) / ((p.1 * a + p.2 : ℕ) : ℝ) :=
      Finset.sum_image_le_of_nonneg fun p _ => by positivity
    rw [Finset.sum_product] at hle2
    have hsplit_q : Finset.range (Q + 1) = insert 0 (Finset.Icc 1 Q) := by
      ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0not : (0 : ℕ) ∉ Finset.Icc 1 Q := by simp
    rw [hsplit_q, Finset.sum_insert h0not] at hle2
    have hq0 : ∑ r ∈ R, (1 : ℝ) / ((0 * a + r : ℕ) : ℝ) ≤ (a : ℝ) := by
      calc ∑ r ∈ R, (1 : ℝ) / ((0 * a + r : ℕ) : ℝ)
          ≤ ∑ _r ∈ R, (1 : ℝ) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
            have hr1r : (1 : ℝ) ≤ ((0 * a + r : ℕ) : ℝ) := by
              simp only [zero_mul, zero_add]; exact_mod_cast hr1
            exact div_le_one_of_le₀ hr1r (by linarith)
        _ = (R.card : ℝ) := by simp
        _ ≤ (a : ℝ) := by
            have hle : R.card ≤ a := by
              rw [hRcard]; exact Nat.totient_le a
            exact_mod_cast hle
    have hqpos :
        ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ R, (1 : ℝ) / ((q * a + r : ℕ) : ℝ) ≤
          (Nat.totient a : ℝ) / (a : ℝ) * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)) := by
      calc ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ R, (1 : ℝ) / ((q * a + r : ℕ) : ℝ)
          ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ _r ∈ R, (1 : ℝ) / ((q : ℝ) * (a : ℝ)) := by
            refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => ?_
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
            have hpos : (0 : ℝ) < (q : ℝ) * (a : ℝ) := by positivity
            refine one_div_le_one_div_of_le hpos ?_
            have : q * a ≤ q * a + r := Nat.le_add_right _ _
            exact_mod_cast this
        _ = (Nat.totient a : ℝ) / (a : ℝ) * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, hRcard]
            have hfact : ∀ q ∈ Finset.Icc 1 Q,
                (Nat.totient a : ℝ) * ((1 : ℝ) / ((q : ℝ) * (a : ℝ))) =
                  ((Nat.totient a : ℝ) / (a : ℝ)) * ((1 : ℝ) / (q : ℝ)) := by
              intro q _; ring
            rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum]
    have hnonneg : (0 : ℝ) ≤ (Nat.totient a : ℝ) / (a : ℝ) := by positivity
    calc H ≤ ∑ p ∈ Finset.range (Q + 1) ×ˢ R, (1 : ℝ) / ((p.1 * a + p.2 : ℕ) : ℝ) :=
            hle1.trans (by rw [Finset.sum_product, hsplit_q, Finset.sum_insert h0not]; exact hle2)
      _ = (∑ r ∈ R, (1 : ℝ) / ((0 * a + r : ℕ) : ℝ)) +
            ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ R, (1 : ℝ) / ((q * a + r : ℕ) : ℝ) := by
            rw [Finset.sum_product, hsplit_q, Finset.sum_insert h0not]
      _ ≤ (a : ℝ) + (Nat.totient a : ℝ) / (a : ℝ) * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ)) :=
            add_le_add hq0 hqpos
      _ ≤ (a : ℝ) + (Nat.totient a : ℝ) / (a : ℝ) * (1 + Real.log (Q : ℝ)) := by
            linarith [mul_le_mul_of_nonneg_left hHhi hnonneg]
      _ = (Nat.totient a : ℝ) / (a : ℝ) * (1 + Real.log (Q : ℝ)) + (a : ℝ) := by ring

private lemma erdos975Sum_shift (f : ℤ[X]) (a b₀ N : ℕ)
    (heq : ∀ k : ℕ, f.eval ((N + k : ℕ) : ℤ) = ((a * k + b₀ : ℕ) : ℤ))
    (x : ℝ) (hx : (N : ℝ) ≤ x) :
    Erdos975Sum f x =
      (∑ n ∈ Finset.range N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) +
      (∑ k ∈ Finset.range (⌊x⌋₊ - N + 1), (σ 0 (a * k + b₀) : ℝ)) := by
  unfold Erdos975Sum
  have hNle : N ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hIic : Finset.Iic ⌊x⌋₊ = Finset.range (⌊x⌋₊ + 1) := by
    ext n; simp only [Finset.mem_Iic, Finset.mem_range]; omega
  rw [hIic]
  have hsplit : ⌊x⌋₊ + 1 = N + (⌊x⌋₊ - N + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [heq k, Nat.floor_natCast]

private lemma tendsto_inv_log : Tendsto (fun x : ℝ => 1 / Real.log x) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

private lemma tendsto_const_div_x_log (C : ℝ) :
    Tendsto (fun x : ℝ => C / (x * Real.log x)) atTop (𝓝 0) := by
  have hprod : Tendsto (fun x : ℝ => x * Real.log x) atTop atTop :=
    Filter.Tendsto.atTop_mul_atTop₀ tendsto_id Real.tendsto_log_atTop
  exact tendsto_const_nhds.div_atTop hprod

private lemma tendsto_log_sqrt_lo (a : ℕ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.log (Real.sqrt x / (2 * (a : ℝ))) / Real.log x) atTop (𝓝 (1 / 2)) := by
  have hcongr : ∀ᶠ x : ℝ in atTop,
      Real.log (Real.sqrt x / (2 * (a : ℝ))) / Real.log x =
        1 / 2 - Real.log (2 * (a : ℝ)) / Real.log x := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    have h2a : (0 : ℝ) < 2 * (a : ℝ) := by positivity
    rw [Real.log_div (Real.sqrt_pos.mpr hx0).ne' h2a.ne', Real.log_sqrt hx0.le]
    field_simp [hlog0]
  rw [Filter.tendsto_congr' hcongr]
  have h0 : Tendsto (fun x : ℝ => Real.log (2 * (a : ℝ)) / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0

private lemma tendsto_log_sqrt_hi (a b₀ : ℕ) (ha : 0 < a) :
    Tendsto (fun x : ℝ =>
      Real.log (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (a : ℝ)) / Real.log x)
      atTop (𝓝 (1 / 2)) := by
  have har : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hcongr : ∀ᶠ x : ℝ in atTop,
      Real.log (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (a : ℝ)) / Real.log x =
        1 / 2 + (Real.log (((a : ℝ) + ((a : ℝ) + (b₀ : ℝ)) / x)) / 2 - Real.log (a : ℝ)) / Real.log x := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    have hy : (0 : ℝ) < (a : ℝ) * (x + 1) + (b₀ : ℝ) := by positivity
    have hfac : (a : ℝ) * (x + 1) + (b₀ : ℝ) = x * ((a : ℝ) + ((a : ℝ) + (b₀ : ℝ)) / x) := by
      field_simp [hx0.ne']; ring
    have hqpos : (0 : ℝ) < (a : ℝ) + ((a : ℝ) + (b₀ : ℝ)) / x := by positivity
    rw [Real.log_div (Real.sqrt_pos.mpr hy).ne' har.ne', Real.log_sqrt hy.le, hfac,
      Real.log_mul hx0.ne' hqpos.ne']
    field_simp [hlog0]
    ring
  rw [Filter.tendsto_congr' hcongr]
  have hinner : Tendsto (fun x : ℝ => (a : ℝ) + ((a : ℝ) + (b₀ : ℝ)) / x) atTop (𝓝 (a : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (a : ℝ))).add
      ((tendsto_const_nhds (x := (a : ℝ) + (b₀ : ℝ))).div_atTop tendsto_id)
  have hlog_in : Tendsto (fun x : ℝ =>
      Real.log ((a : ℝ) + ((a : ℝ) + (b₀ : ℝ)) / x) / 2 - Real.log (a : ℝ))
      atTop (𝓝 (Real.log (a : ℝ) / 2 - Real.log (a : ℝ))) :=
    ((Real.continuousAt_log har.ne').tendsto.comp hinner).div_const 2 |>.sub tendsto_const_nhds
  have h0 : Tendsto (fun x : ℝ =>
      (Real.log ((a : ℝ) + ((a : ℝ) + (b₀ : ℝ)) / x) / 2 - Real.log (a : ℝ)) / Real.log x)
      atTop (𝓝 0) :=
    hlog_in.div_atTop Real.tendsto_log_atTop
  simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h0

private lemma tendsto_lin_div (a b₀ : ℕ) :
    Tendsto (fun x : ℝ => ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (x * Real.log x)) atTop (𝓝 0) := by
  have hcongr : ∀ᶠ x : ℝ in atTop,
      ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (x * Real.log x) =
        (a : ℝ) / Real.log x + ((a : ℝ) + (b₀ : ℝ)) / (x * Real.log x) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    field_simp [hx0, hlog0]; ring
  rw [Filter.tendsto_congr' hcongr]
  simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add
    (tendsto_const_div_x_log ((a : ℝ) + (b₀ : ℝ)))

private lemma tendsto_sqrt_div (a b₀ : ℕ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (x * Real.log x))
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_lin_div a b₀)
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hlogp : 0 < Real.log x := Real.log_pos hx
    positivity
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hlogp : 0 < Real.log x := Real.log_pos hx
    have hy : (1 : ℝ) ≤ (a : ℝ) * (x + 1) + (b₀ : ℝ) := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      nlinarith
    have hsq : Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) ≤ (a : ℝ) * (x + 1) + (b₀ : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact div_le_div_of_nonneg_right hsq (by positivity)

private lemma tendsto_lowerF (a b₀ N : ℕ) (ha : 0 < a) (C₀ c : ℝ) :
    Tendsto (fun x : ℝ =>
      (C₀ + 2 * (x - (N : ℝ)) * (c * (Real.log (Real.sqrt x / (2 * (a : ℝ))) - 1)) -
        2 * Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) -
        ((a : ℝ) * (x + 1) + (b₀ : ℝ))) / (x * Real.log x)) atTop (𝓝 c) := by
  have hcongr : ∀ᶠ x : ℝ in atTop,
      (C₀ + 2 * (x - (N : ℝ)) * (c * (Real.log (Real.sqrt x / (2 * (a : ℝ))) - 1)) -
        2 * Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) -
        ((a : ℝ) * (x + 1) + (b₀ : ℝ))) / (x * Real.log x) =
        C₀ / (x * Real.log x) +
        (2 * (1 - (N : ℝ) / x)) *
          (c * (Real.log (Real.sqrt x / (2 * (a : ℝ))) / Real.log x - 1 / Real.log x)) -
        2 * (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (x * Real.log x)) -
        ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (x * Real.log x) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    field_simp [hx0, hlog0]
  rw [Filter.tendsto_congr' hcongr]
  have hratio : Tendsto (fun x : ℝ => 2 * (1 - (N : ℝ) / x)) atTop (𝓝 2) := by
    have h1 : Tendsto (fun x : ℝ => (1 : ℝ) - (N : ℝ) / x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (N : ℝ))).div_atTop tendsto_id)
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h1
  have hmain : Tendsto (fun x : ℝ =>
      c * (Real.log (Real.sqrt x / (2 * (a : ℝ))) / Real.log x - 1 / Real.log x))
      atTop (𝓝 (c * (1 / 2))) := by
    simpa using (tendsto_const_nhds (x := c)).mul ((tendsto_log_sqrt_lo a ha).sub tendsto_inv_log)
  have hres := (((tendsto_const_div_x_log C₀).add (hratio.mul hmain)).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_sqrt_div a b₀ ha))).sub (tendsto_lin_div a b₀)
  have hlim : (0 : ℝ) + 2 * (c * (1 / 2)) - 2 * 0 - 0 = c := by ring
  rwa [hlim] at hres

private lemma tendsto_upperF (a b₀ : ℕ) (ha : 0 < a) (C₀ c : ℝ) :
    Tendsto (fun x : ℝ =>
      (C₀ + 2 * (x + 1) * (c * (1 + Real.log (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (a : ℝ))) + (a : ℝ)) +
        2 * Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ))) / (x * Real.log x)) atTop (𝓝 c) := by
  have hcongr : ∀ᶠ x : ℝ in atTop,
      (C₀ + 2 * (x + 1) * (c * (1 + Real.log (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (a : ℝ))) + (a : ℝ)) +
        2 * Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ))) / (x * Real.log x) =
        C₀ / (x * Real.log x) +
        (2 * (1 + 1 / x)) *
          (c * (1 / Real.log x +
            Real.log (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (a : ℝ)) / Real.log x) +
            (a : ℝ) / Real.log x) +
        2 * (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (x * Real.log x)) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    field_simp [hx0, hlog0]
  rw [Filter.tendsto_congr' hcongr]
  have hratio : Tendsto (fun x : ℝ => 2 * (1 + 1 / x)) atTop (𝓝 2) := by
    have h1 : Tendsto (fun x : ℝ => (1 : ℝ) + 1 / x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h1
  have hmain : Tendsto (fun x : ℝ =>
      c * (1 / Real.log x +
        Real.log (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (a : ℝ)) / Real.log x) +
        (a : ℝ) / Real.log x) atTop (𝓝 (c * (1 / 2))) := by
    have h1 := tendsto_inv_log.add (tendsto_log_sqrt_hi a b₀ ha)
    have h2 := ((tendsto_const_nhds (x := c)).mul h1).add
      ((tendsto_const_nhds (x := (a : ℝ))).div_atTop Real.tendsto_log_atTop)
    simpa using h2
  have hres := ((tendsto_const_div_x_log C₀).add (hratio.mul hmain)).add
    ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_sqrt_div a b₀ ha))
  have hlim : (0 : ℝ) + 2 * (c * (1 / 2)) + 2 * 0 = c := by ring
  rwa [hlim] at hres

private lemma erdos975Sum_pointwise_bounds (f : ℤ[X]) (a b₀ N : ℕ)
    (ha : 0 < a) (hb₀ : 0 < b₀) (hcop : Nat.Coprime a b₀)
    (heq : ∀ k : ℕ, f.eval ((N + k : ℕ) : ℤ) = ((a * k + b₀ : ℕ) : ℤ))
    (x : ℝ) (hxN : 2 * (N : ℝ) + 4 ≤ x) (hx400a : 400 * (a : ℝ) ^ 2 + 16 ≤ x) :
    let c : ℝ := (Nat.totient a : ℝ) / (a : ℝ)
    let C₀ : ℝ := ∑ n ∈ Finset.range N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)
    (C₀ + 2 * (x - (N : ℝ)) * (c * (Real.log (Real.sqrt x / (2 * (a : ℝ))) - 1)) -
      2 * Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) -
      ((a : ℝ) * (x + 1) + (b₀ : ℝ))) / (x * Real.log x) ≤
      Erdos975Sum f x / (x * Real.log x) ∧
    Erdos975Sum f x / (x * Real.log x) ≤
    (C₀ + 2 * (x + 1) * (c * (1 + Real.log (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (a : ℝ))) + (a : ℝ)) +
      2 * Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ))) / (x * Real.log x) := by
  intro c C₀
  have har : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr ha)) har
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hxpos : 0 < x := by nlinarith only [hx400a, ha1]
  have hlogp : 0 < Real.log x := Real.log_pos (by nlinarith only [hx400a, ha1])
  have hdenp : 0 < x * Real.log x := mul_pos hxpos hlogp
  rw [erdos975Sum_shift f a b₀ N heq x (by linarith only [hxN])]
  let M := ⌊x⌋₊
  let L := M - N + 1
  let Y := a * L + b₀
  let U := Nat.sqrt Y
  let Q := U / a
  have hNleM : N ≤ M := Nat.le_floor (by linarith only [hxN])
  have hLcast : (L : ℝ) = (M : ℝ) - (N : ℝ) + 1 := by
    have : L + N = M + 1 := by omega
    have h1 : ((L + N : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h1; linarith only [h1]
  have hL_lo : x - (N : ℝ) ≤ (L : ℝ) := by
    have hMx : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith only [hLcast, hMx]
  have hL_half : x / 2 ≤ (L : ℝ) := by linarith only [hL_lo, hxN]
  have hL_hi : (L : ℝ) ≤ x + 1 := by
    have hMx : (M : ℝ) ≤ x := Nat.floor_le hxpos.le
    linarith only [hLcast, hMx]
  have hY_lt : Y < (U + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt Y
  have hU_sq_le : U ^ 2 ≤ Y := by simpa [sq] using Nat.sqrt_le Y
  have hY_cast : (Y : ℝ) = (a : ℝ) * (L : ℝ) + (b₀ : ℝ) := by
    change ((a * L + b₀ : ℕ) : ℝ) = _; push_cast; ring
  have hY_le_x : (Y : ℝ) ≤ (a : ℝ) * (x + 1) + (b₀ : ℝ) := by
    nlinarith only [hY_cast, hL_hi, har]
  have hY_ge_half : x / 2 ≤ (Y : ℝ) := by
    have hb0r : (0 : ℝ) ≤ (b₀ : ℝ) := Nat.cast_nonneg b₀
    nlinarith only [hY_cast, hL_half, ha1, hb0r]
  have hU_sq_le_x : ((U ^ 2 : ℕ) : ℝ) ≤ (a : ℝ) * (x + 1) + (b₀ : ℝ) := by
    have h1 : ((U ^ 2 : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hU_sq_le
    linarith only [h1, hY_le_x]
  have hU_le_sqrt : (U : ℝ) ≤ Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg U) (by positivity)]
    have h1 : ((U ^ 2 : ℕ) : ℝ) = (U : ℝ) ^ 2 := by push_cast; rfl
    linarith only [h1, hU_sq_le_x]
  have hU_ge_a : a ≤ U := by
    apply Nat.le_sqrt.mpr
    have ha2Y : ((a * a : ℕ) : ℝ) ≤ (Y : ℝ) := by
      push_cast
      nlinarith only [hx400a, hY_ge_half]
    exact_mod_cast ha2Y
  have hQpos : 1 ≤ Q := Nat.div_pos hU_ge_a ha
  have hQ_cast_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQpos
  have hQ1_lo : Real.sqrt x / (2 * (a : ℝ)) ≤ (Q : ℝ) + 1 := by
    have hU_lt : U < (Q + 1) * a := by
      change U < (U / a + 1) * a
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add ha
    have hU1_le : ((U + 1 : ℕ) : ℝ) ≤ ((Q : ℝ) + 1) * (a : ℝ) := by
      calc ((U + 1 : ℕ) : ℝ)
          ≤ (((Q + 1) * a : ℕ) : ℝ) := by exact_mod_cast hU_lt
        _ = ((Q : ℝ) + 1) * (a : ℝ) := by push_cast; ring
    have hsq_lt : (Y : ℝ) < ((U + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hY_lt
    have hsqrt_le : Real.sqrt x / 2 ≤ ((U + 1 : ℕ) : ℝ) := by
      have h1 : (Real.sqrt x / 2) ^ 2 ≤ ((U + 1 : ℕ) : ℝ) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hxpos.le]
        linarith only [hY_ge_half, hsq_lt]
      nlinarith only [h1, Real.sqrt_nonneg x, (Nat.cast_nonneg (U + 1) : (0 : ℝ) ≤ ((U + 1 : ℕ) : ℝ))]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hsqrt_le, hU1_le]
  have hQ_hi : (Q : ℝ) ≤ Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (a : ℝ) := by
    rw [le_div_iff₀ har]
    have hQa : ((Q * a : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast Nat.div_mul_le_self U a
    push_cast at hQa
    linarith only [hQa, hU_le_sqrt]
  obtain ⟨hhyp_hi, hhyp_lo⟩ := divisor_hyperbola_bounds a b₀ L U ha hb₀ hY_lt
  have hswap := swap_sum_divisors a b₀ L U hb₀
  obtain ⟨hcnt_lo, hcnt_hi⟩ := sum_count_bounds a b₀ L U hcop
  obtain ⟨hH_lo, hH_hi⟩ := coprime_harmonic_bounds a U ha hU_ge_a
  let S_nat := ∑ k ∈ Finset.range L, ((a * k + b₀).divisors.filter (· ≤ U)).card
  let T_nat := ∑ k ∈ Finset.range L, σ 0 (a * k + b₀)
  have hT_cast : (∑ k ∈ Finset.range L, (σ 0 (a * k + b₀) : ℝ)) = (T_nat : ℝ) :=
    (Nat.cast_sum (Finset.range L) (fun k => σ 0 (a * k + b₀))).symm
  have hS_eq : (S_nat : ℝ) =
      ∑ d ∈ Finset.Icc 1 U, (((Finset.range L).filter (fun k => d ∣ a * k + b₀)).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg (Nat.cast (R := ℝ)) hswap
  have hhyp_hi_r : (T_nat : ℝ) ≤ 2 * (S_nat : ℝ) := by
    have h1 : (T_nat : ℝ) ≤ ((2 * S_nat : ℕ) : ℝ) := Nat.cast_le.mpr hhyp_hi
    simpa [Nat.cast_mul] using h1
  have hhyp_lo_r : 2 * (S_nat : ℝ) ≤ (T_nat : ℝ) + ((U ^ 2 : ℕ) : ℝ) := by
    have h1 : ((2 * S_nat : ℕ) : ℝ) ≤ ((T_nat + U ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hhyp_lo
    simpa [Nat.cast_mul, Nat.cast_add] using h1
  let H : ℝ := ∑ d ∈ (Finset.Icc 1 U).filter (Nat.Coprime a), (1 : ℝ) / (d : ℝ)
  have hS_lo : (L : ℝ) * H - (U : ℝ) ≤ (S_nat : ℝ) := by rw [hS_eq]; exact hcnt_lo
  have hS_hi : (S_nat : ℝ) ≤ (L : ℝ) * H + (U : ℝ) := by rw [hS_eq]; exact hcnt_hi
  have hlog_ge_one : 1 ≤ Real.log (Real.sqrt x / (2 * (a : ℝ))) := by
    have harg : (10 : ℝ) ≤ Real.sqrt x / (2 * (a : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      rw [Real.le_sqrt (by positivity) hxpos.le]
      nlinarith only [hx400a]
    have he3 : Real.exp 1 < 10 := Real.exp_one_lt_d9.trans (by norm_num)
    have hle : Real.exp 1 ≤ Real.sqrt x / (2 * (a : ℝ)) := le_trans he3.le harg
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.sqrt x / (2 * (a : ℝ))) := Real.log_le_log (Real.exp_pos 1) hle
  have hH_lo' : c * (Real.log (Real.sqrt x / (2 * (a : ℝ))) - 1) ≤ H := by
    have harg_pos : 0 < Real.sqrt x / (2 * (a : ℝ)) := by positivity
    have hlog_mono : Real.log (Real.sqrt x / (2 * (a : ℝ))) ≤ Real.log ((Q : ℝ) + 1) :=
      Real.log_le_log harg_pos hQ1_lo
    have h1 : c * (Real.log (Real.sqrt x / (2 * (a : ℝ))) - 1) ≤
        c * (Real.log ((Q : ℝ) + 1) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog_mono]) hc_pos.le
    exact h1.trans hH_lo
  have hH_hi' : H ≤ c * (1 + Real.log (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (a : ℝ))) + (a : ℝ) := by
    have hlog_mono : Real.log (Q : ℝ) ≤ Real.log (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (a : ℝ)) :=
      Real.log_le_log hQ_cast_pos hQ_hi
    have h1 : c * (1 + Real.log (Q : ℝ)) ≤
        c * (1 + Real.log (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (a : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog_mono]) hc_pos.le
    linarith only [h1, hH_hi]
  have hH_nonneg : 0 ≤ H := Finset.sum_nonneg fun d _ => by positivity
  rw [hT_cast]
  constructor
  · refine div_le_div_of_nonneg_right ?_ hdenp.le
    have hmul_lo : (x - (N : ℝ)) * (c * (Real.log (Real.sqrt x / (2 * (a : ℝ))) - 1)) ≤ (L : ℝ) * H := by
      have hfac_nonneg : 0 ≤ c * (Real.log (Real.sqrt x / (2 * (a : ℝ))) - 1) :=
        mul_nonneg hc_pos.le (by linarith only [hlog_ge_one])
      exact mul_le_mul hL_lo hH_lo' hfac_nonneg (Nat.cast_nonneg L)
    linarith only [hhyp_lo_r, hS_lo, hmul_lo, hU_le_sqrt, hU_sq_le_x]
  · refine div_le_div_of_nonneg_right ?_ hdenp.le
    have hmul_hi : (L : ℝ) * H ≤
        (x + 1) * (c * (1 + Real.log (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (a : ℝ))) + (a : ℝ)) :=
      mul_le_mul hL_hi hH_hi' hH_nonneg (by linarith only [hxpos])
    linarith only [hhyp_hi_r, hS_hi, hmul_hi, hU_le_sqrt]

end OMA.R_Erdos975_erdos_975_R2_H1_Proof

open OMA.R_Erdos975_erdos_975_R2_H1_Proof

theorem OMA.solution : OMA.R_Erdos975_erdos_975_R2.H1 := by
  intro f hdeg hirr hpos
  obtain ⟨a, b₀, N, ha, hb₀, hcop, heq⟩ := linear_poly_decomp f hdeg hirr hpos
  let c : ℝ := (Nat.totient a : ℝ) / (a : ℝ)
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr ha)) (Nat.cast_pos.mpr ha)
  refine ⟨c, hc_pos, ?_⟩
  let C₀ : ℝ := ∑ n ∈ Finset.range N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)
  have hlo := tendsto_lowerF a b₀ N ha C₀ c
  have hhi := tendsto_upperF a b₀ ha C₀ c
  have hbound : ∀ᶠ x : ℝ in atTop,
      (C₀ + 2 * (x - (N : ℝ)) * (c * (Real.log (Real.sqrt x / (2 * (a : ℝ))) - 1)) -
        2 * Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) -
        ((a : ℝ) * (x + 1) + (b₀ : ℝ))) / (x * Real.log x) ≤
        Erdos975Sum f x / (x * Real.log x) ∧
      Erdos975Sum f x / (x * Real.log x) ≤
      (C₀ + 2 * (x + 1) * (c * (1 + Real.log (Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ)) / (a : ℝ))) + (a : ℝ)) +
        2 * Real.sqrt ((a : ℝ) * (x + 1) + (b₀ : ℝ))) / (x * Real.log x) := by
    filter_upwards [Filter.eventually_ge_atTop (max (2 * (N : ℝ) + 4) (400 * (a : ℝ) ^ 2 + 16))] with x hx
    exact erdos975Sum_pointwise_bounds f a b₀ N ha hb₀ hcop heq x
      (le_trans (le_max_left _ _) hx) (le_trans (le_max_right _ _) hx)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)



import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.lean

/-!
# Proof of oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1

For every prime `p ≥ 5` with `p % 4 = 1` (so `h = p / 2 = (p - 1) / 2` is even):
1. `centralBinom (p + h) ≡ 2 [MOD p ^ 2] → 2 ^ (p - 1) ≡ 1 [MOD p ^ 2]` (`p` is a Wieferich prime).
2. `centralBinom (h * p + 1) ≡ 2 [MOD p ^ 2] → 4 * 2 ^ (p - 1) ≡ 4 + p [MOD p ^ 2]`.

Proof:
- Morley's congruence modulo `p ^ 2` gives `C(2h, h) = (-16) ^ h = (2 ^ (p - 1)) ^ 2 = 1 + 2 * u`
  in `ZMod (p ^ 2)`, where `u = 2 ^ (p - 1) - 1` satisfies `u ^ 2 = 0` and `p * u = 0`.
- For `m = h * p + 1`, Jacobsthal (`cb_pow_modEq_p3`) gives `C(2hp, hp) = C(2h, h) = 1 + 2 * u`
  in `ZMod (p ^ 2)`; one recurrence step `(hp + 1) C(2(hp+1), hp+1) = 2(2hp + 1) C(2hp, hp)`
  yields `4 * u = p` in `ZMod (p ^ 2)`.
- For `m = p + h`, `h` recurrence steps give `(1 + p * H_h) C(2(p+h), p+h) = 2 C(2h, h) (1 + 2 p O_h)`
  in `ZMod (p ^ 2)`. Expanding `2^p - 2 = ∑_{k=1}^{p-1} C(p, k)` modulo `p ^ 2` gives Lehmer's
  harmonic identities `p * H_h = -2 * u` and `2 * p * O_h = 2 * u`, whence `2(1 - 2u) = 2(1 + 2u)^2`,
  i.e., `12 * u = 0` in `ZMod (p ^ 2)`, so `u = 0` since `Nat.Coprime 12 (p ^ 2)`.
-/

open Nat Finset

private lemma central_factorial (n : ℕ) : centralBinom n * n.factorial ^ 2 = (2 * n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  simpa only [Nat.centralBinom, show 2 * n - n = n by omega, pow_two, mul_assoc] using h

private lemma fact_cb_odd (h : ℕ) :
    h.factorial * centralBinom h = 2 ^ h * ∏ k ∈ range h, (2 * k + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e := Nat.succ_mul_centralBinom_succ h
    rw [Nat.factorial_succ, Finset.prod_range_succ, pow_succ]
    calc (h + 1) * h.factorial * centralBinom (h + 1)
        = h.factorial * ((h + 1) * centralBinom (h + 1)) := by ring
      _ = h.factorial * (2 * (2 * h + 1) * centralBinom h) := by rw [e]
      _ = (h.factorial * centralBinom h) * (2 * (2 * h + 1)) := by ring
      _ = (2 ^ h * ∏ k ∈ range h, (2 * k + 1)) * (2 * (2 * h + 1)) := by rw [ih]
      _ = 2 ^ h * 2 * ((∏ k ∈ range h, (2 * k + 1)) * (2 * h + 1)) := by ring

private lemma pair_prod (h : ℕ) : ∀ t, t ≤ h →
    (h - t).factorial * ∏ k ∈ range t, ((h - k) * (h + k + 1)) = (h + t).factorial := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    obtain ⟨m, hm⟩ : ∃ m, h - t = m + 1 := ⟨h - t - 1, by omega⟩
    have hm' : h - (t + 1) = m := by omega
    have ih' := ih (by omega)
    rw [hm, Nat.factorial_succ] at ih'
    have e : (h + (t + 1)).factorial = (h + t + 1) * (h + t).factorial := Nat.factorial_succ (h + t)
    rw [Finset.prod_range_succ, hm', hm, e, ← ih']
    ring

private lemma odd_sq (h : ℕ) :
    ((∏ k ∈ range h, (2 * k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2 =
      (-4) ^ h * (((2 * h).factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
  have hp0 : (2 * (h : ZMod ((2 * h + 1) ^ 2)) + 1) ^ 2 = 0 := by
    have h0 := ZMod.natCast_self ((2 * h + 1) ^ 2)
    push_cast at h0
    exact h0
  have term : ∀ k ∈ range h, ((2 * k + 1 : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2 =
      (-4) * (((h - k) * (h + k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
    intro k hk
    have hk' : k ≤ h := (Finset.mem_range.mp hk).le
    push_cast [Nat.cast_sub hk']
    linear_combination hp0
  have hpair := pair_prod h h le_rfl
  rw [Nat.sub_self, Nat.factorial_zero, one_mul, ← two_mul] at hpair
  calc ((∏ k ∈ range h, (2 * k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2
      = (∏ k ∈ range h, ((2 * k + 1 : ℕ) : ZMod ((2 * h + 1) ^ 2))) ^ 2 := by rw [Nat.cast_prod]
    _ = ∏ k ∈ range h, ((2 * k + 1 : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2 := (Finset.prod_pow _ _ _).symm
    _ = ∏ k ∈ range h, ((-4) * (((h - k) * (h + k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2))) :=
        Finset.prod_congr rfl term
    _ = (-4) ^ h * ∏ k ∈ range h, (((h - k) * (h + k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ = (-4) ^ h * (((2 * h).factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by rw [← Nat.cast_prod, hpair]

private lemma morley (h : ℕ) (hp : (2 * h + 1).Prime) :
    ((centralBinom h : ℕ) : ZMod ((2 * h + 1) ^ 2)) = (-16) ^ h := by
  have hcop : ∀ x : ℕ, ¬ (2 * h + 1) ∣ x → IsUnit ((x : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
    intro x hx
    rw [ZMod.isUnit_iff_coprime]
    exact ((hp.coprime_iff_not_dvd.mpr hx).symm).pow_right 2
  have hfac : ¬ (2 * h + 1) ∣ (2 * h).factorial := by
    rw [hp.dvd_factorial]; omega
  have hmain := fact_cb_odd h
  have hcf := central_factorial h
  have hO2 := odd_sq h
  generalize hO : ∏ k ∈ range h, (2 * k + 1) = O at hmain hO2
  have h2h : (2 * h).factorial = 2 ^ h * O * h.factorial := by
    rw [← hcf, ← hmain]; ring
  have hOu : IsUnit ((O : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
    apply hcop; intro hd; apply hfac; rw [h2h]; exact (hd.mul_left _).mul_right _
  have hfu : IsUnit ((h.factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
    apply hcop; intro hd; apply hfac; rw [h2h]; exact hd.mul_left _
  rw [h2h] at hO2
  push_cast at hO2
  have e8 : (-8 : ZMod ((2 * h + 1) ^ 2)) ^ h = (-4) ^ h * 2 ^ h := by
    rw [← mul_pow]; norm_num
  have e16 : (-16 : ZMod ((2 * h + 1) ^ 2)) ^ h = 2 ^ h * (-8) ^ h := by
    rw [← mul_pow]; norm_num
  have h1 : (O : ZMod ((2 * h + 1) ^ 2)) * (O : ZMod ((2 * h + 1) ^ 2)) =
      (O : ZMod ((2 * h + 1) ^ 2)) * ((-8) ^ h * (h.factorial : ZMod ((2 * h + 1) ^ 2))) := by
    rw [e8]; linear_combination hO2
  have hOeq : (O : ZMod ((2 * h + 1) ^ 2)) = (-8) ^ h * (h.factorial : ZMod ((2 * h + 1) ^ 2)) :=
    hOu.mul_left_cancel h1
  have h2 : (h.factorial : ZMod ((2 * h + 1) ^ 2)) * (centralBinom h : ZMod ((2 * h + 1) ^ 2)) =
      (h.factorial : ZMod ((2 * h + 1) ^ 2)) * (-16) ^ h := by
    have hm : (h.factorial : ZMod ((2 * h + 1) ^ 2)) * (centralBinom h : ZMod ((2 * h + 1) ^ 2)) =
        2 ^ h * (O : ZMod ((2 * h + 1) ^ 2)) := by
      have := congrArg (Nat.cast : ℕ → ZMod ((2 * h + 1) ^ 2)) hmain
      push_cast at this; exact this
    rw [hm, hOeq, e16]; ring
  exact hfu.mul_left_cancel h2

private lemma prod_one_add_of_sq_zero {R ι : Type*} [CommRing R] (ε : R) (hε : ε ^ 2 = 0)
    (s : Finset ι) (b : ι → R) :
    ∏ k ∈ s, (1 + ε * b k) = 1 + ε * ∑ k ∈ s, b k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    linear_combination (b a * ∑ k ∈ s, b k) * hε

private lemma cb_add_prod_step (a k : ℕ) :
    (∏ j ∈ Ico 1 (k + 1), (a + j)) * centralBinom (a + k) =
      (∏ j ∈ Ico 1 (k + 1), (2 * (2 * a + 2 * j - 1))) * centralBinom a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1),
      Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1)]
    have hrec := Nat.succ_mul_centralBinom_succ (a + k)
    have h1 : a + (k + 1) = a + k + 1 := by omega
    have h2 : 2 * (2 * a + 2 * (k + 1) - 1) = 2 * (2 * (a + k) + 1) := by omega
    rw [h1, h2]
    calc (∏ j ∈ Ico 1 (k + 1), (a + j)) * (a + k + 1) * centralBinom (a + k + 1)
        = (∏ j ∈ Ico 1 (k + 1), (a + j)) * ((a + k + 1) * centralBinom (a + k + 1)) := by ring
      _ = (∏ j ∈ Ico 1 (k + 1), (a + j)) * (2 * (2 * (a + k) + 1) * centralBinom (a + k)) := by rw [hrec]
      _ = 2 * (2 * (a + k) + 1) * ((∏ j ∈ Ico 1 (k + 1), (a + j)) * centralBinom (a + k)) := by ring
      _ = 2 * (2 * (a + k) + 1) * ((∏ j ∈ Ico 1 (k + 1), 2 * (2 * a + 2 * j - 1)) * centralBinom a) := by rw [ih]
      _ = (∏ j ∈ Ico 1 (k + 1), 2 * (2 * a + 2 * j - 1)) * (2 * (2 * (a + k) + 1)) * centralBinom a := by ring

private lemma p_mul_eq_of_castHom (p : ℕ) (hp : p.Prime) (x y : ZMod (p ^ 2))
    (h : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, sq p⟩) (ZMod p) x =
      ZMod.castHom (show p ∣ p ^ 2 from ⟨p, sq p⟩) (ZMod p) y) :
    (p : ZMod (p ^ 2)) * x = (p : ZMod (p ^ 2)) * y := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hsub : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, sq p⟩) (ZMod p) (x - y) = 0 := by
    rw [map_sub, h, sub_self]
  rw [← ZMod.natCast_zmod_val (x - y), map_natCast, ZMod.natCast_eq_zero_iff] at hsub
  have hz : (p : ZMod (p ^ 2)) * (x - y) = 0 := by
    rw [← ZMod.natCast_zmod_val (x - y), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact (dvd_of_eq (sq p)).trans (mul_dvd_mul_left p hsub)
  linear_combination hz

private lemma choose_pred_mod_p (p : ℕ) (hp : p.Prime) :
    ∀ k < p, (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hkp
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (Nat.succ_pos k) ((ZMod.natCast_eq_zero_iff (k + 1) p).mp h0)
      omega
    apply mul_left_cancel₀ hk1_ne
    have hnat : (k + 1) * (p - 1).choose (k + 1) = (p - 1 - k) * (p - 1).choose k := by
      have := Nat.choose_succ_right_eq (p - 1) k
      linarith
    have hcast : ((k + 1 : ℕ) : ZMod p) * (((p - 1).choose (k + 1) : ℕ) : ZMod p) =
        (((p - 1 - k : ℕ) : ZMod p)) * (((p - 1).choose k : ℕ) : ZMod p) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
    have hneg : ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      have h0 : ((p - 1 - k + (k + 1) : ℕ) : ZMod p) = 0 := by
        rw [show p - 1 - k + (k + 1) = p by omega, ZMod.natCast_self]
      push_cast at h0 ⊢
      linear_combination h0
    rw [hcast, ih (by omega), hneg, pow_succ]
    ring

private lemma lehmer_harmonic (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    let Z := ZMod (p ^ 2)
    let h := p / 2
    let u : Z := (2 : Z) ^ (p - 1) - 1
    (p : Z) * ∑ j ∈ Ico 1 (h + 1), (j : Z)⁻¹ = -2 * u ∧
    2 * (p : Z) * ∑ j ∈ Ico 1 (h + 1), ((2 * j - 1 : ℕ) : Z)⁻¹ = 2 * u := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  set Z := ZMod (p ^ 2)
  set h := p / 2
  set u : Z := (2 : Z) ^ (p - 1) - 1
  have hodd : p = 2 * h + 1 := by obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega); omega
  have hunit_lt : ∀ k : ℕ, 1 ≤ k → k < p → (k : Z) * (k : Z)⁻¹ = 1 := fun k hk1 hkp => by
    have hcop : Nat.Coprime k (p ^ 2) := ((Nat.coprime_of_lt_prime (by omega) hkp hp).symm).pow_right 2
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime k (p ^ 2)).mpr hcop)
  -- Step 1: 2 * u = ∑_{k=1}^{p-1} C(p, k) in ZMod (p^2)
  have h2u_sum : 2 * u = ∑ k ∈ Ico 1 p, ((p.choose k : ℕ) : Z) := by
    have hbin : (1 + 1 : ℕ) ^ p = ∑ k ∈ range (p + 1), p.choose k := by
      simpa using add_pow (1 : ℕ) 1 p
    have hsplit : ∑ k ∈ range (p + 1), p.choose k =
        p.choose 0 + (∑ k ∈ Ico 1 p, p.choose k) + p.choose p := by
      rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p)]
    rw [hsplit, Nat.choose_zero_right, Nat.choose_self] at hbin
    have h2p : 2 * 2 ^ (p - 1) = 2 + ∑ k ∈ Ico 1 p, p.choose k := by
      have hpow2 : (1 + 1 : ℕ) ^ p = 2 * 2 ^ (p - 1) := by
        rw [show (1 + 1 : ℕ) = 2 by rfl, ← _root_.pow_succ', show p - 1 + 1 = p by omega]
      omega
    have hcast := congrArg (Nat.cast : ℕ → Z) h2p
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sum] at hcast
    linear_combination hcast
  -- Step 2: C(p, k) = p * ((-1)^(k-1) * k⁻¹) in ZMod (p^2) for 1 ≤ k < p
  have hchoose_term : ∀ k ∈ Ico 1 p,
      ((p.choose k : ℕ) : Z) = (p : Z) * ((-1 : Z) ^ (k - 1) * (k : Z)⁻¹) := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
    have hnat : k * p.choose k = p * (p - 1).choose (k - 1) := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < (k - 1).factorial * (p - k).factorial by positivity)
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ p by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ p - 1 by omega)
      have hsub : p - 1 - (k - 1) = p - k := by omega
      rw [hsub] at h2
      have hfk : k * (k - 1).factorial = k.factorial := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
        rw [Nat.sub_add_cancel hk1]
      have hfp : p * (p - 1).factorial = p.factorial := by
        conv_rhs => rw [show p = (p - 1) + 1 by omega, Nat.factorial_succ]
        rw [Nat.sub_add_cancel hp.pos]
      calc k * p.choose k * ((k - 1).factorial * (p - k).factorial)
          = p.choose k * (k * (k - 1).factorial) * (p - k).factorial := by ring
        _ = p.choose k * k.factorial * (p - k).factorial := by rw [hfk]
        _ = p.factorial := h1
        _ = p * (p - 1).factorial := hfp.symm
        _ = p * ((p - 1).choose (k - 1) * (k - 1).factorial * (p - k).factorial) := by rw [← h2]
        _ = p * (p - 1).choose (k - 1) * ((k - 1).factorial * (p - k).factorial) := by ring
    have hcast : (k : Z) * ((p.choose k : ℕ) : Z) = (p : Z) * (((p - 1).choose (k - 1) : ℕ) : Z) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
    have hpm : (p : Z) * (((p - 1).choose (k - 1) : ℕ) : Z) = (p : Z) * (-1 : Z) ^ (k - 1) := by
      apply p_mul_eq_of_castHom p hp
      simp only [map_natCast, map_pow, map_neg, map_one]
      exact choose_pred_mod_p p hp (k - 1) (by omega)
    rw [hpm] at hcast
    have hk_inv := hunit_lt k hk1 hkp
    calc ((p.choose k : ℕ) : Z) = ((k : Z) * (k : Z)⁻¹) * ((p.choose k : ℕ) : Z) := by rw [hk_inv, one_mul]
      _ = ((k : Z) * ((p.choose k : ℕ) : Z)) * (k : Z)⁻¹ := by ring
      _ = (p : Z) * ((-1 : Z) ^ (k - 1) * (k : Z)⁻¹) := by rw [hcast]; ring
  have h2u_p : 2 * u = (p : Z) * ∑ k ∈ Ico 1 p, (-1 : Z) ^ (k - 1) * (k : Z)⁻¹ := by
    rw [h2u_sum, Finset.sum_congr rfl hchoose_term, ← Finset.mul_sum]
  -- Step 3: Split harmonic sums in ZMod p into odd and even terms
  let ψ := ZMod.castHom (show p ∣ p ^ 2 from ⟨p, sq p⟩) (ZMod p)
  have hcast_inv : ∀ k : ℕ, 1 ≤ k → k < p → ψ ((k : Z)⁻¹) = (k : ZMod p)⁻¹ := fun k hk1 hkp => by
    have hu := hunit_lt k hk1 hkp
    have hψ := congrArg ψ hu
    rw [map_mul, map_natCast, map_one] at hψ
    have hkne : (k : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)
      omega
    calc ψ ((k : Z)⁻¹) = (k : ZMod p)⁻¹ * ((k : ZMod p) * ψ ((k : Z)⁻¹)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hkne, one_mul]
      _ = (k : ZMod p)⁻¹ := by rw [hψ, mul_one]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    omega
  have hfull_zero : ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ = 0 := by
    have href : ∑ k ∈ Ico 1 p, ((p - k : ℕ) : ZMod p)⁻¹ = ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ := by
      refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; obtain ⟨h1, h2⟩ := mem_Ico.mp hk; exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ heq; obtain ⟨_, _⟩ := mem_Ico.mp hk₁; obtain ⟨_, _⟩ := mem_Ico.mp hk₂; omega
      · intro j hj; obtain ⟨h1, h2⟩ := mem_Ico.mp hj; exact ⟨p - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have h2s : (2 : ZMod p) * ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹ = 0 := by
      calc (2 : ZMod p) * ∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹
          = (∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹) + (∑ k ∈ Ico 1 p, ((p - k : ℕ) : ZMod p)⁻¹) := by
            rw [href, two_mul]
        _ = ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹ + ((p - k : ℕ) : ZMod p)⁻¹) := (Finset.sum_add_distrib).symm
        _ = ∑ k ∈ Ico 1 p, (0 : ZMod p) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
            have hneg : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
              rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
            rw [hneg, inv_neg, add_neg_cancel]
        _ = 0 := by simp
    exact (mul_eq_zero.mp h2s).resolve_left h2ne
  have hsplit_sum : ∀ f : ℕ → ZMod p,
      ∑ k ∈ Ico 1 p, f k =
        (∑ j ∈ Ico 1 (h + 1), f (2 * j - 1)) + ∑ j ∈ Ico 1 (h + 1), f (2 * j) := by
    intro f
    have hpart : ∑ k ∈ Ico 1 p, f k =
        (∑ k ∈ (Ico 1 p).filter Odd, f k) + ∑ k ∈ (Ico 1 p).filter Even, f k := by
      have hnot : (Ico 1 p).filter Even = (Ico 1 p).filter (fun k => ¬ Odd k) := by
        ext k; simp [Nat.not_odd_iff_even]
      rw [hnot]
      exact (Finset.sum_filter_add_sum_filter_not (Ico 1 p) Odd f).symm
    rw [hpart]
    congr 1
    · refine (Finset.sum_bij (fun j _ => 2 * j - 1) ?_ ?_ ?_ ?_).symm
      · intro j hj; obtain ⟨h1, h2⟩ := mem_Ico.mp hj
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ⟨j - 1, by omega⟩⟩
      · intro j₁ hj₁ j₂ hj₂ heq; obtain ⟨_, _⟩ := mem_Ico.mp hj₁; obtain ⟨_, _⟩ := mem_Ico.mp hj₂; omega
      · intro k hk; obtain ⟨hk_ico, ⟨m, hm⟩⟩ := mem_filter.mp hk; obtain ⟨_, _⟩ := mem_Ico.mp hk_ico
        exact ⟨m + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    · refine (Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_).symm
      · intro j hj; obtain ⟨h1, h2⟩ := mem_Ico.mp hj
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ⟨j, by omega⟩⟩
      · intro j₁ _ j₂ _ heq; omega
      · intro k hk; obtain ⟨hk_ico, ⟨m, hm⟩⟩ := mem_filter.mp hk; obtain ⟨_, _⟩ := mem_Ico.mp hk_ico
        exact ⟨m, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
  have heven_sum : ∑ j ∈ Ico 1 (h + 1), ((2 * j : ℕ) : ZMod p)⁻¹ =
      (2 : ZMod p)⁻¹ * ∑ j ∈ Ico 1 (h + 1), (j : ZMod p)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_inv]
  have hrel1 : (∑ j ∈ Ico 1 (h + 1), ((2 * j - 1 : ℕ) : ZMod p)⁻¹) +
      (2 : ZMod p)⁻¹ * ∑ j ∈ Ico 1 (h + 1), (j : ZMod p)⁻¹ = 0 := by
    rw [← heven_sum, ← hsplit_sum (fun k => (k : ZMod p)⁻¹), hfull_zero]
  have halt_sum : ∑ k ∈ Ico 1 p, (-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹ =
      -(∑ j ∈ Ico 1 (h + 1), (j : ZMod p)⁻¹) := by
    rw [hsplit_sum (fun k => (-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹)]
    have h1 : ∑ j ∈ Ico 1 (h + 1), (-1 : ZMod p) ^ (2 * j - 1 - 1) * ((2 * j - 1 : ℕ) : ZMod p)⁻¹ =
        ∑ j ∈ Ico 1 (h + 1), ((2 * j - 1 : ℕ) : ZMod p)⁻¹ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨h1, _⟩ := mem_Ico.mp hj
      have hev : Even (2 * j - 1 - 1) := ⟨j - 1, by omega⟩
      rw [hev.neg_one_pow, one_mul]
    have h2 : ∑ j ∈ Ico 1 (h + 1), (-1 : ZMod p) ^ (2 * j - 1) * ((2 * j : ℕ) : ZMod p)⁻¹ =
        -((2 : ZMod p)⁻¹ * ∑ j ∈ Ico 1 (h + 1), (j : ZMod p)⁻¹) := by
      rw [← heven_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨h1, _⟩ := mem_Ico.mp hj
      have hoddj : Odd (2 * j - 1) := ⟨j - 1, by omega⟩
      rw [hoddj.neg_one_pow, neg_one_mul]
    rw [h1, h2]
    have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    linear_combination hrel1 - (∑ j ∈ Ico 1 (h + 1), (j : ZMod p)⁻¹) * h2inv
  -- Step 4: Lift both relations back to p * (...) in ZMod (p^2)
  have hp_Hh : (p : Z) * ∑ j ∈ Ico 1 (h + 1), (j : Z)⁻¹ = -2 * u := by
    have hlift : (p : Z) * ∑ k ∈ Ico 1 p, (-1 : Z) ^ (k - 1) * (k : Z)⁻¹ =
        (p : Z) * (-(∑ j ∈ Ico 1 (h + 1), (j : Z)⁻¹)) := by
      apply p_mul_eq_of_castHom p hp
      change ψ (∑ k ∈ Ico 1 p, (-1 : Z) ^ (k - 1) * (k : Z)⁻¹) =
        ψ (-(∑ j ∈ Ico 1 (h + 1), (j : Z)⁻¹))
      rw [map_sum, map_neg, map_sum]
      have hl : ∑ k ∈ Ico 1 p, ψ ((-1 : Z) ^ (k - 1) * (k : Z)⁻¹) =
          ∑ k ∈ Ico 1 p, (-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹ := by
        refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
        rw [map_mul, map_pow, map_neg, map_one, hcast_inv k hk1 hkp]
      have hr : ∑ j ∈ Ico 1 (h + 1), ψ ((j : Z)⁻¹) = ∑ j ∈ Ico 1 (h + 1), (j : ZMod p)⁻¹ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨hj1, hjp⟩ := mem_Ico.mp hj
        exact hcast_inv j hj1 (by omega)
      rw [hl, hr, halt_sum]
    rw [← h2u_p] at hlift
    linear_combination hlift
  have hp_2Oh : 2 * (p : Z) * ∑ j ∈ Ico 1 (h + 1), ((2 * j - 1 : ℕ) : Z)⁻¹ = 2 * u := by
    have hlift : (p : Z) * (2 * ∑ j ∈ Ico 1 (h + 1), ((2 * j - 1 : ℕ) : Z)⁻¹) =
        (p : Z) * (-(∑ j ∈ Ico 1 (h + 1), (j : Z)⁻¹)) := by
      apply p_mul_eq_of_castHom p hp
      change ψ (2 * ∑ j ∈ Ico 1 (h + 1), ((2 * j - 1 : ℕ) : Z)⁻¹) =
        ψ (-(∑ j ∈ Ico 1 (h + 1), (j : Z)⁻¹))
      rw [map_mul, map_ofNat, map_sum, map_neg, map_sum]
      have hl : ∑ j ∈ Ico 1 (h + 1), ψ (((2 * j - 1 : ℕ) : Z)⁻¹) =
          ∑ j ∈ Ico 1 (h + 1), ((2 * j - 1 : ℕ) : ZMod p)⁻¹ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨hj1, hjp⟩ := mem_Ico.mp hj
        exact hcast_inv (2 * j - 1) (by omega) (by omega)
      have hr : ∑ j ∈ Ico 1 (h + 1), ψ ((j : Z)⁻¹) = ∑ j ∈ Ico 1 (h + 1), (j : ZMod p)⁻¹ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨hj1, hjp⟩ := mem_Ico.mp hj
        exact hcast_inv j hj1 (by omega)
      rw [hl, hr]
      have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
      linear_combination 2 * hrel1 - (∑ j ∈ Ico 1 (h + 1), (j : ZMod p)⁻¹) * h2inv
    linear_combination hlift - hp_Hh
  exact ⟨hp_Hh, hp_2Oh⟩

theorem OMA.solution :
    OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro p hp hp5 hp4
  have : Fact p.Prime := ⟨hp⟩
  set Z := ZMod (p ^ 2)
  set h := p / 2
  have hp_eq : 2 * h + 1 = p := by omega
  have heven_h : Even h := ⟨p / 4, by omega⟩
  set u : Z := (2 : Z) ^ (p - 1) - 1
  have h2ne_p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    omega
  have hu_modp : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, sq p⟩) (ZMod p) u = 0 := by
    rw [map_sub, map_one, map_pow, map_ofNat, ZMod.pow_card_sub_one_eq_one h2ne_p, sub_self]
  have hu_sq : u ^ 2 = 0 := by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    rw [← ZMod.natCast_zmod_val u, map_natCast, ZMod.natCast_eq_zero_iff] at hu_modp
    rw [← ZMod.natCast_zmod_val u, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd hu_modp 2
  have hpu : (p : Z) * u = 0 := by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    rw [← ZMod.natCast_zmod_val u, map_natCast, ZMod.natCast_eq_zero_iff] at hu_modp
    rw [← ZMod.natCast_zmod_val u, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact (dvd_of_eq (sq p)).trans (mul_dvd_mul_left p hu_modp)
  have hp2_zero : (p : Z) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hmorley : (centralBinom h : Z) = 1 + 2 * u := by
    have hm := morley h (by rwa [hp_eq])
    have hm' : (centralBinom h : Z) = (-16 : Z) ^ h := by
      have hcast : centralBinom h ≡ (16 ^ h : ℕ) [MOD (2 * h + 1) ^ 2] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat]
        rw [hm, show (-16 : ZMod ((2 * h + 1) ^ 2)) = (-1) * 16 by ring, mul_pow,
          heven_h.neg_one_pow, one_mul]
      rw [hp_eq] at hcast
      have := (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mpr hcast
      push_cast at this
      rw [this, show (-16 : Z) = (-1) * 16 by ring, mul_pow, heven_h.neg_one_pow, one_mul]
    rw [hm']
    have h16 : (-16 : Z) ^ h = (1 + u) ^ 2 := by
      have h1u : (1 + u : Z) = (2 : Z) ^ (p - 1) := by ring
      rw [h1u, ← pow_mul, show (-16 : Z) = (-1) * (2 ^ 4) by norm_num, mul_pow,
        heven_h.neg_one_pow, one_mul, ← pow_mul, show 4 * h = (p - 1) * 2 by omega]
    rw [h16]
    linear_combination hu_sq
  constructor
  · -- Part 1: centralBinom (p + h) ≡ 2 [MOD p^2] → 2 ^ (p - 1) ≡ 1 [MOD p^2]
    intro hcb
    have hcbz : (centralBinom (p + h) : Z) = 2 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mpr hcb
      simpa using this
    have hJac1 : (centralBinom p : Z) = 2 := by
      have h1 := OMA.R_oeis_a246133_R1_H2_R1_H2_R1.cb_pow_modEq_p3 p hp hp5 1 1
      have h2 := h1.of_dvd (pow_dvd_pow p (by decide : 2 ≤ 3))
      have h3 := (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mpr h2
      simpa [centralBinom] using h3
    have hunit_lt : ∀ k : ℕ, 1 ≤ k → k < p → (k : Z) * (k : Z)⁻¹ = 1 := fun k hk1 hkp => by
      have hcop : Nat.Coprime k (p ^ 2) := ((Nat.coprime_of_lt_prime (by omega) hkp hp).symm).pow_right 2
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime k (p ^ 2)).mpr hcop)
    have hstep_p := cb_add_prod_step p h
    have hstep_0 := cb_add_prod_step 0 h
    simp only [zero_add, mul_zero, Nat.centralBinom_zero, mul_one] at hstep_0
    have hstep_pz : ((∏ j ∈ Ico 1 (h + 1), (p + j) : ℕ) : Z) * 2 =
        ((∏ j ∈ Ico 1 (h + 1), (2 * (2 * p + 2 * j - 1)) : ℕ) : Z) * 2 := by
      have := congrArg (Nat.cast : ℕ → Z) hstep_p
      rw [Nat.cast_mul, Nat.cast_mul, hcbz, hJac1] at this
      exact this
    have hL_prod : ((∏ j ∈ Ico 1 (h + 1), (p + j) : ℕ) : Z) =
        ((∏ j ∈ Ico 1 (h + 1), j : ℕ) : Z) * (1 + (p : Z) * ∑ j ∈ Ico 1 (h + 1), (j : Z)⁻¹) := by
      rw [← prod_one_add_of_sq_zero (p : Z) hp2_zero, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      obtain ⟨hj1, hjp⟩ := mem_Ico.mp hj
      rw [Nat.cast_add, mul_add, mul_one, ← mul_assoc, mul_comm (j : Z) (p : Z), mul_assoc,
        hunit_lt j hj1 (by omega), mul_one, add_comm]
    have hR_prod : ((∏ j ∈ Ico 1 (h + 1), (2 * (2 * p + 2 * j - 1)) : ℕ) : Z) =
        ((∏ j ∈ Ico 1 (h + 1), (2 * (2 * j - 1)) : ℕ) : Z) *
          (1 + (2 * (p : Z)) * ∑ j ∈ Ico 1 (h + 1), ((2 * j - 1 : ℕ) : Z)⁻¹) := by
      have h2p2 : (2 * (p : Z)) ^ 2 = 0 := by linear_combination 4 * hp2_zero
      rw [← prod_one_add_of_sq_zero (2 * (p : Z)) h2p2, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      obtain ⟨hj1, hjp⟩ := mem_Ico.mp hj
      have hsub : 2 * p + 2 * j - 1 = 2 * p + (2 * j - 1) := by omega
      rw [hsub, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
      have hinv := hunit_lt (2 * j - 1) (by omega) (by omega)
      linear_combination (2 * (2 * (p : Z))) * hinv.symm
    have h0z : ((∏ j ∈ Ico 1 (h + 1), (2 * (2 * j - 1)) : ℕ) : Z) =
        ((∏ j ∈ Ico 1 (h + 1), j : ℕ) : Z) * (centralBinom h : Z) := by
      have := congrArg (Nat.cast : ℕ → Z) hstep_0.symm
      rw [Nat.cast_mul] at this
      exact this
    have hu_fact : IsUnit ((∏ j ∈ Ico 1 (h + 1), j : ℕ) : Z) := by
      rw [ZMod.isUnit_iff_coprime]
      refine Nat.Coprime.prod_left fun j hj => ?_
      obtain ⟨hj1, hjp⟩ := mem_Ico.mp hj
      exact ((Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm).pow_right 2
    rw [hL_prod, hR_prod, h0z] at hstep_pz
    have hcancel : (1 + (p : Z) * ∑ j ∈ Ico 1 (h + 1), (j : Z)⁻¹) * 2 =
        (centralBinom h : Z) * (1 + 2 * (p : Z) * ∑ j ∈ Ico 1 (h + 1), ((2 * j - 1 : ℕ) : Z)⁻¹) * 2 := by
      apply hu_fact.mul_left_cancel
      linear_combination hstep_pz
    obtain ⟨hp_Hh, hp_2Oh⟩ := lehmer_harmonic p hp hp5
    rw [hp_Hh, hp_2Oh, hmorley] at hcancel
    have h12u : (12 : Z) * u = 0 := by
      linear_combination -hcancel - 8 * hu_sq
    have hu12 : IsUnit (12 : Z) := by
      change IsUnit ((12 : ℕ) : Z)
      rw [ZMod.isUnit_iff_coprime]
      refine ((hp.coprime_iff_not_dvd.mpr ?_).symm).pow_right 2
      intro hd
      have h23 : p ∣ 2 * 2 * 3 := hd
      rcases hp.dvd_mul.mp h23 with h4 | h3
      · rcases hp.dvd_mul.mp h4 with h2 | h2 <;> (have := Nat.le_of_dvd (by decide) h2; omega)
      · have := Nat.le_of_dvd (by decide) h3; omega
    have hu0 : u = 0 := hu12.mul_left_cancel (h12u.trans (mul_zero _).symm)
    have h2eq : ((2 ^ (p - 1) : ℕ) : Z) = ((1 : ℕ) : Z) := by
      push_cast; linear_combination hu0
    exact (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mp h2eq
  · -- Part 2: centralBinom (h * p + 1) ≡ 2 [MOD p^2] → 4 * 2 ^ (p - 1) ≡ 4 + p [MOD p^2]
    intro hcb
    have hcbz : (centralBinom (h * p + 1) : Z) = 2 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mpr hcb
      simpa using this
    have hJac : (centralBinom (h * p) : Z) = (centralBinom h : Z) := by
      have h1 := OMA.R_oeis_a246133_R1_H2_R1_H2_R1.cb_pow_modEq_p3 p hp hp5 1 h
      rw [pow_one, mul_comm] at h1
      exact (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mpr (h1.of_dvd (pow_dvd_pow p (by decide : 2 ≤ 3)))
    have hrec : ((h * p + 1 : ℕ) : Z) * (centralBinom (h * p + 1) : Z) =
        ((2 * (2 * (h * p) + 1) : ℕ) : Z) * (centralBinom (h * p) : Z) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.succ_mul_centralBinom_succ (h * p)]
    rw [hcbz, hJac, hmorley] at hrec
    push_cast at hrec
    have h2hp : 2 * (h : Z) * (p : Z) = -(p : Z) := by
      have h0 : ((2 * h + 1 : ℕ) : Z) * (p : Z) = 0 := by
        rw [hp_eq, ← sq]; exact hp2_zero
      push_cast at h0
      linear_combination h0
    have h8u : (2 : Z) * (4 * u - (p : Z)) = 0 := by
      linear_combination -2 * hrec + (2 - 4 * (1 + 2 * u)) * h2hp + 8 * hpu
    have hu2 : IsUnit (2 : Z) := by
      change IsUnit ((2 : ℕ) : Z)
      rw [ZMod.isUnit_iff_coprime]
      exact ((Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm).pow_right 2
    have h4u : 4 * u - (p : Z) = 0 := hu2.mul_left_cancel (h8u.trans (mul_zero _).symm)
    have hcast : ((4 * 2 ^ (p - 1) : ℕ) : Z) = ((4 + p : ℕ) : Z) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_ofNat]
      linear_combination h4u
    exact (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mp hcast


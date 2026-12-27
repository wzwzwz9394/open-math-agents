import OMAReductions.R_quadratic_two_way_capacity_additive_gaussian_noise_R1
import Mathlib

/-!
# Proof of `quadratic-two-way-capacity-additive-gaussian-noise.R1.H2`

Monotonicity of the two-way entanglement-generation capacity of the additive
Gaussian noise channel: for `0 < x ≤ y < 1`, setting `t₁ = 1 - x`, `t₂ = 1 - y`,
and `s = y - x ≥ 0`, we have `t₁ = t₂ + s` and `Φ_{t₁} = Φ_{t₂} ∘ Φ_s`.

1. **Pure-loss / amplifier decomposition and semigroup identity:** Using
   `Φ_t = A_{1+t} ∘ L_{1/(1+t)}`, exact composition laws for pure loss and
   quantum-limited amplification, and the commutation identity
   `L_η ∘ A_G = A_{G'} ∘ L_{η'}` proved from a two-Vandermonde finite Euler
   polynomial identity and the negative binomial series, we show
   `∑' q, Φ_s(m₁, m₂; q₁, q₂) * Φ_{t₂}(q₁, q₂; p₁, p₂) = Φ_{t₂+s}(m₁, m₂; p₁, p₂)`.
2. **Local-noise simulation on `L²`:** Using trace preservation and unitality of
   `Φ_s` (`noiseInstrument hs`), we define a local Alice instrument simulating
   `Φ_s` before each transmission through `Φ_{t₂}` while keeping the hidden
   environment outcome traced out via `Protocol.alice`.
3. **Density-matrix invariance:** By induction on `Protocol (t₂ + s) d n f`,
   using Bessel bounds for arbitrary `Instrument`s and Fubini/AM-GM domination,
   every protocol at noise `t₁` is simulated at noise `t₂` with identical output
   expectation on density-matrix-equivalent ensembles (in particular on `initial`).
-/

namespace OMA.P_qtw_h2

open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise
open scoped BigOperators

/-! ### Part 1: Binomial, hockey-stick, negative binomial, and Euler–Vandermonde identity -/

lemma hockey_stick (n m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), Nat.choose (n + i) i = Nat.choose (n + m + 1) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + (m + 1) = n + m + 1 := by omega
    rw [h1, show (n + m + 1) + 1 = n + m + 1 + 1 from rfl, Nat.choose_succ_succ (n + m + 1) m, add_comm]

lemma hasSum_choose_mul_pow (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun m : ℕ => (Nat.choose (n + m) m : ℝ) * x ^ m) (((1 - x)⁻¹) ^ (n + 1)) := by
  induction n with
  | zero =>
    simpa [pow_one] using hasSum_geometric_of_lt_one hx0 hx1
  | succ n ih =>
    have hgeo : HasSum (fun j : ℕ => x ^ j) (1 - x)⁻¹ := hasSum_geometric_of_lt_one hx0 hx1
    have hsn : Summable (fun i : ℕ => ‖(Nat.choose (n + i) i : ℝ) * x ^ i‖) := by
      simpa only [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))]
        using ih.summable
    have hsg : Summable (fun j : ℕ => ‖x ^ j‖) := by
      simpa only [Real.norm_of_nonneg (pow_nonneg hx0 _)] using hgeo.summable
    have hsum_eq : (∑' m : ℕ, ∑ i ∈ Finset.range (m + 1),
        ((Nat.choose (n + i) i : ℝ) * x ^ i) * x ^ (m - i)) =
        ((1 - x)⁻¹) ^ (n + 1) * (1 - x)⁻¹ := by
      rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsn hsg, ih.tsum_eq, hgeo.tsum_eq]
    have hsm : Summable (fun m : ℕ => ∑ i ∈ Finset.range (m + 1),
        ((Nat.choose (n + i) i : ℝ) * x ^ i) * x ^ (m - i)) :=
      summable_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity) fun F => by
        let N := F.sup id + 1
        have h1 : ∑ m ∈ F, ∑ i ∈ Finset.range (m + 1),
            ((Nat.choose (n + i) i : ℝ) * x ^ i) * x ^ (m - i) ≤
            ∑ p ∈ Finset.range N ×ˢ Finset.range N,
              ((Nat.choose (n + p.1) p.1 : ℝ) * x ^ p.1) * x ^ p.2 := by
          rw [Finset.sum_sigma']
          calc
            ∑ q ∈ F.sigma (fun m => Finset.range (m + 1)),
                ((Nat.choose (n + q.2) q.2 : ℝ) * x ^ q.2) * x ^ (q.1 - q.2)
                = ∑ p ∈ (F.sigma (fun m => Finset.range (m + 1))).image (fun q => (q.2, q.1 - q.2)),
                    ((Nat.choose (n + p.1) p.1 : ℝ) * x ^ p.1) * x ^ p.2 := by
                  symm
                  refine Finset.sum_image fun ⟨m1, i1⟩ h1 ⟨m2, i2⟩ h2 he => ?_
                  have hi1 : i1 ≤ m1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp h1).2)
                  have hi2 : i2 ≤ m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp h2).2)
                  have hfst : i1 = i2 := (Prod.mk.inj he).1
                  have hsnd : m1 - i1 = m2 - i2 := (Prod.mk.inj he).2
                  exact Sigma.ext (by dsimp only; omega) (heq_of_eq hfst)
            _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N,
                    ((Nat.choose (n + p.1) p.1 : ℝ) * x ^ p.1) * x ^ p.2 := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => by positivity)
                  rcases Finset.mem_image.mp hp with ⟨⟨m, i⟩, hmi, rfl⟩
                  have hmF : m ∈ F := (Finset.mem_sigma.mp hmi).1
                  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hmi).2)
                  have hmN : m < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hmF)
                  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
                    Finset.mem_range.mpr (by dsimp only; omega)⟩
        have h2 : ∑ p ∈ Finset.range N ×ˢ Finset.range N,
            ((Nat.choose (n + p.1) p.1 : ℝ) * x ^ p.1) * x ^ p.2 =
            (∑ i ∈ Finset.range N, (Nat.choose (n + i) i : ℝ) * x ^ i) *
              (∑ j ∈ Finset.range N, x ^ j) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only
          exact (Finset.mul_sum _ _ _).symm
        calc
          _ ≤ _ := h1
          _ = _ := h2
          _ ≤ ((1 - x)⁻¹) ^ (n + 1) * (1 - x)⁻¹ :=
            mul_le_mul (ih.tsum_eq ▸ ih.summable.sum_le_tsum _ fun _ _ => by positivity)
              (hgeo.tsum_eq ▸ hgeo.summable.sum_le_tsum _ fun _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity)
              (by positivity)
    have hmul : HasSum (fun m : ℕ => ∑ i ∈ Finset.range (m + 1),
        ((Nat.choose (n + i) i : ℝ) * x ^ i) * x ^ (m - i))
        (((1 - x)⁻¹) ^ (n + 1) * (1 - x)⁻¹) := hsum_eq ▸ hsm.hasSum
    have hterm : ∀ m : ℕ,
        (∑ i ∈ Finset.range (m + 1), ((Nat.choose (n + i) i : ℝ) * x ^ i) * x ^ (m - i)) =
        (Nat.choose (n + 1 + m) m : ℝ) * x ^ m := by
      intro m
      calc
        ∑ i ∈ Finset.range (m + 1), ((Nat.choose (n + i) i : ℝ) * x ^ i) * x ^ (m - i)
            = ∑ i ∈ Finset.range (m + 1), (Nat.choose (n + i) i : ℝ) * x ^ m := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
        _ = (∑ i ∈ Finset.range (m + 1), (Nat.choose (n + i) i : ℝ)) * x ^ m :=
              (Finset.sum_mul _ _ _).symm
        _ = (Nat.choose (n + m + 1) m : ℝ) * x ^ m := by
              exact congrArg (fun k : ℕ => (k : ℝ) * x ^ m) (hockey_stick n m) |> fun h => by
                simpa only [Nat.cast_sum] using h
        _ = (Nat.choose (n + 1 + m) m : ℝ) * x ^ m := by
              rw [show n + 1 + m = n + m + 1 by omega]
    simpa only [hterm, ← pow_succ, add_assoc] using hmul

lemma choose_mul_choose_eq (a b c : ℕ) (hcb : c ≤ b) (hba : b ≤ a) :
    Nat.choose a b * Nat.choose b c = Nat.choose a c * Nat.choose (a - c) (b - c) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hba
  have h2 := Nat.choose_mul_factorial_mul_factorial hcb
  have h3 := Nat.choose_mul_factorial_mul_factorial (le_trans hcb hba)
  have h4 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hba c)
  rw [show a - c - (b - c) = a - b by omega] at h4
  have hpos : 0 < Nat.factorial c * Nat.factorial (b - c) * Nat.factorial (a - b) := by positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc
    a.choose b * b.choose c * (c.factorial * (b - c).factorial * (a - b).factorial)
        = a.choose b * (b.choose c * c.factorial * (b - c).factorial) * (a - b).factorial := by ring
    _ = a.choose b * b.factorial * (a - b).factorial := by rw [h2]
    _ = a.factorial := h1
    _ = a.choose c * c.factorial * (a - c).factorial := h3.symm
    _ = a.choose c * c.factorial * ((a - c).choose (b - c) * (b - c).factorial * (a - b).factorial) := by rw [h4]
    _ = a.choose c * (a - c).choose (b - c) * (c.factorial * (b - c).factorial * (a - b).factorial) := by ring

lemma vandermonde_mid (a b d l : ℕ) :
    Nat.choose (a + d + l) l * Nat.choose (b + d + l) (d + l) =
    ∑ k ∈ Finset.range (a + 1),
      if k ≤ l then Nat.choose a k * Nat.choose (b + d + k) b * Nat.choose (b + d + l) (l - k)
      else 0 := by
  have hvd : Nat.choose (a + d + l) l =
      ∑ k ∈ Finset.range (a + 1), Nat.choose a k * Nat.choose (d + l) (d + k) := by
    have h1 := Nat.add_choose_eq a (d + l) (a + d)
    have hsym_l : Nat.choose (a + d + l) l = Nat.choose (a + (d + l)) (a + d) := by
      rw [show a + (d + l) = a + d + l by omega]
      calc
        Nat.choose (a + d + l) l = Nat.choose (a + d + l) (a + d + l - (a + d)) := by congr 1; omega
        _ = Nat.choose (a + d + l) (a + d) := Nat.choose_symm (by omega)
    rw [hsym_l, h1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsub :
        ∑ i ∈ Finset.range (a + d + 1), Nat.choose a i * Nat.choose (d + l) (a + d - i) =
        ∑ i ∈ Finset.range (a + 1), Nat.choose a i * Nat.choose (d + l) (a + d - i) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
      have hgt : a < i := by
        have := Finset.mem_range.not.mp hi
        omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hsub, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hrev : a + 1 - 1 - k = a - k := by omega
    rw [hrev, Nat.choose_symm hka, show a + d - (a - k) = d + k by omega]
  rw [hvd, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hkl : k ≤ l
  · rw [if_pos hkl, mul_assoc, mul_assoc]
    congr 1
    have h1 : Nat.choose (b + d + l) (d + l) * Nat.choose (d + l) (d + k) =
        Nat.choose (b + d + l) (d + k) * Nat.choose (b + l - k) (l - k) := by
      have := choose_mul_choose_eq (b + d + l) (d + l) (d + k) (by omega) (by omega)
      rw [show b + d + l - (d + k) = b + l - k by omega,
          show d + l - (d + k) = l - k by omega] at this
      exact this
    have h2 : Nat.choose (b + d + l) (d + k) * Nat.choose (b + l - k) (l - k) =
        Nat.choose (b + d + l) (b + d + k) * Nat.choose (b + d + k) b := by
      have ha : Nat.choose (b + d + l) (b + d + k) * Nat.choose (b + d + k) (d + k) =
          Nat.choose (b + d + l) (d + k) * Nat.choose (b + l - k) b := by
        have := choose_mul_choose_eq (b + d + l) (b + d + k) (d + k) (by omega) (by omega)
        rw [show b + d + l - (d + k) = b + l - k by omega,
            show b + d + k - (d + k) = b by omega] at this
        exact this
      have hs1 : Nat.choose (b + d + k) (d + k) = Nat.choose (b + d + k) b :=
        Nat.choose_symm_of_eq_add (by omega)
      have hs2 : Nat.choose (b + l - k) b = Nat.choose (b + l - k) (l - k) :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [hs1, hs2] at ha
      exact ha.symm
    have hs3 : Nat.choose (b + d + l) (b + d + k) = Nat.choose (b + d + l) (l - k) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [mul_comm (Nat.choose (d + l) (d + k)), h1, h2, hs3, mul_comm]
  · rw [if_neg hkl, Nat.choose_eq_zero_of_lt (show d + l < d + k by omega), mul_zero, zero_mul]

lemma finite_euler_poly (a b s : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (a + 1),
      (Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * x ^ k * (1 - x) ^ (a - k) =
    ∑ j ∈ Finset.range (min a b + 1),
      (Nat.choose a j : ℝ) * (Nat.choose s (b - j) : ℝ) * x ^ j := by
  have h1 : ∀ k ∈ Finset.range (a + 1),
      (Nat.choose (s + k) b : ℝ) =
      ∑ j ∈ Finset.range (a + 1),
        if j ≤ b then (Nat.choose s (b - j) : ℝ) * (Nat.choose k j : ℝ) else 0 := by
    intro k hk
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hvd := Nat.add_choose_eq s k b
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hvd
    have hcast : (Nat.choose (s + k) b : ℝ) =
        ∑ i ∈ Finset.range (b + 1), (Nat.choose s i : ℝ) * (Nat.choose k (b - i) : ℝ) := by
      exact_mod_cast hvd
    rw [hcast, ← Finset.sum_range_reflect]
    have h2 : ∑ j ∈ Finset.range (b + 1), (Nat.choose s (b - j) : ℝ) * (Nat.choose k j : ℝ) =
        ∑ j ∈ Finset.range (a + 1),
          if j ≤ b then (Nat.choose s (b - j) : ℝ) * (Nat.choose k j : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have hset : (Finset.range (a + 1)).filter (fun j => j ≤ b) =
          Finset.range (min a b + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hset]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjm => ?_
      have hgt : a < j := by
        have := Finset.mem_range.mp hj
        have := Finset.mem_range.not.mp hjm
        omega
      simp [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hka hgt)]
    rw [← h2]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hrev : b + 1 - 1 - j = b - j := by omega
    rw [hrev, show b - (b - j) = j by omega]
  calc
    ∑ k ∈ Finset.range (a + 1),
        (Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * x ^ k * (1 - x) ^ (a - k)
        = ∑ k ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (a + 1),
            if j ≤ b then
              (Nat.choose s (b - j) : ℝ) *
                ((Nat.choose a k : ℝ) * (Nat.choose k j : ℝ) * x ^ k * (1 - x) ^ (a - k))
            else 0 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [h1 k hk, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
    _ = ∑ j ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (a + 1),
            if j ≤ b then
              (Nat.choose s (b - j) : ℝ) *
                ((Nat.choose a k : ℝ) * (Nat.choose k j : ℝ) * x ^ k * (1 - x) ^ (a - k))
            else 0 := Finset.sum_comm
    _ = ∑ j ∈ Finset.range (a + 1),
          if j ≤ b then (Nat.choose a j : ℝ) * (Nat.choose s (b - j) : ℝ) * x ^ j else 0 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          by_cases hjb : j ≤ b
          · simp only [hjb, ↓reduceIte]
            rw [← Finset.mul_sum]
            have hbin : ∑ k ∈ Finset.range (a + 1),
                (Nat.choose a k : ℝ) * (Nat.choose k j : ℝ) * x ^ k * (1 - x) ^ (a - k) =
                (Nat.choose a j : ℝ) * x ^ j := by
              have hdrop : ∑ k ∈ Finset.range (a + 1),
                  (Nat.choose a k : ℝ) * (Nat.choose k j : ℝ) * x ^ k * (1 - x) ^ (a - k) =
                  ∑ r ∈ Finset.range (a - j + 1),
                    (Nat.choose a (j + r) : ℝ) * (Nat.choose (j + r) j : ℝ) *
                      x ^ (j + r) * (1 - x) ^ (a - (j + r)) := by
                have hsplit : ∑ k ∈ Finset.range (a + 1),
                    (Nat.choose a k : ℝ) * (Nat.choose k j : ℝ) * x ^ k * (1 - x) ^ (a - k) =
                    ∑ k ∈ Finset.Ico j (a + 1),
                      (Nat.choose a k : ℝ) * (Nat.choose k j : ℝ) * x ^ k * (1 - x) ^ (a - k) := by
                  symm
                  refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
                    fun k hk hkj => ?_
                  have hlt : k < j := by
                    have h1 := Finset.mem_range.mp hk
                    have h2 := Finset.mem_Ico.not.mp hkj
                    omega
                  simp [Nat.choose_eq_zero_of_lt hlt]
                rw [hsplit]
                refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
                · intro k hk
                  have := Finset.mem_Ico.mp hk
                  exact Finset.mem_range.mpr (by omega)
                · intro k1 hk1 k2 hk2 he
                  have h1 := (Finset.mem_Ico.mp hk1).1
                  have h2 := (Finset.mem_Ico.mp hk2).1
                  omega
                · intro r hr
                  have := Finset.mem_range.mp hr
                  exact ⟨j + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro k hk
                  have hjk := (Finset.mem_Ico.mp hk).1
                  rw [show j + (k - j) = k by omega]
              rw [hdrop]
              have hsimp : ∑ r ∈ Finset.range (a - j + 1),
                  (Nat.choose a (j + r) : ℝ) * (Nat.choose (j + r) j : ℝ) *
                    x ^ (j + r) * (1 - x) ^ (a - (j + r)) =
                  ((Nat.choose a j : ℝ) * x ^ j) *
                    ∑ r ∈ Finset.range (a - j + 1),
                      x ^ r * (1 - x) ^ (a - j - r) * (Nat.choose (a - j) r : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r hr => ?_
                have hra : r ≤ a - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                have hc : (Nat.choose a (j + r) : ℝ) * (Nat.choose (j + r) j : ℝ) =
                    (Nat.choose a j : ℝ) * (Nat.choose (a - j) r : ℝ) := by
                  have := choose_mul_choose_eq a (j + r) j (by omega) (by omega)
                  rw [show j + r - j = r by omega] at this
                  exact_mod_cast this
                rw [hc, pow_add, show a - (j + r) = a - j - r by omega]
                ring
              rw [hsimp, ← add_pow x (1 - x) (a - j), show x + (1 - x) = 1 by ring, one_pow, mul_one]
            rw [hbin]; ring
          · simp [hjb]
    _ = ∑ j ∈ Finset.range (min a b + 1),
          (Nat.choose a j : ℝ) * (Nat.choose s (b - j) : ℝ) * x ^ j := by
          rw [← Finset.sum_filter]
          have hset : (Finset.range (a + 1)).filter (fun j => j ≤ b) =
              Finset.range (min a b + 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hset]

lemma euler_negbin_identity (a b d : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun l : ℕ => (Nat.choose (a + d + l) l : ℝ) * (Nat.choose (b + d + l) (d + l) : ℝ) * x ^ l)
      (((1 - x)⁻¹) ^ (a + b + d + 1) *
        ∑ j ∈ Finset.range (min a b + 1),
          (Nat.choose a j : ℝ) * (Nat.choose (b + d) (b - j) : ℝ) * x ^ j) := by
  let s : ℕ := b + d
  have h1mx : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  have hk_sum : ∀ k ∈ Finset.range (a + 1),
      HasSum (fun l : ℕ =>
        if k ≤ l then
          (Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * (Nat.choose (s + l) (l - k) : ℝ) * x ^ l
        else 0)
      (((1 - x)⁻¹) ^ (a + s + 1) *
        ((Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * x ^ k * (1 - x) ^ (a - k))) := by
    intro k hk
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnb : HasSum (fun m : ℕ => (Nat.choose (s + k + m) m : ℝ) * x ^ m)
        (((1 - x)⁻¹) ^ (s + k + 1)) :=
      hasSum_choose_mul_pow (s + k) hx0 hx1
    have hscaled : HasSum (fun m : ℕ =>
        ((Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * x ^ k) *
          ((Nat.choose (s + k + m) m : ℝ) * x ^ m))
        (((Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * x ^ k) *
          ((1 - x)⁻¹) ^ (s + k + 1)) :=
      hnb.mul_left _
    have hval : ((Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * x ^ k) *
          ((1 - x)⁻¹) ^ (s + k + 1) =
        ((1 - x)⁻¹) ^ (a + s + 1) *
          ((Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * x ^ k * (1 - x) ^ (a - k)) := by
      have hexp : a + s + 1 = (s + k + 1) + (a - k) := by omega
      have hcancel : (1 - x)⁻¹ ^ (a - k) * (1 - x) ^ (a - k) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ h1mx, one_pow]
      calc
        ((Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * x ^ k) * (1 - x)⁻¹ ^ (s + k + 1)
            = ((Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * x ^ k) *
                (1 - x)⁻¹ ^ (s + k + 1) * ((1 - x)⁻¹ ^ (a - k) * (1 - x) ^ (a - k)) := by
              rw [hcancel, mul_one]
        _ = (1 - x)⁻¹ ^ (a + s + 1) *
              ((Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * x ^ k * (1 - x) ^ (a - k)) := by
              rw [hexp, pow_add]; ring
    rw [hval] at hscaled
    have hinj : Function.Injective (fun m : ℕ => k + m) := fun _ _ h => by dsimp only at h; omega
    have hshift : HasSum (fun l : ℕ =>
        if k ≤ l then
          ((Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * x ^ k) *
            ((Nat.choose (s + k + (l - k)) (l - k) : ℝ) * x ^ (l - k))
        else 0)
        (((1 - x)⁻¹) ^ (a + s + 1) *
          ((Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * x ^ k * (1 - x) ^ (a - k))) := by
      rw [← hinj.hasSum_iff]
      · refine hscaled.congr_fun fun m => ?_
        simp only [Function.comp_apply, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
      · intro l hl
        have hlt : l < k := by
          by_contra hge
          push Not at hge
          exact hl ⟨l - k, Nat.add_sub_cancel' hge⟩
        simp [not_le_of_gt hlt]
    refine hshift.congr_fun fun l => ?_
    by_cases hkl : k ≤ l
    · simp only [hkl, ↓reduceIte]
      have h1 : s + k + (l - k) = s + l := by omega
      have h2 : x ^ k * x ^ (l - k) = x ^ l := by rw [← pow_add, Nat.add_sub_cancel' hkl]
      rw [h1, ← h2]; ring
    · simp [hkl]
  have hsum := hasSum_sum hk_sum
  rw [← Finset.mul_sum, finite_euler_poly a b s x] at hsum
  have haeq : a + s + 1 = a + b + d + 1 := by dsimp [s]; omega
  rw [haeq] at hsum
  refine hsum.congr_fun fun l => ?_
  have hvm : (Nat.choose (a + d + l) l : ℝ) * (Nat.choose (s + l) (d + l) : ℝ) =
      ∑ k ∈ Finset.range (a + 1),
        if k ≤ l then
          (Nat.choose a k : ℝ) * (Nat.choose (s + k) b : ℝ) * (Nat.choose (s + l) (l - k) : ℝ)
        else 0 := by
    have := vandermonde_mid a b d l
    have hcast : ((Nat.choose (a + d + l) l * Nat.choose (b + d + l) (d + l) : ℕ) : ℝ) =
        ((∑ k ∈ Finset.range (a + 1),
          if k ≤ l then Nat.choose a k * Nat.choose (b + d + k) b * Nat.choose (b + d + l) (l - k)
          else 0 : ℕ) : ℝ) := by exact_mod_cast this
    simpa only [s, Nat.cast_mul, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero] using hcast
  rw [hvm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-! ### Part 2: Pure-loss `L_η`, amplifier `A_G`, and additive Gaussian noise `Φ_t` -/

noncomputable def lossElem (η : ℝ) (m1 m2 l : ℕ) : ℝ :=
  if l ≤ m1 ∧ l ≤ m2 then
    Real.sqrt ((Nat.choose m1 l : ℝ) * (Nat.choose m2 l : ℝ)) *
      (Real.sqrt η) ^ (m1 + m2 - 2 * l) * (1 - η) ^ l
  else 0

noncomputable def ampElem (G : ℝ) (m1 m2 g : ℕ) : ℝ :=
  Real.sqrt ((Nat.choose (m1 + g) g : ℝ) * (Nat.choose (m2 + g) g : ℝ)) *
    (Real.sqrt G)⁻¹ ^ (m1 + m2 + 2) * (1 - G⁻¹) ^ g

noncomputable def phiElem (t : ℝ) (m1 m2 p1 p2 : ℕ) : ℝ :=
  if (p1 : ℤ) - m1 = (p2 : ℤ) - m2 then
    ∑ l ∈ Finset.range (min m1 m2 + 1),
      if m1 ≤ p1 + l then
        coefficient t l (p1 + l - m1) (m1 - l) * coefficient t l (p1 + l - m1) (m2 - l)
      else 0
  else 0

lemma lossElem_nonneg {η : ℝ} (_hη0 : 0 ≤ η) (hη1 : η ≤ 1) (m1 m2 l : ℕ) :
    0 ≤ lossElem η m1 m2 l := by
  unfold lossElem; split_ifs
  · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)) (pow_nonneg (by linarith) _)
  · exact le_rfl

lemma ampElem_nonneg {G : ℝ} (hG : 1 ≤ G) (m1 m2 g : ℕ) :
    0 ≤ ampElem G m1 m2 g := by
  unfold ampElem
  have h1 : 0 ≤ 1 - G⁻¹ := by linarith [inv_le_one_of_one_le₀ hG]
  positivity

lemma coefficient_nonneg {t : ℝ} (l g k : ℕ) : 0 ≤ coefficient t l g k :=
  Real.sqrt_nonneg _

lemma coefficient_mul_eq {t : ℝ} (ht : 0 ≤ t) (l g k1 k2 : ℕ) :
    coefficient t l g k1 * coefficient t l g k2 =
    Real.sqrt ((Nat.choose (k1 + l) l : ℝ) * (Nat.choose (k1 + g) g : ℝ) *
      (Nat.choose (k2 + l) l : ℝ) * (Nat.choose (k2 + g) g : ℝ)) *
      t ^ (l + g) / (1 + t) ^ (k1 + k2 + l + g + 1) := by
  have h1t : 0 < 1 + t := by linarith
  unfold coefficient
  rw [← Real.sqrt_mul (by positivity)]
  have heq :
      ((Nat.choose (k1 + l) l : ℝ) * Nat.choose (k1 + g) g * t ^ (l + g) /
          (1 + t) ^ (2 * k1 + l + g + 1)) *
      ((Nat.choose (k2 + l) l : ℝ) * Nat.choose (k2 + g) g * t ^ (l + g) /
          (1 + t) ^ (2 * k2 + l + g + 1)) =
      ((Nat.choose (k1 + l) l : ℝ) * Nat.choose (k1 + g) g *
        Nat.choose (k2 + l) l * Nat.choose (k2 + g) g) *
      (t ^ (l + g) / (1 + t) ^ (k1 + k2 + l + g + 1)) ^ 2 := by
    rw [div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, ← pow_add]
    have hpow : 2 * k1 + l + g + 1 + (2 * k2 + l + g + 1) = (k1 + k2 + l + g + 1) * 2 := by omega
    rw [hpow]; ring
  rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

lemma loss_mul_amp_eq_coeff {t : ℝ} (ht : 0 ≤ t) (m1 m2 l g : ℕ) (hl1 : l ≤ m1) (hl2 : l ≤ m2) :
    lossElem (1 + t)⁻¹ m1 m2 l * ampElem (1 + t) (m1 - l) (m2 - l) g =
    coefficient t l g (m1 - l) * coefficient t l g (m2 - l) := by
  have h1t : 0 < 1 + t := by linarith
  unfold lossElem ampElem
  rw [if_pos ⟨hl1, hl2⟩, coefficient_mul_eq ht l g (m1 - l) (m2 - l)]
  have h1m : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1t.ne']; ring
  have hk1 : m1 - l + l = m1 := Nat.sub_add_cancel hl1
  have hk2 : m2 - l + l = m2 := Nat.sub_add_cancel hl2
  rw [hk1, hk2, h1m, Real.sqrt_inv]
  have hsq : Real.sqrt ((Nat.choose m1 l : ℝ) * Nat.choose m2 l) *
      Real.sqrt ((Nat.choose (m1 - l + g) g : ℝ) * Nat.choose (m2 - l + g) g) =
      Real.sqrt ((Nat.choose m1 l : ℝ) * Nat.choose (m1 - l + g) g *
        Nat.choose m2 l * Nat.choose (m2 - l + g) g) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hp_sqrt : (Real.sqrt (1 + t))⁻¹ ^ (m1 + m2 - 2 * l) *
      (Real.sqrt (1 + t))⁻¹ ^ (m1 - l + (m2 - l) + 2) =
      ((1 + t) ^ (m1 - l + (m2 - l) + 1))⁻¹ := by
    rw [← pow_add]
    have he : m1 + m2 - 2 * l + (m1 - l + (m2 - l) + 2) = 2 * (m1 - l + (m2 - l) + 1) := by omega
    rw [he, pow_mul, inv_pow, Real.sq_sqrt h1t.le, inv_pow]
  calc
    Real.sqrt ((Nat.choose m1 l : ℝ) * Nat.choose m2 l) *
        (Real.sqrt (1 + t))⁻¹ ^ (m1 + m2 - 2 * l) * (t / (1 + t)) ^ l *
        (Real.sqrt ((Nat.choose (m1 - l + g) g : ℝ) * Nat.choose (m2 - l + g) g) *
          (Real.sqrt (1 + t))⁻¹ ^ (m1 - l + (m2 - l) + 2) * (t / (1 + t)) ^ g)
        = (Real.sqrt ((Nat.choose m1 l : ℝ) * Nat.choose m2 l) *
            Real.sqrt ((Nat.choose (m1 - l + g) g : ℝ) * Nat.choose (m2 - l + g) g)) *
          ((Real.sqrt (1 + t))⁻¹ ^ (m1 + m2 - 2 * l) *
            (Real.sqrt (1 + t))⁻¹ ^ (m1 - l + (m2 - l) + 2)) *
          ((t / (1 + t)) ^ l * (t / (1 + t)) ^ g) := by ring
    _ = Real.sqrt ((Nat.choose m1 l : ℝ) * Nat.choose (m1 - l + g) g *
            Nat.choose m2 l * Nat.choose (m2 - l + g) g) *
          ((1 + t) ^ (m1 - l + (m2 - l) + 1))⁻¹ * (t / (1 + t)) ^ (l + g) := by
          rw [hsq, hp_sqrt, ← pow_add]
    _ = Real.sqrt ((Nat.choose m1 l : ℝ) * Nat.choose (m1 - l + g) g *
            Nat.choose m2 l * Nat.choose (m2 - l + g) g) *
          t ^ (l + g) / (1 + t) ^ (m1 - l + (m2 - l) + l + g + 1) := by
          rw [div_pow]
          have hadd : (1 + t) ^ (m1 - l + (m2 - l) + 1) * (1 + t) ^ (l + g) =
              (1 + t) ^ (m1 - l + (m2 - l) + l + g + 1) := by
            rw [← pow_add]; congr 1; omega
          field_simp [h1t.ne']
          rw [mul_assoc, ← hadd]; ring

lemma phiElem_eq_amp_loss {t : ℝ} (ht : 0 ≤ t) (m1 m2 p1 p2 : ℕ) :
    phiElem t m1 m2 p1 p2 =
    if (p1 : ℤ) - m1 = (p2 : ℤ) - m2 then
      ∑ l ∈ Finset.range (min m1 m2 + 1),
        if m1 ≤ p1 + l then
          lossElem (1 + t)⁻¹ m1 m2 l * ampElem (1 + t) (m1 - l) (m2 - l) (p1 + l - m1)
        else 0
    else 0 := by
  unfold phiElem
  split_ifs with hd
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hmin : l ≤ min m1 m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    split_ifs with hle
    · exact (loss_mul_amp_eq_coeff ht m1 m2 l (p1 + l - m1) (le_trans hmin (min_le_left _ _))
        (le_trans hmin (min_le_right _ _))).symm
    · rfl
  · rfl

lemma loss_comp {η1 η2 : ℝ} (hη1 : 0 ≤ η1) (_hη2 : 0 ≤ η2) (m1 m2 l : ℕ) :
    ∑ l1 ∈ Finset.range (l + 1),
      lossElem η1 m1 m2 l1 * lossElem η2 (m1 - l1) (m2 - l1) (l - l1) =
    lossElem (η1 * η2) m1 m2 l := by
  by_cases hlm : l ≤ m1 ∧ l ≤ m2
  · rcases hlm with ⟨hm1, hm2⟩
    unfold lossElem
    rw [if_pos ⟨hm1, hm2⟩]
    have hterm : ∀ l1 ∈ Finset.range (l + 1),
        (if l1 ≤ m1 ∧ l1 ≤ m2 then
          Real.sqrt ((Nat.choose m1 l1 : ℝ) * Nat.choose m2 l1) *
            (Real.sqrt η1) ^ (m1 + m2 - 2 * l1) * (1 - η1) ^ l1
        else 0) *
        (if l - l1 ≤ m1 - l1 ∧ l - l1 ≤ m2 - l1 then
          Real.sqrt ((Nat.choose (m1 - l1) (l - l1) : ℝ) * Nat.choose (m2 - l1) (l - l1)) *
            (Real.sqrt η2) ^ (m1 - l1 + (m2 - l1) - 2 * (l - l1)) * (1 - η2) ^ (l - l1)
        else 0) =
        (Real.sqrt ((Nat.choose m1 l : ℝ) * Nat.choose m2 l) *
          (Real.sqrt (η1 * η2)) ^ (m1 + m2 - 2 * l)) *
        ((1 - η1) ^ l1 * (η1 * (1 - η2)) ^ (l - l1) * (Nat.choose l l1 : ℝ)) := by
      intro l1 hl1
      have hll : l1 ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl1)
      rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
      have hc1 : (Nat.choose m1 l1 : ℝ) * (Nat.choose (m1 - l1) (l - l1) : ℝ) =
          (Nat.choose m1 l : ℝ) * (Nat.choose l l1 : ℝ) := by
        exact_mod_cast (choose_mul_choose_eq m1 l l1 hll hm1).symm
      have hc2 : (Nat.choose m2 l1 : ℝ) * (Nat.choose (m2 - l1) (l - l1) : ℝ) =
          (Nat.choose m2 l : ℝ) * (Nat.choose l l1 : ℝ) := by
        exact_mod_cast (choose_mul_choose_eq m2 l l1 hll hm2).symm
      have hsq : Real.sqrt ((Nat.choose m1 l1 : ℝ) * Nat.choose m2 l1) *
          Real.sqrt ((Nat.choose (m1 - l1) (l - l1) : ℝ) * Nat.choose (m2 - l1) (l - l1)) =
          Real.sqrt ((Nat.choose m1 l : ℝ) * Nat.choose m2 l) * (Nat.choose l l1 : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        have : (Nat.choose m1 l1 : ℝ) * Nat.choose m2 l1 *
            ((Nat.choose (m1 - l1) (l - l1) : ℝ) * Nat.choose (m2 - l1) (l - l1)) =
            ((Nat.choose m1 l : ℝ) * Nat.choose m2 l) * ((Nat.choose l l1 : ℝ) ^ 2) := by
          calc
            _ = ((Nat.choose m1 l1 : ℝ) * Nat.choose (m1 - l1) (l - l1)) *
                ((Nat.choose m2 l1 : ℝ) * Nat.choose (m2 - l1) (l - l1)) := by ring
            _ = ((Nat.choose m1 l : ℝ) * Nat.choose l l1) *
                ((Nat.choose m2 l : ℝ) * Nat.choose l l1) := by rw [hc1, hc2]
            _ = _ := by ring
        rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]
      have hp1 : (Real.sqrt η1) ^ (m1 + m2 - 2 * l1) =
          (Real.sqrt η1) ^ (m1 + m2 - 2 * l) * η1 ^ (l - l1) := by
        have he : m1 + m2 - 2 * l1 = (m1 + m2 - 2 * l) + 2 * (l - l1) := by omega
        rw [he, pow_add, pow_mul, Real.sq_sqrt hη1]
      have hp2 : m1 - l1 + (m2 - l1) - 2 * (l - l1) = m1 + m2 - 2 * l := by omega
      rw [hp1, hp2, Real.sqrt_mul hη1, mul_pow, mul_pow]
      calc
        Real.sqrt ((Nat.choose m1 l1 : ℝ) * Nat.choose m2 l1) *
            ((Real.sqrt η1) ^ (m1 + m2 - 2 * l) * η1 ^ (l - l1)) * (1 - η1) ^ l1 *
            (Real.sqrt ((Nat.choose (m1 - l1) (l - l1) : ℝ) * Nat.choose (m2 - l1) (l - l1)) *
              (Real.sqrt η2) ^ (m1 + m2 - 2 * l) * (1 - η2) ^ (l - l1))
            = (Real.sqrt ((Nat.choose m1 l1 : ℝ) * Nat.choose m2 l1) *
                Real.sqrt ((Nat.choose (m1 - l1) (l - l1) : ℝ) * Nat.choose (m2 - l1) (l - l1))) *
              ((Real.sqrt η1) ^ (m1 + m2 - 2 * l) * (Real.sqrt η2) ^ (m1 + m2 - 2 * l)) *
              ((1 - η1) ^ l1 * (η1 ^ (l - l1) * (1 - η2) ^ (l - l1))) := by ring
        _ = (Real.sqrt ((Nat.choose m1 l : ℝ) * Nat.choose m2 l) * Nat.choose l l1) *
              ((Real.sqrt η1) ^ (m1 + m2 - 2 * l) * (Real.sqrt η2) ^ (m1 + m2 - 2 * l)) *
              ((1 - η1) ^ l1 * (η1 ^ (l - l1) * (1 - η2) ^ (l - l1))) := by rw [hsq]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow (1 - η1) (η1 * (1 - η2)) l,
      show (1 - η1) + η1 * (1 - η2) = 1 - η1 * η2 by ring]
  · unfold lossElem
    rw [if_neg hlm]
    refine Finset.sum_eq_zero fun l1 hl1 => ?_
    have hll : l1 ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl1)
    by_cases h1 : l1 ≤ m1 ∧ l1 ≤ m2
    · rw [if_pos h1, if_neg (by omega), mul_zero]
    · rw [if_neg h1, zero_mul]

lemma amp_comp {G1 G2 : ℝ} (hG1 : 0 < G1) (hG2 : 0 < G2) (m1 m2 g : ℕ) :
    ∑ g1 ∈ Finset.range (g + 1),
      ampElem G1 m1 m2 g1 * ampElem G2 (m1 + g1) (m2 + g1) (g - g1) =
    ampElem (G1 * G2) m1 m2 g := by
  unfold ampElem
  have hterm : ∀ g1 ∈ Finset.range (g + 1),
      Real.sqrt ((Nat.choose (m1 + g1) g1 : ℝ) * Nat.choose (m2 + g1) g1) *
        (Real.sqrt G1)⁻¹ ^ (m1 + m2 + 2) * (1 - G1⁻¹) ^ g1 *
      (Real.sqrt ((Nat.choose (m1 + g1 + (g - g1)) (g - g1) : ℝ) *
          Nat.choose (m2 + g1 + (g - g1)) (g - g1)) *
        (Real.sqrt G2)⁻¹ ^ (m1 + g1 + (m2 + g1) + 2) * (1 - G2⁻¹) ^ (g - g1)) =
      (Real.sqrt ((Nat.choose (m1 + g) g : ℝ) * Nat.choose (m2 + g) g) *
        (Real.sqrt (G1 * G2))⁻¹ ^ (m1 + m2 + 2)) *
      ((G2⁻¹ * (1 - G1⁻¹)) ^ g1 * (1 - G2⁻¹) ^ (g - g1) * (Nat.choose g g1 : ℝ)) := by
    intro g1 hg1
    have hgg : g1 ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg1)
    have ha1 : m1 + g1 + (g - g1) = m1 + g := by omega
    have ha2 : m2 + g1 + (g - g1) = m2 + g := by omega
    rw [ha1, ha2]
    have hc1 : (Nat.choose (m1 + g1) g1 : ℝ) * (Nat.choose (m1 + g) (g - g1) : ℝ) =
        (Nat.choose (m1 + g) g : ℝ) * (Nat.choose g g1 : ℝ) := by
      have hfac : Nat.choose (m1 + g) g * Nat.choose g g1 =
          Nat.choose (m1 + g) (g - g1) * Nat.choose (m1 + g1) g1 := by
        have hsym : Nat.choose g g1 = Nat.choose g (g - g1) := (Nat.choose_symm hgg).symm
        rw [hsym, choose_mul_choose_eq (m1 + g) g (g - g1) (by omega) (by omega),
            show m1 + g - (g - g1) = m1 + g1 by omega, show g - (g - g1) = g1 by omega]
      exact_mod_cast (by rw [mul_comm]; exact hfac.symm)
    have hc2 : (Nat.choose (m2 + g1) g1 : ℝ) * (Nat.choose (m2 + g) (g - g1) : ℝ) =
        (Nat.choose (m2 + g) g : ℝ) * (Nat.choose g g1 : ℝ) := by
      have hfac : Nat.choose (m2 + g) g * Nat.choose g g1 =
          Nat.choose (m2 + g) (g - g1) * Nat.choose (m2 + g1) g1 := by
        have hsym : Nat.choose g g1 = Nat.choose g (g - g1) := (Nat.choose_symm hgg).symm
        rw [hsym, choose_mul_choose_eq (m2 + g) g (g - g1) (by omega) (by omega),
            show m2 + g - (g - g1) = m2 + g1 by omega, show g - (g - g1) = g1 by omega]
      exact_mod_cast (by rw [mul_comm]; exact hfac.symm)
    have hsq : Real.sqrt ((Nat.choose (m1 + g1) g1 : ℝ) * Nat.choose (m2 + g1) g1) *
        Real.sqrt ((Nat.choose (m1 + g) (g - g1) : ℝ) * Nat.choose (m2 + g) (g - g1)) =
        Real.sqrt ((Nat.choose (m1 + g) g : ℝ) * Nat.choose (m2 + g) g) * (Nat.choose g g1 : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      have : (Nat.choose (m1 + g1) g1 : ℝ) * Nat.choose (m2 + g1) g1 *
          ((Nat.choose (m1 + g) (g - g1) : ℝ) * Nat.choose (m2 + g) (g - g1)) =
          ((Nat.choose (m1 + g) g : ℝ) * Nat.choose (m2 + g) g) * ((Nat.choose g g1 : ℝ) ^ 2) := by
        calc
          _ = ((Nat.choose (m1 + g1) g1 : ℝ) * Nat.choose (m1 + g) (g - g1)) *
              ((Nat.choose (m2 + g1) g1 : ℝ) * Nat.choose (m2 + g) (g - g1)) := by ring
          _ = ((Nat.choose (m1 + g) g : ℝ) * Nat.choose g g1) *
              ((Nat.choose (m2 + g) g : ℝ) * Nat.choose g g1) := by rw [hc1, hc2]
          _ = _ := by ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]
    have hp2 : (Real.sqrt G2)⁻¹ ^ (m1 + g1 + (m2 + g1) + 2) =
        (Real.sqrt G2)⁻¹ ^ (m1 + m2 + 2) * G2⁻¹ ^ g1 := by
      have he : m1 + g1 + (m2 + g1) + 2 = (m1 + m2 + 2) + 2 * g1 := by omega
      have hsqG2 : (Real.sqrt G2)⁻¹ ^ 2 = G2⁻¹ := by rw [inv_pow, Real.sq_sqrt hG2.le]
      rw [he, pow_add, pow_mul, hsqG2]
    rw [hp2, Real.sqrt_mul hG1.le, mul_inv, mul_pow, mul_pow]
    calc
      Real.sqrt ((Nat.choose (m1 + g1) g1 : ℝ) * Nat.choose (m2 + g1) g1) *
          (Real.sqrt G1)⁻¹ ^ (m1 + m2 + 2) * (1 - G1⁻¹) ^ g1 *
          (Real.sqrt ((Nat.choose (m1 + g) (g - g1) : ℝ) * Nat.choose (m2 + g) (g - g1)) *
            ((Real.sqrt G2)⁻¹ ^ (m1 + m2 + 2) * G2⁻¹ ^ g1) * (1 - G2⁻¹) ^ (g - g1))
          = (Real.sqrt ((Nat.choose (m1 + g1) g1 : ℝ) * Nat.choose (m2 + g1) g1) *
              Real.sqrt ((Nat.choose (m1 + g) (g - g1) : ℝ) * Nat.choose (m2 + g) (g - g1))) *
            ((Real.sqrt G1)⁻¹ ^ (m1 + m2 + 2) * (Real.sqrt G2)⁻¹ ^ (m1 + m2 + 2)) *
            ((G2⁻¹ ^ g1 * (1 - G1⁻¹) ^ g1) * (1 - G2⁻¹) ^ (g - g1)) := by ring
      _ = (Real.sqrt ((Nat.choose (m1 + g) g : ℝ) * Nat.choose (m2 + g) g) * Nat.choose g g1) *
            ((Real.sqrt G1)⁻¹ ^ (m1 + m2 + 2) * (Real.sqrt G2)⁻¹ ^ (m1 + m2 + 2)) *
            ((G2⁻¹ ^ g1 * (1 - G1⁻¹) ^ g1) * (1 - G2⁻¹) ^ (g - g1)) := by rw [hsq]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow (G2⁻¹ * (1 - G1⁻¹)) (1 - G2⁻¹) g]
  congr 2
  field_simp [hG1.ne', hG2.ne']
  ring

private lemma sqrt_fac_lhs (a b d l : ℕ) :
    Real.sqrt ((Nat.choose (a + l + d) (l + d) : ℝ) * Nat.choose (b + l + d) (l + d)) *
      Real.sqrt ((Nat.choose (a + l + d) l : ℝ) * Nat.choose (b + l + d) l) =
    Real.sqrt ((Nat.factorial (a + d) : ℝ) * Nat.factorial b /
        ((Nat.factorial a : ℝ) * Nat.factorial (b + d))) *
      ((Nat.choose (a + d + l) l : ℝ) * (Nat.choose (b + d + l) (d + l) : ℝ)) := by
  rw [← Real.sqrt_mul (by positivity)]
  have h1 : (Nat.choose (a + l + d) (l + d) : ℝ) * (Nat.factorial (l + d) : ℝ) *
      (Nat.factorial a : ℝ) = (Nat.factorial (a + l + d) : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show l + d ≤ a + l + d by omega)
    rw [show a + l + d - (l + d) = a by omega] at this
    exact_mod_cast this
  have h2 : (Nat.choose (b + l + d) (l + d) : ℝ) * (Nat.factorial (l + d) : ℝ) *
      (Nat.factorial b : ℝ) = (Nat.factorial (b + l + d) : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show l + d ≤ b + l + d by omega)
    rw [show b + l + d - (l + d) = b by omega] at this
    exact_mod_cast this
  have h3 : (Nat.choose (a + l + d) l : ℝ) * (Nat.factorial l : ℝ) *
      (Nat.factorial (a + d) : ℝ) = (Nat.factorial (a + l + d) : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show l ≤ a + l + d by omega)
    rw [show a + l + d - l = a + d by omega] at this
    exact_mod_cast this
  have h4 : (Nat.choose (b + l + d) l : ℝ) * (Nat.factorial l : ℝ) *
      (Nat.factorial (b + d) : ℝ) = (Nat.factorial (b + l + d) : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show l ≤ b + l + d by omega)
    rw [show b + l + d - l = b + d by omega] at this
    exact_mod_cast this
  have hsq :
      (Nat.choose (a + l + d) (l + d) : ℝ) * Nat.choose (b + l + d) (l + d) *
        ((Nat.choose (a + l + d) l : ℝ) * Nat.choose (b + l + d) l) =
      ((Nat.factorial (a + d) : ℝ) * Nat.factorial b /
          ((Nat.factorial a : ℝ) * Nat.factorial (b + d))) *
        ((Nat.choose (a + d + l) l : ℝ) * (Nat.choose (b + d + l) (d + l) : ℝ)) ^ 2 := by
    have hae : a + d + l = a + l + d := by omega
    have hbe : b + d + l = b + l + d := by omega
    have hde : d + l = l + d := by omega
    rw [hae, hbe, hde]
    have hfa : (Nat.factorial a : ℝ) ≠ 0 := by positivity
    have hfb : (Nat.factorial b : ℝ) ≠ 0 := by positivity
    have hfad : (Nat.factorial (a + d) : ℝ) ≠ 0 := by positivity
    have hfbd : (Nat.factorial (b + d) : ℝ) ≠ 0 := by positivity
    have hfl : (Nat.factorial l : ℝ) ≠ 0 := by positivity
    have hfld : (Nat.factorial (l + d) : ℝ) ≠ 0 := by positivity
    have hc1 : (Nat.choose (a + l + d) (l + d) : ℝ) =
        Nat.factorial (a + l + d) / (Nat.factorial (l + d) * Nat.factorial a) := by
      field_simp [hfld, hfa]; linarith [h1]
    have hc2 : (Nat.choose (b + l + d) (l + d) : ℝ) =
        Nat.factorial (b + l + d) / (Nat.factorial (l + d) * Nat.factorial b) := by
      field_simp [hfld, hfb]; linarith [h2]
    have hc3 : (Nat.choose (a + l + d) l : ℝ) =
        Nat.factorial (a + l + d) / (Nat.factorial l * Nat.factorial (a + d)) := by
      field_simp [hfl, hfad]; linarith [h3]
    have hc4 : (Nat.choose (b + l + d) l : ℝ) =
        Nat.factorial (b + l + d) / (Nat.factorial l * Nat.factorial (b + d)) := by
      field_simp [hfl, hfbd]; linarith [h4]
    rw [hc1, hc2, hc3, hc4]
    field_simp [hfa, hfb, hfad, hfbd, hfl, hfld]
  rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private lemma sqrt_fac_rhs (a b d j : ℕ) (hja : j ≤ a) (hjb : j ≤ b) :
    Real.sqrt ((Nat.choose a j : ℝ) * Nat.choose b j) *
      Real.sqrt ((Nat.choose (a - j + (j + d)) (j + d) : ℝ) *
        Nat.choose (b - j + (j + d)) (j + d)) =
    Real.sqrt ((Nat.factorial (a + d) : ℝ) * Nat.factorial b /
        ((Nat.factorial a : ℝ) * Nat.factorial (b + d))) *
      ((Nat.choose a j : ℝ) * (Nat.choose (b + d) (b - j) : ℝ)) := by
  rw [← Real.sqrt_mul (by positivity)]
  rw [show a - j + (j + d) = a + d by omega, show b - j + (j + d) = b + d by omega]
  have hfa : (Nat.factorial a : ℝ) ≠ 0 := by positivity
  have hfb : (Nat.factorial b : ℝ) ≠ 0 := by positivity
  have hfad : (Nat.factorial (a + d) : ℝ) ≠ 0 := by positivity
  have hfbd : (Nat.factorial (b + d) : ℝ) ≠ 0 := by positivity
  have hfj : (Nat.factorial j : ℝ) ≠ 0 := by positivity
  have hfjd : (Nat.factorial (j + d) : ℝ) ≠ 0 := by positivity
  have hfaj : (Nat.factorial (a - j) : ℝ) ≠ 0 := by positivity
  have hfbj : (Nat.factorial (b - j) : ℝ) ≠ 0 := by positivity
  have h1 : (Nat.choose a j : ℝ) = Nat.factorial a / (Nat.factorial j * Nat.factorial (a - j)) := by
    have := Nat.choose_mul_factorial_mul_factorial hja
    field_simp [hfj, hfaj]; exact_mod_cast this
  have h2 : (Nat.choose b j : ℝ) = Nat.factorial b / (Nat.factorial j * Nat.factorial (b - j)) := by
    have := Nat.choose_mul_factorial_mul_factorial hjb
    field_simp [hfj, hfbj]; exact_mod_cast this
  have h3 : (Nat.choose (a + d) (j + d) : ℝ) =
      Nat.factorial (a + d) / (Nat.factorial (j + d) * Nat.factorial (a - j)) := by
    have := Nat.choose_mul_factorial_mul_factorial (show j + d ≤ a + d by omega)
    rw [show a + d - (j + d) = a - j by omega] at this
    field_simp [hfjd, hfaj]; exact_mod_cast this
  have h4 : (Nat.choose (b + d) (j + d) : ℝ) =
      Nat.factorial (b + d) / (Nat.factorial (j + d) * Nat.factorial (b - j)) := by
    have := Nat.choose_mul_factorial_mul_factorial (show j + d ≤ b + d by omega)
    rw [show b + d - (j + d) = b - j by omega] at this
    field_simp [hfjd, hfbj]; exact_mod_cast this
  have h5 : (Nat.choose (b + d) (b - j) : ℝ) =
      Nat.factorial (b + d) / (Nat.factorial (b - j) * Nat.factorial (j + d)) := by
    have := Nat.choose_mul_factorial_mul_factorial (show b - j ≤ b + d by omega)
    rw [show b + d - (b - j) = j + d by omega] at this
    field_simp [hfbj, hfjd]; exact_mod_cast this
  have hsq :
      (Nat.choose a j : ℝ) * Nat.choose b j *
        ((Nat.choose (a + d) (j + d) : ℝ) * Nat.choose (b + d) (j + d)) =
      ((Nat.factorial (a + d) : ℝ) * Nat.factorial b /
          ((Nat.factorial a : ℝ) * Nat.factorial (b + d))) *
        ((Nat.choose a j : ℝ) * (Nat.choose (b + d) (b - j) : ℝ)) ^ 2 := by
    rw [h1, h2, h3, h4, h5]
    field_simp [hfa, hfb, hfad, hfbd, hfj, hfjd, hfaj, hfbj]
  rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma loss_amp_comm_le {η G : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hG : 1 ≤ G) (a b d : ℕ) :
    let G' := 1 + η * (G - 1)
    let η' := η * G / G'
    HasSum (fun l : ℕ => ampElem G a b (l + d) * lossElem η (a + l + d) (b + l + d) l)
      (∑ j ∈ Finset.range (min a b + 1), lossElem η' a b j * ampElem G' (a - j) (b - j) (j + d)) := by
  intro G' η'
  have hG0 : 0 < G := by linarith
  have hG'0 : 0 < G' := by dsimp [G']; nlinarith
  let x : ℝ := (1 - η) * (1 - G⁻¹)
  have hx0 : 0 ≤ x := mul_nonneg (by linarith) (by linarith [inv_le_one_of_one_le₀ hG])
  have hx1 : x < 1 := by
    have h1 : 1 - η < 1 := by linarith
    have h2 : 1 - G⁻¹ < 1 := by linarith [inv_pos.mpr hG0]
    have h3 : 0 ≤ 1 - G⁻¹ := by linarith [inv_le_one_of_one_le₀ hG]
    nlinarith
  have h1mx : 1 - x = G' / G := by dsimp [x, G']; field_simp [hG0.ne']; ring
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx1
  let P : ℝ := Real.sqrt ((Nat.factorial (a + d) : ℝ) * Nat.factorial b /
      ((Nat.factorial a : ℝ) * Nat.factorial (b + d))) *
    (Real.sqrt η) ^ (a + b + 2 * d) * (Real.sqrt G)⁻¹ ^ (a + b + 2) * (1 - G⁻¹) ^ d
  have heul := (euler_negbin_identity a b d hx0 hx1).mul_left P
  have hlhs : ∀ l : ℕ,
      P * ((Nat.choose (a + d + l) l : ℝ) * (Nat.choose (b + d + l) (d + l) : ℝ) * x ^ l) =
      ampElem G a b (l + d) * lossElem η (a + l + d) (b + l + d) l := by
    intro l
    unfold ampElem lossElem
    rw [if_pos ⟨by omega, by omega⟩, show a + l + d + (b + l + d) - 2 * l = a + b + 2 * d by omega]
    calc
      P * ((Nat.choose (a + d + l) l : ℝ) * (Nat.choose (b + d + l) (d + l) : ℝ) * x ^ l)
          = (Real.sqrt ((Nat.factorial (a + d) : ℝ) * Nat.factorial b /
                ((Nat.factorial a : ℝ) * Nat.factorial (b + d))) *
              ((Nat.choose (a + d + l) l : ℝ) * (Nat.choose (b + d + l) (d + l) : ℝ))) *
            (Real.sqrt η) ^ (a + b + 2 * d) * (Real.sqrt G)⁻¹ ^ (a + b + 2) *
            ((1 - G⁻¹) ^ d * ((1 - η) ^ l * (1 - G⁻¹) ^ l)) := by
            dsimp [P, x]; rw [mul_pow]; ring
      _ = (Real.sqrt ((Nat.choose (a + l + d) (l + d) : ℝ) * Nat.choose (b + l + d) (l + d)) *
              Real.sqrt ((Nat.choose (a + l + d) l : ℝ) * Nat.choose (b + l + d) l)) *
            (Real.sqrt η) ^ (a + b + 2 * d) * (Real.sqrt G)⁻¹ ^ (a + b + 2) *
            ((1 - G⁻¹) ^ (l + d) * (1 - η) ^ l) := by
            rw [← sqrt_fac_lhs a b d l, pow_add]; ring
      _ = _ := by ring
  have hrhs :
      P * (((1 - x)⁻¹) ^ (a + b + d + 1) *
        ∑ j ∈ Finset.range (min a b + 1),
          (Nat.choose a j : ℝ) * (Nat.choose (b + d) (b - j) : ℝ) * x ^ j) =
      ∑ j ∈ Finset.range (min a b + 1), lossElem η' a b j * ampElem G' (a - j) (b - j) (j + d) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hmin : j ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hja : j ≤ a := le_trans hmin (min_le_left _ _)
    have hjb : j ≤ b := le_trans hmin (min_le_right _ _)
    unfold lossElem ampElem
    rw [if_pos ⟨hja, hjb⟩]
    have hη'_eq : η' = η / (1 - x) := by dsimp [η']; rw [h1mx]; field_simp [hG0.ne', hG'0.ne']
    have hG'_eq : G' = G * (1 - x) := by rw [h1mx]; field_simp [hG0.ne']
    have h1mη' : 1 - η' = (1 - η) * G⁻¹ / (1 - x) := by
      rw [h1mx, eq_div_iff (div_pos hG'0 hG0).ne']
      calc
        (1 - η') * (G' / G) = (G' - η' * G') / G := by ring
        _ = (G' - η * G) / G := by rw [show η' * G' = η * G from div_mul_cancel₀ _ hG'0.ne']
        _ = (1 - η) / G := by dsimp [G']; ring
        _ = (1 - η) * G⁻¹ := div_eq_mul_inv _ _
    have h1mG' : 1 - G'⁻¹ = (1 - G⁻¹) * η / (1 - x) := by
      rw [h1mx, eq_div_iff (div_pos hG'0 hG0).ne']
      calc
        (1 - G'⁻¹) * (G' / G) = (G' - G'⁻¹ * G') / G := by ring
        _ = (G' - 1) / G := by rw [inv_mul_cancel₀ hG'0.ne']
        _ = η * (G - 1) / G := by dsimp [G']; ring
        _ = (1 - G⁻¹) * η := by field_simp [hG0.ne']
    have hsq_η' : (Real.sqrt η') ^ (a + b - 2 * j) * (Real.sqrt G')⁻¹ ^ (a - j + (b - j) + 2) *
        (1 - η') ^ j * (1 - G'⁻¹) ^ (j + d) =
        (Real.sqrt η) ^ (a + b + 2 * d) * (Real.sqrt G)⁻¹ ^ (a + b + 2) *
          (1 - G⁻¹) ^ d * (1 - x)⁻¹ ^ (a + b + d + 1) * x ^ j := by
      rw [h1mη', h1mG', hη'_eq, hG'_eq,
          Real.sqrt_div hη0.le, div_pow, Real.sqrt_mul hG0.le, mul_inv, mul_pow,
          div_pow, mul_pow, div_pow, mul_pow]
      have hsη : (Real.sqrt η) ^ (a + b - 2 * j) * η ^ (j + d) =
          (Real.sqrt η) ^ (a + b + 2 * d) := by
        have : η ^ (j + d) = (Real.sqrt η) ^ (2 * (j + d)) := by rw [pow_mul, Real.sq_sqrt hη0.le]
        rw [this, ← pow_add]; congr 1; omega
      have hsG : (Real.sqrt G)⁻¹ ^ (a - j + (b - j) + 2) * G⁻¹ ^ j =
          (Real.sqrt G)⁻¹ ^ (a + b + 2) := by
        have hsqG : (Real.sqrt G)⁻¹ ^ 2 = G⁻¹ := by rw [inv_pow, Real.sq_sqrt hG0.le]
        have : G⁻¹ ^ j = (Real.sqrt G)⁻¹ ^ (2 * j) := by rw [pow_mul, hsqG]
        rw [this, ← pow_add]; congr 1; omega
      have hxpow : (1 - η) ^ j * (1 - G⁻¹) ^ (j + d) = (1 - G⁻¹) ^ d * x ^ j := by
        dsimp [x]; rw [mul_pow, pow_add]; ring
      have hc1 : (Real.sqrt (1 - x))⁻¹ ^ (a + b - 2 * j) *
          (Real.sqrt (1 - x))⁻¹ ^ (a - j + (b - j) + 2) = (1 - x)⁻¹ ^ (a + b - 2 * j + 1) := by
        rw [← pow_add, show a + b - 2 * j + (a - j + (b - j) + 2) =
          2 * (a + b - 2 * j + 1) by omega, pow_mul, inv_pow, Real.sq_sqrt h1mx_pos.le]
      have hdiv : ∀ (u v : ℝ) (k : ℕ), u / v ^ k = u * v⁻¹ ^ k := fun u v k => by
        rw [div_eq_mul_inv, inv_pow]
      simp only [hdiv]
      calc
        ((Real.sqrt η) ^ (a + b - 2 * j) * (Real.sqrt (1 - x))⁻¹ ^ (a + b - 2 * j)) *
            ((Real.sqrt G)⁻¹ ^ (a - j + (b - j) + 2) * (Real.sqrt (1 - x))⁻¹ ^ (a - j + (b - j) + 2)) *
            ((1 - η) ^ j * G⁻¹ ^ j * (1 - x)⁻¹ ^ j) *
            ((1 - G⁻¹) ^ (j + d) * η ^ (j + d) * (1 - x)⁻¹ ^ (j + d))
            = ((Real.sqrt η) ^ (a + b - 2 * j) * η ^ (j + d)) *
              ((Real.sqrt G)⁻¹ ^ (a - j + (b - j) + 2) * G⁻¹ ^ j) *
              ((1 - η) ^ j * (1 - G⁻¹) ^ (j + d)) *
              (((Real.sqrt (1 - x))⁻¹ ^ (a + b - 2 * j) *
                (Real.sqrt (1 - x))⁻¹ ^ (a - j + (b - j) + 2)) *
                (1 - x)⁻¹ ^ j * (1 - x)⁻¹ ^ (j + d)) := by ring
        _ = (Real.sqrt η) ^ (a + b + 2 * d) * (Real.sqrt G)⁻¹ ^ (a + b + 2) *
              ((1 - G⁻¹) ^ d * x ^ j) * (1 - x)⁻¹ ^ (a + b + d + 1) := by
              rw [hsη, hsG, hxpow, hc1, ← pow_add, ← pow_add]
              congr 2; omega
        _ = _ := by ring
    calc
      P * (1 - x)⁻¹ ^ (a + b + d + 1) *
          ((Nat.choose a j : ℝ) * (Nat.choose (b + d) (b - j) : ℝ) * x ^ j)
          = (Real.sqrt ((Nat.factorial (a + d) : ℝ) * Nat.factorial b /
                ((Nat.factorial a : ℝ) * Nat.factorial (b + d))) *
              ((Nat.choose a j : ℝ) * (Nat.choose (b + d) (b - j) : ℝ))) *
            ((Real.sqrt η) ^ (a + b + 2 * d) * (Real.sqrt G)⁻¹ ^ (a + b + 2) *
              (1 - G⁻¹) ^ d * (1 - x)⁻¹ ^ (a + b + d + 1) * x ^ j) := by
            dsimp [P]; ring
      _ = (Real.sqrt ((Nat.choose a j : ℝ) * Nat.choose b j) *
              Real.sqrt ((Nat.choose (a - j + (j + d)) (j + d) : ℝ) *
                Nat.choose (b - j + (j + d)) (j + d))) *
            ((Real.sqrt η') ^ (a + b - 2 * j) * (Real.sqrt G')⁻¹ ^ (a - j + (b - j) + 2) *
              (1 - η') ^ j * (1 - G'⁻¹) ^ (j + d)) := by
            rw [← sqrt_fac_rhs a b d j hja hjb, ← hsq_η']
      _ = _ := by ring
  rw [hrhs] at heul
  exact heul.congr_fun fun l => (hlhs l).symm

lemma loss_amp_comm_ge {η G : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hG : 1 ≤ G) (p1 p2 e : ℕ) :
    let G' := 1 + η * (G - 1)
    let η' := η * G / G'
    HasSum (fun g : ℕ => ampElem G (p1 + e) (p2 + e) g * lossElem η (p1 + e + g) (p2 + e + g) (g + e))
      (∑ j ∈ Finset.range (min p1 p2 + 1), lossElem η' (p1 + e) (p2 + e) (j + e) * ampElem G' (p1 - j) (p2 - j) j) := by
  intro G' η'
  have hG0 : 0 < G := by linarith
  have hG'0 : 0 < G' := by dsimp [G']; nlinarith
  have hfac_lhs : ∀ g : ℕ,
      ampElem G (p1 + e) (p2 + e) g * lossElem η (p1 + e + g) (p2 + e + g) (g + e) =
      ((1 - η) ^ e * (Real.sqrt G)⁻¹ ^ (2 * e)) *
        (Real.sqrt ((Nat.choose (p1 + e + g) g : ℝ) * Nat.choose (p2 + e + g) g) *
          Real.sqrt ((Nat.choose (p1 + e + g) (g + e) : ℝ) * Nat.choose (p2 + e + g) (g + e)) *
          (Real.sqrt η) ^ (p1 + p2) * (Real.sqrt G)⁻¹ ^ (p1 + p2 + 2) *
          ((1 - η) * (1 - G⁻¹)) ^ g) := by
    intro g
    unfold ampElem lossElem
    rw [if_pos ⟨by omega, by omega⟩, show p1 + e + g + (p2 + e + g) - 2 * (g + e) = p1 + p2 by omega,
        show p1 + e + (p2 + e) + 2 = (p1 + p2 + 2) + 2 * e by omega,
        pow_add (Real.sqrt G)⁻¹, pow_add (1 - η), mul_pow]
    ring
  let x : ℝ := (1 - η) * (1 - G⁻¹)
  have hx0 : 0 ≤ x := mul_nonneg (by linarith) (by linarith [inv_le_one_of_one_le₀ hG])
  have hx1 : x < 1 := by
    have h1 : 1 - η < 1 := by linarith
    have h2 : 1 - G⁻¹ < 1 := by linarith [inv_pos.mpr hG0]
    have h3 : 0 ≤ 1 - G⁻¹ := by linarith [inv_le_one_of_one_le₀ hG]
    nlinarith
  have h1mx : 1 - x = G' / G := by dsimp [x, G']; field_simp [hG0.ne']; ring
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx1
  let P : ℝ := Real.sqrt ((Nat.factorial (p1 + e) : ℝ) * Nat.factorial p2 /
      ((Nat.factorial p1 : ℝ) * Nat.factorial (p2 + e))) *
    (Real.sqrt η) ^ (p1 + p2) * (Real.sqrt G)⁻¹ ^ (p1 + p2 + 2 * e + 2) * (1 - η) ^ e
  have heul := (euler_negbin_identity p1 p2 e hx0 hx1).mul_left P
  have hlhs : ∀ g : ℕ,
      P * ((Nat.choose (p1 + e + g) g : ℝ) * (Nat.choose (p2 + e + g) (e + g) : ℝ) * x ^ g) =
      ampElem G (p1 + e) (p2 + e) g * lossElem η (p1 + e + g) (p2 + e + g) (g + e) := by
    intro g
    rw [hfac_lhs g]
    have hsq := sqrt_fac_lhs p1 p2 e g
    rw [show p1 + g + e = p1 + e + g by omega, show p2 + g + e = p2 + e + g by omega] at hsq
    calc
      P * ((Nat.choose (p1 + e + g) g : ℝ) * (Nat.choose (p2 + e + g) (e + g) : ℝ) * x ^ g)
          = (Real.sqrt ((Nat.factorial (p1 + e) : ℝ) * Nat.factorial p2 /
                ((Nat.factorial p1 : ℝ) * Nat.factorial (p2 + e))) *
              ((Nat.choose (p1 + e + g) g : ℝ) * (Nat.choose (p2 + e + g) (e + g) : ℝ))) *
            (Real.sqrt η) ^ (p1 + p2) * (Real.sqrt G)⁻¹ ^ (p1 + p2 + 2 * e + 2) *
            (1 - η) ^ e * x ^ g := by dsimp [P]; ring
      _ = (Real.sqrt ((Nat.choose (p1 + e + g) (g + e) : ℝ) * Nat.choose (p2 + e + g) (g + e)) *
              Real.sqrt ((Nat.choose (p1 + e + g) g : ℝ) * Nat.choose (p2 + e + g) g)) *
            (Real.sqrt η) ^ (p1 + p2) *
            ((Real.sqrt G)⁻¹ ^ (p1 + p2 + 2) * (Real.sqrt G)⁻¹ ^ (2 * e)) *
            (1 - η) ^ e * x ^ g := by
            rw [← hsq, ← pow_add, show p1 + p2 + 2 + 2 * e = p1 + p2 + 2 * e + 2 by omega]
      _ = _ := by dsimp [x]; ring
  have hrhs :
      P * (((1 - x)⁻¹) ^ (p1 + p2 + e + 1) *
        ∑ j ∈ Finset.range (min p1 p2 + 1),
          (Nat.choose p1 j : ℝ) * (Nat.choose (p2 + e) (p2 - j) : ℝ) * x ^ j) =
      ∑ j ∈ Finset.range (min p1 p2 + 1),
        lossElem η' (p1 + e) (p2 + e) (j + e) * ampElem G' (p1 - j) (p2 - j) j := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hmin : j ≤ min p1 p2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjp1 : j ≤ p1 := le_trans hmin (min_le_left _ _)
    have hjp2 : j ≤ p2 := le_trans hmin (min_le_right _ _)
    unfold lossElem ampElem
    rw [if_pos ⟨by omega, by omega⟩, show p1 + e + (p2 + e) - 2 * (j + e) = p1 + p2 - 2 * j by omega]
    have hη'_eq : η' = η / (1 - x) := by dsimp [η']; rw [h1mx]; field_simp [hG0.ne', hG'0.ne']
    have hG'_eq : G' = G * (1 - x) := by rw [h1mx]; field_simp [hG0.ne']
    have h1mη' : 1 - η' = (1 - η) * G⁻¹ / (1 - x) := by
      rw [h1mx, eq_div_iff (div_pos hG'0 hG0).ne']
      calc
        (1 - η') * (G' / G) = (G' - η' * G') / G := by ring
        _ = (G' - η * G) / G := by rw [show η' * G' = η * G from div_mul_cancel₀ _ hG'0.ne']
        _ = (1 - η) / G := by dsimp [G']; ring
        _ = (1 - η) * G⁻¹ := div_eq_mul_inv _ _
    have h1mG' : 1 - G'⁻¹ = (1 - G⁻¹) * η / (1 - x) := by
      rw [h1mx, eq_div_iff (div_pos hG'0 hG0).ne']
      calc
        (1 - G'⁻¹) * (G' / G) = (G' - G'⁻¹ * G') / G := by ring
        _ = (G' - 1) / G := by rw [inv_mul_cancel₀ hG'0.ne']
        _ = η * (G - 1) / G := by dsimp [G']; ring
        _ = (1 - G⁻¹) * η := by field_simp [hG0.ne']
    have hsq := sqrt_fac_rhs p1 p2 e j hjp1 hjp2
    rw [show p1 - j + (j + e) = p1 + e by omega, show p2 - j + (j + e) = p2 + e by omega] at hsq
    have hpow : (Real.sqrt η') ^ (p1 + p2 - 2 * j) * (Real.sqrt G')⁻¹ ^ (p1 - j + (p2 - j) + 2) *
        (1 - η') ^ (j + e) * (1 - G'⁻¹) ^ j =
        (Real.sqrt η) ^ (p1 + p2) * (Real.sqrt G)⁻¹ ^ (p1 + p2 + 2 * e + 2) *
          (1 - η) ^ e * (1 - x)⁻¹ ^ (p1 + p2 + e + 1) * x ^ j := by
      rw [h1mη', h1mG', hη'_eq, hG'_eq,
          Real.sqrt_div hη0.le, div_pow, Real.sqrt_mul hG0.le, mul_inv, mul_pow,
          div_pow, mul_pow, div_pow, mul_pow]
      have hsη : (Real.sqrt η) ^ (p1 + p2 - 2 * j) * η ^ j = (Real.sqrt η) ^ (p1 + p2) := by
        have : η ^ j = (Real.sqrt η) ^ (2 * j) := by rw [pow_mul, Real.sq_sqrt hη0.le]
        rw [this, ← pow_add]; congr 1; omega
      have hsG : (Real.sqrt G)⁻¹ ^ (p1 - j + (p2 - j) + 2) * G⁻¹ ^ (j + e) =
          (Real.sqrt G)⁻¹ ^ (p1 + p2 + 2 * e + 2) := by
        have hsqG : (Real.sqrt G)⁻¹ ^ 2 = G⁻¹ := by rw [inv_pow, Real.sq_sqrt hG0.le]
        have : G⁻¹ ^ (j + e) = (Real.sqrt G)⁻¹ ^ (2 * (j + e)) := by rw [pow_mul, hsqG]
        rw [this, ← pow_add]; congr 1; omega
      have hxpow : (1 - η) ^ (j + e) * (1 - G⁻¹) ^ j = (1 - η) ^ e * x ^ j := by
        dsimp [x]; rw [mul_pow, pow_add]; ring
      have hc1 : (Real.sqrt (1 - x))⁻¹ ^ (p1 + p2 - 2 * j) *
          (Real.sqrt (1 - x))⁻¹ ^ (p1 - j + (p2 - j) + 2) = (1 - x)⁻¹ ^ (p1 + p2 - 2 * j + 1) := by
        rw [← pow_add, show p1 + p2 - 2 * j + (p1 - j + (p2 - j) + 2) =
          2 * (p1 + p2 - 2 * j + 1) by omega, pow_mul, inv_pow, Real.sq_sqrt h1mx_pos.le]
      have hdiv : ∀ (u v : ℝ) (k : ℕ), u / v ^ k = u * v⁻¹ ^ k := fun u v k => by
        rw [div_eq_mul_inv, inv_pow]
      simp only [hdiv]
      calc
        ((Real.sqrt η) ^ (p1 + p2 - 2 * j) * (Real.sqrt (1 - x))⁻¹ ^ (p1 + p2 - 2 * j)) *
            ((Real.sqrt G)⁻¹ ^ (p1 - j + (p2 - j) + 2) * (Real.sqrt (1 - x))⁻¹ ^ (p1 - j + (p2 - j) + 2)) *
            ((1 - η) ^ (j + e) * G⁻¹ ^ (j + e) * (1 - x)⁻¹ ^ (j + e)) *
            ((1 - G⁻¹) ^ j * η ^ j * (1 - x)⁻¹ ^ j)
            = ((Real.sqrt η) ^ (p1 + p2 - 2 * j) * η ^ j) *
              ((Real.sqrt G)⁻¹ ^ (p1 - j + (p2 - j) + 2) * G⁻¹ ^ (j + e)) *
              ((1 - η) ^ (j + e) * (1 - G⁻¹) ^ j) *
              (((Real.sqrt (1 - x))⁻¹ ^ (p1 + p2 - 2 * j) *
                (Real.sqrt (1 - x))⁻¹ ^ (p1 - j + (p2 - j) + 2)) *
                (1 - x)⁻¹ ^ (j + e) * (1 - x)⁻¹ ^ j) := by ring
        _ = (Real.sqrt η) ^ (p1 + p2) * (Real.sqrt G)⁻¹ ^ (p1 + p2 + 2 * e + 2) *
              ((1 - η) ^ e * x ^ j) * (1 - x)⁻¹ ^ (p1 + p2 + e + 1) := by
              rw [hsη, hsG, hxpow, hc1, ← pow_add, ← pow_add]
              congr 2; omega
        _ = _ := by ring
    calc
      P * (1 - x)⁻¹ ^ (p1 + p2 + e + 1) *
          ((Nat.choose p1 j : ℝ) * (Nat.choose (p2 + e) (p2 - j) : ℝ) * x ^ j)
          = (Real.sqrt ((Nat.factorial (p1 + e) : ℝ) * Nat.factorial p2 /
                ((Nat.factorial p1 : ℝ) * Nat.factorial (p2 + e))) *
              ((Nat.choose p1 j : ℝ) * (Nat.choose (p2 + e) (p2 - j) : ℝ))) *
            ((Real.sqrt η) ^ (p1 + p2) * (Real.sqrt G)⁻¹ ^ (p1 + p2 + 2 * e + 2) *
              (1 - η) ^ e * (1 - x)⁻¹ ^ (p1 + p2 + e + 1) * x ^ j) := by
            dsimp [P]; ring
      _ = (Real.sqrt ((Nat.choose p1 j : ℝ) * Nat.choose p2 j) *
              Real.sqrt ((Nat.choose (p1 + e) (j + e) : ℝ) * Nat.choose (p2 + e) (j + e))) *
            ((Real.sqrt η') ^ (p1 + p2 - 2 * j) * (Real.sqrt G')⁻¹ ^ (p1 - j + (p2 - j) + 2) *
              (1 - η') ^ (j + e) * (1 - G'⁻¹) ^ j) := by
            rw [← hsq, ← hpow]
      _ = _ := by
            rw [Nat.sub_add_cancel hjp1, Nat.sub_add_cancel hjp2]
            ring
  rw [hrhs] at heul
  exact heul.congr_fun fun g => (hlhs g).symm

lemma phiElem_nonneg (t : ℝ) (m1 m2 p1 p2 : ℕ) : 0 ≤ phiElem t m1 m2 p1 p2 := by
  unfold phiElem
  split_ifs
  · refine Finset.sum_nonneg fun l _ => ?_
    split_ifs
    · exact mul_nonneg (coefficient_nonneg _ _ _) (coefficient_nonneg _ _ _)
    · exact le_rfl
  · exact le_rfl

lemma phiElem_eq_tsum_coeff (t : ℝ) (m1 m2 p1 p2 : ℕ) :
    HasSum (fun p : ℕ × ℕ =>
      if p.2 ≤ p1 ∧ p.2 ≤ p2 ∧ p1 + p.1 = m1 + p.2 ∧ p2 + p.1 = m2 + p.2 then
        coefficient t p.1 p.2 (p1 - p.2) * coefficient t p.1 p.2 (p2 - p.2)
      else 0) (phiElem t m1 m2 p1 p2) := by
  by_cases hd : (p1 : ℤ) - m1 = (p2 : ℤ) - m2
  · unfold phiElem
    rw [if_pos hd]
    have hinj : Function.Injective (fun l : ℕ => (l, p1 + l - m1)) := fun _ _ h => (Prod.mk.inj h).1
    have hfin : HasSum (fun l : ℕ =>
        if l ∈ Finset.range (min m1 m2 + 1) then
          if m1 ≤ p1 + l then
            coefficient t l (p1 + l - m1) (m1 - l) * coefficient t l (p1 + l - m1) (m2 - l)
          else 0
        else 0)
        (∑ l ∈ Finset.range (min m1 m2 + 1),
          if m1 ≤ p1 + l then
            coefficient t l (p1 + l - m1) (m1 - l) * coefficient t l (p1 + l - m1) (m2 - l)
          else 0) := by
      have h : HasSum (fun l : ℕ =>
          if l ∈ Finset.range (min m1 m2 + 1) then
            if m1 ≤ p1 + l then
              coefficient t l (p1 + l - m1) (m1 - l) * coefficient t l (p1 + l - m1) (m2 - l)
            else 0
          else 0)
          (∑ l ∈ Finset.range (min m1 m2 + 1),
            if l ∈ Finset.range (min m1 m2 + 1) then
              if m1 ≤ p1 + l then
                coefficient t l (p1 + l - m1) (m1 - l) * coefficient t l (p1 + l - m1) (m2 - l)
              else 0
            else 0) :=
        hasSum_sum_of_ne_finset_zero (fun l hl => if_neg hl)
      rwa [Finset.sum_congr rfl fun l hl => if_pos hl] at h
    rw [← hinj.hasSum_iff]
    · refine hfin.congr_fun fun l => ?_
      simp only [Function.comp_apply]
      by_cases hl : l ∈ Finset.range (min m1 m2 + 1)
      · have hmin : l ≤ min m1 m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [if_pos hl]
        by_cases hmp : m1 ≤ p1 + l
        · rw [if_pos hmp, if_pos ⟨by omega, by omega, by omega, by omega⟩,
              show p1 - (p1 + l - m1) = m1 - l by omega,
              show p2 - (p1 + l - m1) = m2 - l by omega]
        · rw [if_neg hmp, if_neg (by omega)]
      · rw [if_neg hl, if_neg]
        intro h
        apply hl
        exact Finset.mem_range.mpr (by omega)
    · intro ⟨l, g⟩ hne
      split_ifs with hc
      · exfalso; apply hne; exact ⟨l, by ext <;> dsimp <;> omega⟩
      · rfl
  · unfold phiElem
    rw [if_neg hd]
    refine (hasSum_zero (α := ℝ)).congr_fun fun ⟨l, g⟩ => ?_
    rw [if_neg (by omega)]

lemma phi_comp_hasSum {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (m1 m2 p1 p2 : ℕ) :
    HasSum (fun q : ℕ × ℕ => phiElem t m1 m2 q.1 q.2 * phiElem s q.1 q.2 p1 p2)
      (phiElem (t + s) m1 m2 p1 p2) := by
  by_cases hd : (p1 : ℤ) - m1 = (p2 : ℤ) - m2
  · have h1t : 0 < 1 + t := by linarith
    have h1s : 0 < 1 + s := by linarith
    have h1ts : 0 < 1 + (t + s) := by linarith
    let η1 : ℝ := (1 + t)⁻¹
    let G1 : ℝ := 1 + t
    let η2 : ℝ := (1 + s)⁻¹
    let G2 : ℝ := 1 + s
    let G' : ℝ := 1 + η2 * (G1 - 1)
    let η' : ℝ := η2 * G1 / G'
    have hη2_0 : 0 < η2 := inv_pos.mpr h1s
    have hη2_1 : η2 ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 + s)
    have hG1_1 : 1 ≤ G1 := by dsimp [G1]; linarith
    have hG2_0 : 0 < G2 := h1s
    have hG'_0 : 0 < G' := by dsimp [G']; nlinarith
    have hG'G2 : G' * G2 = 1 + (t + s) := by dsimp [G', G2, η2, G1]; field_simp [h1s.ne']; ring
    have hη1η' : η1 * η' = (1 + (t + s))⁻¹ := by
      dsimp [η1, η', η2, G1, G']; field_simp [h1t.ne', h1s.ne', (show 1 + s + t ≠ 0 by linarith)]; ring
    -- Sum over finite (l1, g2)
    have hpair : ∀ l1 ∈ Finset.range (min m1 m2 + 1), ∀ g2 ∈ Finset.range (min p1 p2 + 1),
        let a := m1 - l1
        let b := m2 - l1
        HasSum (fun q : ℕ × ℕ =>
          if (q.1 : ℤ) - m1 = (q.2 : ℤ) - m2 ∧ a ≤ q.1 ∧ p1 ≤ q.1 + g2 ∧ q.1 + g2 - p1 ≤ q.1 ∧ q.1 + g2 - p1 ≤ q.2 then
            lossElem η1 m1 m2 l1 *
              (ampElem G1 a b (q.1 - a) * lossElem η2 q.1 q.2 (q.1 + g2 - p1)) *
              ampElem G2 (p1 - g2) (p2 - g2) g2
          else 0)
        (lossElem η1 m1 m2 l1 *
          (∑ j ∈ Finset.range (min a b + 1),
            if a + g2 ≤ p1 + j then
              lossElem η' a b j * ampElem G' (a - j) (b - j) (p1 + j - a - g2)
            else 0) *
          ampElem G2 (p1 - g2) (p2 - g2) g2) := by
      intro l1 hl1 g2 hg2
      intro a b
      have hl1_le : l1 ≤ min m1 m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl1)
      have hg2_le : g2 ≤ min p1 p2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg2)
      have hgp1 : g2 ≤ p1 := le_trans hg2_le (min_le_left _ _)
      have hgp2 : g2 ≤ p2 := le_trans hg2_le (min_le_right _ _)
      have hdab : (p1 : ℤ) - a = (p2 : ℤ) - b := by dsimp [a, b]; omega
      by_cases hle : a ≤ p1 - g2
      · let d := p1 - g2 - a
        have hcomm := ((loss_amp_comm_le hη2_0 hη2_1 hG1_1 a b d).mul_left (lossElem η1 m1 m2 l1)).mul_right
          (ampElem G2 (p1 - g2) (p2 - g2) g2)
        have hrhs_eq :
            lossElem η1 m1 m2 l1 *
              (∑ j ∈ Finset.range (min a b + 1),
                lossElem η' a b j * ampElem G' (a - j) (b - j) (j + d)) *
              ampElem G2 (p1 - g2) (p2 - g2) g2 =
            lossElem η1 m1 m2 l1 *
              (∑ j ∈ Finset.range (min a b + 1),
                if a + g2 ≤ p1 + j then
                  lossElem η' a b j * ampElem G' (a - j) (b - j) (p1 + j - a - g2)
                else 0) *
              ampElem G2 (p1 - g2) (p2 - g2) g2 := by
          congr 2; refine Finset.sum_congr rfl fun j _ => ?_
          rw [if_pos (by omega), show p1 + j - a - g2 = j + d by omega]
        rw [hrhs_eq] at hcomm
        have hinj : Function.Injective (fun l : ℕ => (a + l + d, b + l + d)) := by
          intro x y h; have := (Prod.mk.inj h).1; omega
        rw [← hinj.hasSum_iff]
        · refine hcomm.congr_fun fun l => ?_
          simp only [Function.comp_apply]
          rw [if_pos ⟨by omega, by omega, by omega, by omega, by omega⟩,
              show a + l + d - a = l + d by omega,
              show a + l + d + g2 - p1 = l by omega]
        · intro ⟨q1, q2⟩ hne
          rw [if_neg]
          intro hc
          apply hne
          exact ⟨q1 + g2 - p1, by ext <;> dsimp <;> omega⟩
      · let e := a - (p1 - g2)
        have he_pos : 0 < e := by omega
        by_cases hea : e ≤ a ∧ e ≤ b
        · let p1' := a - e
          let p2' := b - e
          have hcomm := ((loss_amp_comm_ge hη2_0 hη2_1 hG1_1 p1' p2' e).mul_left (lossElem η1 m1 m2 l1)).mul_right
            (ampElem G2 (p1 - g2) (p2 - g2) g2)
          have hrhs_eq :
              lossElem η1 m1 m2 l1 *
                (∑ j' ∈ Finset.range (min p1' p2' + 1),
                  lossElem η' (p1' + e) (p2' + e) (j' + e) * ampElem G' (p1' - j') (p2' - j') j') *
                ampElem G2 (p1 - g2) (p2 - g2) g2 =
              lossElem η1 m1 m2 l1 *
                (∑ j ∈ Finset.range (min a b + 1),
                  if a + g2 ≤ p1 + j then
                    lossElem η' a b j * ampElem G' (a - j) (b - j) (p1 + j - a - g2)
                  else 0) *
                ampElem G2 (p1 - g2) (p2 - g2) g2 := by
            congr 2
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun j' _ => j' + e) ?_ ?_ ?_ ?_
            · intro j' hj'
              have := Finset.mem_range.mp hj'
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
            · intro x _ y _ h; omega
            · intro j hj
              rcases Finset.mem_filter.mp hj with ⟨hjr, hjl⟩
              have := Finset.mem_range.mp hjr
              exact ⟨j - e, Finset.mem_range.mpr (by omega), by omega⟩
            · intro j' _
              rw [show p1' + e = a by omega, show p2' + e = b by omega,
                  show a - (j' + e) = p1' - j' by omega, show b - (j' + e) = p2' - j' by omega,
                  show p1 + (j' + e) - a - g2 = j' by omega]
          rw [hrhs_eq] at hcomm
          have hinj : Function.Injective (fun g : ℕ => (p1' + e + g, p2' + e + g)) := by
            intro x y h; have := (Prod.mk.inj h).1; omega
          rw [← hinj.hasSum_iff]
          · refine hcomm.congr_fun fun g => ?_
            simp only [Function.comp_apply]
            rw [if_pos ⟨by omega, by omega, by omega, by omega, by omega⟩,
                show p1' + e + g - a = g by omega,
                show p1' + e + g + g2 - p1 = g + e by omega,
                show p1' + e = a by omega, show p2' + e = b by omega]
          · intro ⟨q1, q2⟩ hne
            rw [if_neg]
            intro hc
            apply hne
            exact ⟨q1 - a, by ext <;> dsimp <;> omega⟩
        · have hrhs0 :
              lossElem η1 m1 m2 l1 *
                (∑ j ∈ Finset.range (min a b + 1),
                  if a + g2 ≤ p1 + j then
                    lossElem η' a b j * ampElem G' (a - j) (b - j) (p1 + j - a - g2)
                  else 0) *
                ampElem G2 (p1 - g2) (p2 - g2) g2 = 0 := by
            have : (∑ j ∈ Finset.range (min a b + 1),
                if a + g2 ≤ p1 + j then
                  lossElem η' a b j * ampElem G' (a - j) (b - j) (p1 + j - a - g2)
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have := Finset.mem_range.mp hj
              rw [if_neg (by omega)]
            rw [this, mul_zero, zero_mul]
          rw [hrhs0]
          refine (hasSum_zero (α := ℝ)).congr_fun fun ⟨q1, q2⟩ => ?_
          rw [if_neg (by omega)]
    -- Sum over both finite ranges
    have htot := hasSum_sum (s := Finset.range (min m1 m2 + 1)) fun l1 hl1 =>
      hasSum_sum (s := Finset.range (min p1 p2 + 1)) fun g2 hg2 => hpair l1 hl1 g2 hg2
    -- Simplify RHS using `amp_comp` and `loss_comp`
    have hrhs_tot :
        (∑ l1 ∈ Finset.range (min m1 m2 + 1), ∑ g2 ∈ Finset.range (min p1 p2 + 1),
          lossElem η1 m1 m2 l1 *
            (∑ j ∈ Finset.range (min (m1 - l1) (m2 - l1) + 1),
              if m1 - l1 + g2 ≤ p1 + j then
                lossElem η' (m1 - l1) (m2 - l1) j *
                  ampElem G' (m1 - l1 - j) (m2 - l1 - j) (p1 + j - (m1 - l1) - g2)
              else 0) *
            ampElem G2 (p1 - g2) (p2 - g2) g2) =
        phiElem (t + s) m1 m2 p1 p2 := by
      rw [phiElem_eq_amp_loss (by linarith : 0 ≤ t + s) m1 m2 p1 p2, if_pos hd]
      have hstep1 : ∀ l1 ∈ Finset.range (min m1 m2 + 1),
          ∑ g2 ∈ Finset.range (min p1 p2 + 1),
            lossElem η1 m1 m2 l1 *
              (∑ j ∈ Finset.range (min (m1 - l1) (m2 - l1) + 1),
                if m1 - l1 + g2 ≤ p1 + j then
                  lossElem η' (m1 - l1) (m2 - l1) j *
                    ampElem G' (m1 - l1 - j) (m2 - l1 - j) (p1 + j - (m1 - l1) - g2)
                else 0) *
              ampElem G2 (p1 - g2) (p2 - g2) g2 =
          ∑ j ∈ Finset.range (min (m1 - l1) (m2 - l1) + 1),
            if m1 ≤ p1 + (l1 + j) then
              (lossElem η1 m1 m2 l1 * lossElem η' (m1 - l1) (m2 - l1) j) *
                ampElem (G' * G2) (m1 - (l1 + j)) (m2 - (l1 + j)) (p1 + (l1 + j) - m1)
            else 0 := by
        intro l1 hl1
        have hl1m : l1 ≤ min m1 m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl1)
        calc
          _ = ∑ g2 ∈ Finset.range (min p1 p2 + 1), ∑ j ∈ Finset.range (min (m1 - l1) (m2 - l1) + 1),
                if m1 - l1 + g2 ≤ p1 + j then
                  lossElem η1 m1 m2 l1 * lossElem η' (m1 - l1) (m2 - l1) j *
                    (ampElem G' (m1 - l1 - j) (m2 - l1 - j) (p1 + j - (m1 - l1) - g2) *
                      ampElem G2 (p1 - g2) (p2 - g2) g2)
                else 0 := by
              refine Finset.sum_congr rfl fun g2 _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
          _ = ∑ j ∈ Finset.range (min (m1 - l1) (m2 - l1) + 1), ∑ g2 ∈ Finset.range (min p1 p2 + 1),
                if m1 - l1 + g2 ≤ p1 + j then
                  lossElem η1 m1 m2 l1 * lossElem η' (m1 - l1) (m2 - l1) j *
                    (ampElem G' (m1 - l1 - j) (m2 - l1 - j) (p1 + j - (m1 - l1) - g2) *
                      ampElem G2 (p1 - g2) (p2 - g2) g2)
                else 0 := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjm : j ≤ min (m1 - l1) (m2 - l1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              by_cases hmp : m1 ≤ p1 + (l1 + j)
              · rw [if_pos hmp]
                let g := p1 + (l1 + j) - m1
                rw [← Finset.sum_filter]
                have hset : (Finset.range (min p1 p2 + 1)).filter
                    (fun g2 => m1 - l1 + g2 ≤ p1 + j) = Finset.range (g + 1) := by
                  ext g2; simp only [Finset.mem_filter, Finset.mem_range]; omega
                rw [hset, ← Finset.mul_sum]
                congr 1
                have hac := amp_comp hG'_0 hG2_0 (m1 - (l1 + j)) (m2 - (l1 + j)) g
                rw [← hac, ← Finset.sum_range_reflect]
                refine Finset.sum_congr rfl fun g2 hg2 => ?_
                have hg2g : g2 ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg2)
                have hrev : g + 1 - 1 - g2 = g - g2 := by omega
                rw [hrev, show m1 - l1 - j = m1 - (l1 + j) by omega,
                    show m2 - l1 - j = m2 - (l1 + j) by omega,
                    show p1 + j - (m1 - l1) - (g - g2) = g2 by omega,
                    show p1 - (g - g2) = m1 - (l1 + j) + g2 by omega,
                    show p2 - (g - g2) = m2 - (l1 + j) + g2 by omega]
              · rw [if_neg hmp]
                refine Finset.sum_eq_zero fun g2 _ => ?_
                rw [if_neg (by omega)]
      rw [Finset.sum_congr rfl hstep1]
      -- Reindex (l1, j) to (L, l1) with L = l1 + j ∈ range (min m1 m2 + 1)
      have hreidx :
          (∑ l1 ∈ Finset.range (min m1 m2 + 1), ∑ j ∈ Finset.range (min (m1 - l1) (m2 - l1) + 1),
            if m1 ≤ p1 + (l1 + j) then
              (lossElem η1 m1 m2 l1 * lossElem η' (m1 - l1) (m2 - l1) j) *
                ampElem (G' * G2) (m1 - (l1 + j)) (m2 - (l1 + j)) (p1 + (l1 + j) - m1)
            else 0) =
          ∑ L ∈ Finset.range (min m1 m2 + 1), ∑ l1 ∈ Finset.range (L + 1),
            if m1 ≤ p1 + L then
              (lossElem η1 m1 m2 l1 * lossElem η' (m1 - l1) (m2 - l1) (L - l1)) *
                ampElem (G' * G2) (m1 - L) (m2 - L) (p1 + L - m1)
            else 0 := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨l1, j⟩ hp
          rcases Finset.mem_sigma.mp hp with ⟨hl1, hj⟩
          have hl1' : l1 < min m1 m2 + 1 := Finset.mem_range.mp hl1
          have hj' : j < min (m1 - l1) (m2 - l1) + 1 := Finset.mem_range.mp hj
          refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
            Finset.mem_range.mpr (by dsimp only; omega)⟩
        · intro ⟨l1, j⟩ _ ⟨l1', j'⟩ _ h
          have h1 : l1 + j = l1' + j' := congrArg Sigma.fst h
          have h2 : l1 = l1' := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h
          have h3 : j = j' := by omega
          subst h2 h3; rfl
        · intro ⟨L, l1⟩ hp
          rcases Finset.mem_sigma.mp hp with ⟨hL, hl1⟩
          have hL' : L < min m1 m2 + 1 := Finset.mem_range.mp hL
          have hl1' : l1 < L + 1 := Finset.mem_range.mp hl1
          refine ⟨⟨l1, L - l1⟩, ?_, ?_⟩
          · refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
              Finset.mem_range.mpr (by dsimp; omega)⟩
          · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
        · intro ⟨l1, j⟩ _
          simp [show l1 + j - l1 = j by omega]
      rw [hreidx]
      refine Finset.sum_congr rfl fun L _ => ?_
      by_cases hmp : m1 ≤ p1 + L
      · simp only [hmp, ↓reduceIte, ← Finset.sum_mul]
        rw [loss_comp (inv_pos.mpr h1t).le (by dsimp [η']; positivity), hη1η', hG'G2]
      · simp [hmp]
    rw [hrhs_tot] at htot
    refine htot.congr_fun fun ⟨q1, q2⟩ => ?_
    rw [phiElem_eq_amp_loss ht m1 m2 q1 q2, phiElem_eq_amp_loss hs q1 q2 p1 p2]
    by_cases hqm : (q1 : ℤ) - m1 = (q2 : ℤ) - m2
    · rw [if_pos hqm, if_pos (by omega), Finset.sum_mul]
      refine Finset.sum_congr rfl fun l1 hl1 => ?_
      have hl1m : l1 ≤ min m1 m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl1)
      rw [Finset.mul_sum]
      symm
      rw [← Finset.sum_filter]
      have hlhs_f : (∑ i ∈ Finset.range (min q1 q2 + 1),
          (if m1 ≤ q1 + l1 then lossElem (1 + t)⁻¹ m1 m2 l1 * ampElem (1 + t) (m1 - l1) (m2 - l1) (q1 + l1 - m1) else 0) *
            if q1 ≤ p1 + i then lossElem (1 + s)⁻¹ q1 q2 i * ampElem (1 + s) (q1 - i) (q2 - i) (p1 + i - q1) else 0) =
          ∑ i ∈ (Finset.range (min q1 q2 + 1)).filter (fun i => m1 ≤ q1 + l1 ∧ q1 ≤ p1 + i),
            lossElem η1 m1 m2 l1 * (ampElem G1 (m1 - l1) (m2 - l1) (q1 + l1 - m1) * lossElem η2 q1 q2 i) *
              ampElem G2 (q1 - i) (q2 - i) (p1 + i - q1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [η1, G1, η2, G2]
        by_cases h1 : m1 ≤ q1 + l1 <;> by_cases h2 : q1 ≤ p1 + i <;> simp [h1, h2, mul_assoc]
      rw [hlhs_f]
      refine Finset.sum_bij (fun g2 _ => q1 + g2 - p1) ?_ ?_ ?_ ?_
      · intro g2 hg2
        rcases Finset.mem_filter.mp hg2 with ⟨hg2r, hc⟩
        have := Finset.mem_range.mp hg2r
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · intro g2 hg2 g2' hg2' he
        have hc1 := (Finset.mem_filter.mp hg2).2
        have hc2 := (Finset.mem_filter.mp hg2').2
        omega
      · intro l2 hl2
        rcases Finset.mem_filter.mp hl2 with ⟨hl2r, hql⟩
        have := Finset.mem_range.mp hl2r
        exact ⟨p1 + l2 - q1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro g2 hg2
        rcases Finset.mem_filter.mp hg2 with ⟨hg2r, hc⟩
        have := Finset.mem_range.mp hg2r
        rw [show p1 + (q1 + g2 - p1) - q1 = g2 by omega,
            show q1 - (q1 + g2 - p1) = p1 - g2 by omega,
            show q2 - (q1 + g2 - p1) = p2 - g2 by omega,
            show q1 + l1 - m1 = q1 - (m1 - l1) by omega]
    · rw [if_neg hqm, zero_mul]
      exact (Finset.sum_eq_zero fun l1 _ => Finset.sum_eq_zero fun g2 _ => if_neg (by omega)).symm
  · unfold phiElem
    rw [if_neg hd]
    refine (hasSum_zero (α := ℝ)).congr_fun fun ⟨q1, q2⟩ => ?_
    dsimp only
    by_cases h1 : (q1 : ℤ) - m1 = (q2 : ℤ) - m2
    · rw [if_pos h1, if_neg (show ¬((p1 : ℤ) - q1 = (p2 : ℤ) - q2) by omega), mul_zero]
    · rw [if_neg h1, zero_mul]

lemma coefficient_symm (t : ℝ) (l g k : ℕ) : coefficient t l g k = coefficient t g l k := by
  unfold coefficient
  congr 1
  rw [add_comm l g, show 2 * k + g + l + 1 = 2 * k + l + g + 1 by omega]
  ring

lemma coefficient_sq {t : ℝ} (ht : 0 ≤ t) (l g k : ℕ) :
    coefficient t l g k ^ 2 =
    (Nat.choose (k + l) l : ℝ) * (Nat.choose (k + g) g : ℝ) * t ^ (l + g) /
      (1 + t) ^ (2 * k + l + g + 1) := by
  unfold coefficient
  exact Real.sq_sqrt (by positivity)

lemma hasSum_coeff_sq_gain {t : ℝ} (ht : 0 ≤ t) (l k : ℕ) :
    HasSum (fun g : ℕ => coefficient t l g k ^ 2)
      ((Nat.choose (k + l) l : ℝ) * (1 + t)⁻¹ ^ k * (1 - (1 + t)⁻¹) ^ l) := by
  have h1t : 0 < 1 + t := by linarith
  have h1m : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1t.ne']; ring
  have hsub : 1 - t / (1 + t) = (1 + t)⁻¹ := by field_simp [h1t.ne']; ring
  have hnb := (hasSum_choose_mul_pow k (show 0 ≤ t / (1 + t) by positivity)
    (show t / (1 + t) < 1 by rw [div_lt_one h1t]; linarith)).mul_left
      ((Nat.choose (k + l) l : ℝ) * (t / (1 + t)) ^ l / (1 + t) ^ (2 * k + 1))
  have hval : (Nat.choose (k + l) l : ℝ) * (t / (1 + t)) ^ l / (1 + t) ^ (2 * k + 1) *
      (1 - t / (1 + t))⁻¹ ^ (k + 1) =
      (Nat.choose (k + l) l : ℝ) * (1 + t)⁻¹ ^ k * (1 - (1 + t)⁻¹) ^ l := by
    rw [hsub, inv_inv, h1m, inv_pow, show 2 * k + 1 = k + (k + 1) by omega, pow_add]
    field_simp [h1t.ne']
  rw [hval] at hnb
  refine hnb.congr_fun fun g => ?_
  rw [coefficient_sq ht l g k, pow_add, div_pow, div_pow,
      show 2 * k + l + g + 1 = (2 * k + 1) + l + g by omega, pow_add, pow_add]
  field_simp [h1t.ne']

lemma phi_trace_eq_one {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    HasSum (fun p : ℕ × ℕ =>
      if p.1 ≤ m then coefficient t p.1 p.2 (m - p.1) ^ 2 else 0) 1 := by
  have h1t : 0 < 1 + t := by linarith
  have hsum : HasSum (fun p : ℕ × ℕ =>
      ∑ l ∈ Finset.range (m + 1),
        if p.1 = l then coefficient t l p.2 (m - l) ^ 2 else 0)
      (∑ l ∈ Finset.range (m + 1),
        (Nat.choose m l : ℝ) * (1 + t)⁻¹ ^ (m - l) * (1 - (1 + t)⁻¹) ^ l) := by
    refine hasSum_sum fun l hl => ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hg := hasSum_coeff_sq_gain ht l (m - l)
    rw [Nat.sub_add_cancel hlm] at hg
    have hinj : Function.Injective (fun g : ℕ => (l, g)) := fun _ _ h => (Prod.mk.inj h).2
    rw [← hinj.hasSum_iff]
    · refine hg.congr_fun fun g => by simp
    · intro ⟨l', g⟩ hne
      have : l' ≠ l := fun h => hne ⟨g, by ext <;> dsimp <;> omega⟩
      simp [this]
  have hrhs : (∑ l ∈ Finset.range (m + 1),
      (Nat.choose m l : ℝ) * (1 + t)⁻¹ ^ (m - l) * (1 - (1 + t)⁻¹) ^ l) = 1 := by
    calc
      ∑ l ∈ Finset.range (m + 1),
          (Nat.choose m l : ℝ) * (1 + t)⁻¹ ^ (m - l) * (1 - (1 + t)⁻¹) ^ l
          = ∑ l ∈ Finset.range (m + 1),
              (1 - (1 + t)⁻¹) ^ l * (1 + t)⁻¹ ^ (m - l) * (Nat.choose m l : ℝ) :=
            Finset.sum_congr rfl fun _ _ => by ring
      _ = ((1 - (1 + t)⁻¹) + (1 + t)⁻¹) ^ m := (add_pow _ _ m).symm
      _ = 1 := by rw [show (1 - (1 + t)⁻¹) + (1 + t)⁻¹ = 1 by ring, one_pow]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun ⟨l, g⟩ => ?_
  by_cases hlm : l ≤ m
  · rw [if_pos hlm, Finset.sum_eq_single l]
    · simp
    · intro l' _ hne
      exact if_neg hne.symm
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hlm]
    exact (Finset.sum_eq_zero fun l' hl' => by
      have := Finset.mem_range.mp hl'
      exact if_neg (show l ≠ l' by omega)).symm

lemma phi_unital_eq_one {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    HasSum (fun m : ℕ => phiElem t m m p p) 1 := by
  have h1t : 0 < 1 + t := by linarith
  have hsum : HasSum (fun m : ℕ =>
      ∑ k ∈ Finset.range (p + 1),
        if k ≤ m then coefficient t (m - k) (p - k) k ^ 2 else 0)
      (∑ k ∈ Finset.range (p + 1),
        (Nat.choose p k : ℝ) * (1 + t)⁻¹ ^ k * (1 - (1 + t)⁻¹) ^ (p - k)) := by
    refine hasSum_sum fun k hk => ?_
    have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hl := hasSum_coeff_sq_gain ht (p - k) k
    rw [Nat.add_sub_cancel' hkp, Nat.choose_symm hkp] at hl
    have hinj : Function.Injective (fun l : ℕ => k + l) := fun _ _ h => by dsimp only at h; omega
    rw [← hinj.hasSum_iff]
    · refine hl.congr_fun fun l => ?_
      change (if k ≤ k + l then coefficient t (k + l - k) (p - k) k ^ 2 else 0) = _
      rw [if_pos (by omega), show k + l - k = l by omega, coefficient_symm]
    · intro m hne
      have hlt : m < k := by
        by_contra hge; push Not at hge
        exact hne ⟨m - k, Nat.add_sub_cancel' hge⟩
      rw [if_neg (not_le_of_gt hlt)]
  have hrhs : (∑ k ∈ Finset.range (p + 1),
      (Nat.choose p k : ℝ) * (1 + t)⁻¹ ^ k * (1 - (1 + t)⁻¹) ^ (p - k)) = 1 := by
    calc
      ∑ k ∈ Finset.range (p + 1),
          (Nat.choose p k : ℝ) * (1 + t)⁻¹ ^ k * (1 - (1 + t)⁻¹) ^ (p - k)
          = ∑ k ∈ Finset.range (p + 1),
              (1 + t)⁻¹ ^ k * (1 - (1 + t)⁻¹) ^ (p - k) * (Nat.choose p k : ℝ) :=
            Finset.sum_congr rfl fun _ _ => by ring
      _ = ((1 + t)⁻¹ + (1 - (1 + t)⁻¹)) ^ p := (add_pow _ _ p).symm
      _ = 1 := by rw [show (1 + t)⁻¹ + (1 - (1 + t)⁻¹) = 1 by ring, one_pow]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun m => ?_
  unfold phiElem
  rw [if_pos rfl, min_self]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkr, hkm⟩
    have := Finset.mem_range.mp hkr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro k1 hk1 k2 hk2 he
    have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk1).1)
    have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk2).1)
    omega
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hlr, hmp⟩
    have := Finset.mem_range.mp hlr
    exact ⟨m - l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkr, hkm⟩
    have := Finset.mem_range.mp hkr
    rw [show m - (m - k) = k by omega, show p + k - m = p - (m - k) by omega, sq]

/-! ### Part 3: L2 norms, density-matrix equivalence, instruments, and channel lemmas -/

noncomputable def sqNorm (ψ : Amplitude) : ℝ :=
  ∑' z : ℕ × ℕ, ‖ψ z.1 z.2‖ ^ 2

def L2 (ψ : Amplitude) : Prop :=
  Summable (fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ ^ 2)

def SameDensity {ι₁ ι₂ : Type} (u : ι₁ → Amplitude) (v : ι₂ → Amplitude) : Prop :=
  (∀ i, L2 (u i)) ∧ (∀ j, L2 (v j)) ∧
  Summable (fun i => sqNorm (u i)) ∧ Summable (fun j => sqNorm (v j)) ∧
  ∀ a1 b1 a2 b2 : ℕ,
    (∑' i, u i a1 b1 * star (u i a2 b2)) = (∑' j, v j a1 b1 * star (v j a2 b2))

def swapAmp (ψ : Amplitude) : Amplitude := fun a b => ψ b a

lemma sqNorm_nonneg (ψ : Amplitude) : 0 ≤ sqNorm ψ :=
  tsum_nonneg fun _ => sq_nonneg _

lemma norm_sq_le_sqNorm {ψ : Amplitude} (hψ : L2 ψ) (a b : ℕ) : ‖ψ a b‖ ^ 2 ≤ sqNorm ψ :=
  hψ.le_tsum (a, b) fun _ _ => sq_nonneg _

lemma norm_mul_star_le_sqNorm {ψ : Amplitude} (hψ : L2 ψ) (a1 b1 a2 b2 : ℕ) :
    ‖ψ a1 b1 * star (ψ a2 b2)‖ ≤ sqNorm ψ := by
  have h1 : ‖ψ a1 b1‖ ^ 2 ≤ sqNorm ψ := norm_sq_le_sqNorm hψ a1 b1
  have h2 : ‖ψ a2 b2‖ ^ 2 ≤ sqNorm ψ := norm_sq_le_sqNorm hψ a2 b2
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖ψ a1 b1‖ - ‖ψ a2 b2‖)]

lemma summable_entry_mul_star {ι : Type} {u : ι → Amplitude}
    (hu : ∀ i, L2 (u i)) (hs : Summable (fun i => sqNorm (u i))) (a1 b1 a2 b2 : ℕ) :
    Summable (fun i => u i a1 b1 * star (u i a2 b2)) :=
  Summable.of_norm_bounded hs fun i => norm_mul_star_le_sqNorm (hu i) a1 b1 a2 b2

lemma summable_row {ψ : Amplitude} (hψ : L2 ψ) (a : ℕ) :
    Summable (fun b : ℕ => ‖ψ a b‖ ^ 2) :=
  Summable.comp_injective hψ (i := fun b : ℕ => (a, b)) fun _ _ h => (Prod.mk.inj h).2

lemma summable_col {ψ : Amplitude} (hψ : L2 ψ) (b : ℕ) :
    Summable (fun a : ℕ => ‖ψ a b‖ ^ 2) :=
  Summable.comp_injective hψ (i := fun a : ℕ => (a, b)) fun _ _ h => (Prod.mk.inj h).1

lemma tsum_row_le_sqNorm {ψ : Amplitude} (hψ : L2 ψ) (a : ℕ) :
    (∑' b : ℕ, ‖ψ a b‖ ^ 2) ≤ sqNorm ψ := by
  unfold sqNorm
  exact (summable_row hψ a).tsum_le_of_sum_le fun F => by
    have h := hψ.sum_le_tsum (F.image (fun b => (a, b))) (fun _ _ => sq_nonneg _)
    rwa [Finset.sum_image (fun _ _ _ _ he => (Prod.mk.inj he).2)] at h

lemma tsum_col_le_sqNorm {ψ : Amplitude} (hψ : L2 ψ) (b : ℕ) :
    (∑' a : ℕ, ‖ψ a b‖ ^ 2) ≤ sqNorm ψ := by
  unfold sqNorm
  exact (summable_col hψ b).tsum_le_of_sum_le fun F => by
    have h := hψ.sum_le_tsum (F.image (fun a => (a, b))) (fun _ _ => sq_nonneg _)
    rwa [Finset.sum_image (fun _ _ _ _ he => (Prod.mk.inj he).1)] at h

lemma tsum_cols_eq_sqNorm {ψ : Amplitude} (hψ : L2 ψ) :
    HasSum (fun b : ℕ => ∑' a : ℕ, ‖ψ a b‖ ^ 2) (sqNorm ψ) := by
  have hsw : Summable (fun z : ℕ × ℕ => ‖ψ z.2 z.1‖ ^ 2) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hψ
  have hs := ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hsw).2
  have heq : (∑' b : ℕ, ∑' a : ℕ, ‖ψ a b‖ ^ 2) = sqNorm ψ := by
    rw [← hsw.tsum_prod]
    exact (Equiv.prodComm ℕ ℕ).tsum_eq (fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ ^ 2)
  exact heq ▸ hs.hasSum

lemma l2_swapAmp {ψ : Amplitude} (hψ : L2 ψ) : L2 (swapAmp ψ) :=
  (Equiv.prodComm ℕ ℕ).summable_iff.mpr hψ

lemma sqNorm_swapAmp (ψ : Amplitude) : sqNorm (swapAmp ψ) = sqNorm ψ :=
  (Equiv.prodComm ℕ ℕ).tsum_eq (fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ ^ 2)

lemma sameDensity_swapAmp {ι₁ ι₂ : Type} {u : ι₁ → Amplitude} {v : ι₂ → Amplitude}
    (h : SameDensity u v) : SameDensity (fun i => swapAmp (u i)) (fun j => swapAmp (v j)) := by
  rcases h with ⟨hu, hv, hsu, hsv, hden⟩
  refine ⟨fun i => l2_swapAmp (hu i), fun j => l2_swapAmp (hv j), ?_, ?_, fun a1 b1 a2 b2 => ?_⟩
  · simpa only [sqNorm_swapAmp] using hsu
  · simpa only [sqNorm_swapAmp] using hsv
  · exact hden b1 a1 b2 a2

lemma l2_initial : L2 initial := by
  refine summable_of_ne_finset_zero (s := {(0, 0)}) fun z hz => ?_
  have : ¬(z.1 = 0 ∧ z.2 = 0) := by
    intro ⟨h1, h2⟩; apply hz; simp [Prod.ext_iff, h1, h2]
  simp [initial, this]

lemma sameDensity_refl {ι : Type} {u : ι → Amplitude} (hu : ∀ i, L2 (u i))
    (hs : Summable (fun i => sqNorm (u i))) : SameDensity u u :=
  ⟨hu, hu, hs, hs, fun _ _ _ _ => rfl⟩

lemma norm_finset_sum_sq_le_card {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  calc
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
    _ = (∑ i ∈ s, (1 : ℝ) * ‖f i‖) ^ 2 := by simp
    _ ≤ (∑ _i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, ‖f i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ = (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by simp

lemma bellOverlap_term_le {d : ℕ} (hd : 0 < d) (ψ : Amplitude) (z : ℕ × ℕ) :
    ‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 / (d : ℝ) ≤
    ∑ i ∈ Finset.range d, ‖ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hd_pos]
  have h := norm_finset_sum_sq_le_card (Finset.range d) (fun i => ψ (z.1 * d + i) (z.2 * d + i))
  simpa [Finset.card_range, mul_comm] using h

lemma bellOverlap_nonneg (d : ℕ) (ψ : Amplitude) : 0 ≤ bellOverlap d ψ :=
  tsum_nonneg fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

lemma bellOverlap_summable_and_le {d : ℕ} (hd : 0 < d) {ψ : Amplitude} (hψ : L2 ψ) :
    Summable (fun z : ℕ × ℕ => ‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 / (d : ℝ)) ∧
    bellOverlap d ψ ≤ sqNorm ψ := by
  have hbound : ∀ S : Finset (ℕ × ℕ),
      ∑ z ∈ S, ‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 / (d : ℝ) ≤ sqNorm ψ := by
    intro S
    calc
      ∑ z ∈ S, ‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 / (d : ℝ)
          ≤ ∑ z ∈ S, ∑ i ∈ Finset.range d, ‖ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 :=
            Finset.sum_le_sum fun z _ => bellOverlap_term_le hd ψ z
      _ = ∑ p ∈ S ×ˢ Finset.range d, ‖ψ (p.1.1 * d + p.2) (p.1.2 * d + p.2)‖ ^ 2 := by
            rw [Finset.sum_product]
      _ = ∑ q ∈ (S ×ˢ Finset.range d).image (fun p => (p.1.1 * d + p.2, p.1.2 * d + p.2)),
            ‖ψ q.1 q.2‖ ^ 2 := by
            symm
            refine Finset.sum_image fun ⟨⟨x1, y1⟩, i1⟩ h1 ⟨⟨x2, y2⟩, i2⟩ h2 he => ?_
            have hi1 : i1 < d := Finset.mem_range.mp (Finset.mem_product.mp h1).2
            have hi2 : i2 < d := Finset.mem_range.mp (Finset.mem_product.mp h2).2
            have hx : x1 * d + i1 = x2 * d + i2 := (Prod.mk.inj he).1
            have hy : y1 * d + i1 = y2 * d + i2 := (Prod.mk.inj he).2
            have heq_i : i1 = i2 := by
              have h1' := congrArg (· % d) hx
              simpa [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] using h1'
            subst heq_i
            have hx' : x1 = x2 := Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel hx)
            have hy' : y1 = y2 := Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel hy)
            simp [hx', hy']
      _ ≤ sqNorm ψ := hψ.sum_le_tsum _ fun _ _ => sq_nonneg _
  have hs := summable_of_sum_le (fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hbound
  exact ⟨hs, hs.tsum_le_of_sum_le hbound⟩

lemma bellOverlap_sameDensity {ι₁ ι₂ : Type} {d : ℕ} (hd : 0 < d)
    {u : ι₁ → Amplitude} {v : ι₂ → Amplitude} (h : SameDensity u v) :
    (∑' i, bellOverlap d (u i)) = (∑' j, bellOverlap d (v j)) := by
  rcases h with ⟨hu, hv, hsu, hsv, hden⟩
  have hnorm_eq : ∀ (ψ : Amplitude) (z : ℕ × ℕ),
      ‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 =
      ∑ a ∈ Finset.range d, ∑ b ∈ Finset.range d,
        (ψ (z.1 * d + a) (z.2 * d + a) * star (ψ (z.1 * d + b) (z.2 * d + b))).re := by
    intro ψ z
    have h1 : (‖∑ a ∈ Finset.range d, ψ (z.1 * d + a) (z.2 * d + a)‖ ^ 2 : ℝ) =
        ((∑ a ∈ Finset.range d, ψ (z.1 * d + a) (z.2 * d + a)) *
          star (∑ b ∈ Finset.range d, ψ (z.1 * d + b) (z.2 * d + b))).re := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, star_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, Complex.re_sum]
  have hswap : ∀ {ι : Type} (w : ι → Amplitude), (∀ i, L2 (w i)) → Summable (fun i => sqNorm (w i)) →
      (∑' i, bellOverlap d (w i)) =
      ∑' z : ℕ × ℕ, (∑ a ∈ Finset.range d, ∑ b ∈ Finset.range d,
        (∑' i, w i (z.1 * d + a) (z.2 * d + a) * star (w i (z.1 * d + b) (z.2 * d + b))).re) / (d : ℝ) := by
    intro ι w hw hsw
    have hprod_sum : Summable (fun p : ι × (ℕ × ℕ) =>
        ‖∑ a ∈ Finset.range d, w p.1 (p.2.1 * d + a) (p.2.2 * d + a)‖ ^ 2 / (d : ℝ)) := by
      rw [summable_prod_of_nonneg (fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
      exact ⟨fun i => (bellOverlap_summable_and_le hd (hw i)).1,
        Summable.of_nonneg_of_le (fun i => bellOverlap_nonneg d (w i))
          (fun i => (bellOverlap_summable_and_le hd (hw i)).2) hsw⟩
    have hc : (∑' i : ι, ∑' z : ℕ × ℕ,
        ‖∑ a ∈ Finset.range d, w i (z.1 * d + a) (z.2 * d + a)‖ ^ 2 / (d : ℝ)) =
        ∑' z : ℕ × ℕ, ∑' i : ι,
        ‖∑ a ∈ Finset.range d, w i (z.1 * d + a) (z.2 * d + a)‖ ^ 2 / (d : ℝ) := by
      let g : ι → ℕ × ℕ → ℝ := fun i z =>
        ‖∑ a ∈ Finset.range d, w i (z.1 * d + a) (z.2 * d + a)‖ ^ 2 / (d : ℝ)
      exact (Summable.tsum_comm (f := g) hprod_sum).symm
    unfold bellOverlap
    rw [hc]
    congr 1; funext z
    rw [tsum_div_const]
    congr 1
    have hf : ∀ i, ‖∑ a ∈ Finset.range d, w i (z.1 * d + a) (z.2 * d + a)‖ ^ 2 =
        ∑ a ∈ Finset.range d, ∑ b ∈ Finset.range d,
          Complex.reCLM (w i (z.1 * d + a) (z.2 * d + a) * star (w i (z.1 * d + b) (z.2 * d + b))) :=
      fun i => hnorm_eq (w i) z
    simp_rw [hf]
    have hre_s : ∀ a b : ℕ, Summable (fun i : ι =>
        Complex.reCLM (w i (z.1 * d + a) (z.2 * d + a) * star (w i (z.1 * d + b) (z.2 * d + b)))) :=
      fun a b => Complex.reCLM.summable (summable_entry_mul_star hw hsw _ _ _ _)
    rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => hre_s _ _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Summable.tsum_finsetSum fun b _ => hre_s _ _]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact (Complex.reCLM.map_tsum (summable_entry_mul_star hw hsw _ _ _ _)).symm
  rw [hswap u hu hsu, hswap v hv hsv]
  congr 1; funext z; congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hden]

lemma instrument_isometry_finset (K : Instrument) (F : Finset ℕ) (v : ℕ → ℂ) :
    HasSum (fun z : ℕ × ℕ => ‖∑ i ∈ F, K.entry z.1 z.2 i * v i‖ ^ 2)
      (∑ i ∈ F, ‖v i‖ ^ 2) := by
  have h1 : ∀ z : ℕ × ℕ,
      (‖∑ i ∈ F, K.entry z.1 z.2 i * v i‖ ^ 2 : ℂ) =
      ∑ i ∈ F, ∑ j ∈ F, (star (v i) * v j) * (star (K.entry z.1 z.2 i) * K.entry z.1 z.2 j) := by
    intro z
    rw [← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul]
    rw [show (∑ i ∈ F, ∑ j ∈ F, star (v i) * v j * (star (K.entry z.1 z.2 i) * K.entry z.1 z.2 j)) =
        ∑ j ∈ F, ∑ i ∈ F, star (v i) * v j * (star (K.entry z.1 z.2 i) * K.entry z.1 z.2 j) from
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [star_mul]; ring
  have hcsum : HasSum (fun z : ℕ × ℕ => ((‖∑ i ∈ F, K.entry z.1 z.2 i * v i‖ ^ 2 : ℝ) : ℂ))
      (∑ i ∈ F, ∑ j ∈ F, (star (v i) * v j) * (if i = j then (1 : ℂ) else 0)) := by
    have h := hasSum_sum (s := F) fun i _ => hasSum_sum (s := F) fun j _ =>
      (K.complete i j).mul_left (star (v i) * v j)
    refine h.congr_fun fun z => by simpa only [Complex.ofReal_pow] using h1 z
  have hrhs : (∑ i ∈ F, ∑ j ∈ F, (star (v i) * v j) * (if i = j then (1 : ℂ) else 0)) =
      ((∑ i ∈ F, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
    · intro j _ hne; simp [hne.symm]
    · intro h; exact absurd hi h
  rw [hrhs] at hcsum
  have hre := Complex.reCLM.hasSum hcsum
  exact hre.congr_fun fun z => by
    change (Complex.reCLM ((‖∑ i ∈ F, K.entry z.1 z.2 i * v i‖ ^ 2 : ℝ) : ℂ)) = _
    simp

lemma instrument_row_norm_le_one (K : Instrument) (r a : ℕ) :
    Summable (fun i : ℕ => ‖K.entry r a i‖ ^ 2) ∧ (∑' i, ‖K.entry r a i‖ ^ 2) ≤ 1 := by
  have hbound : ∀ F : Finset ℕ, ∑ i ∈ F, ‖K.entry r a i‖ ^ 2 ≤ 1 := by
    intro F
    let s : ℝ := ∑ i ∈ F, ‖K.entry r a i‖ ^ 2
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hiso := instrument_isometry_finset K F (fun i => star (K.entry r a i))
    have hle : ‖∑ i ∈ F, K.entry r a i * star (K.entry r a i)‖ ^ 2 ≤
        ∑ i ∈ F, ‖star (K.entry r a i)‖ ^ 2 := by
      have := hiso.summable.le_tsum (r, a) (fun _ _ => sq_nonneg _)
      rwa [hiso.tsum_eq] at this
    have hsum_val : (∑ i ∈ F, ‖star (K.entry r a i)‖ ^ 2) = s := by
      simp [s]
    have hterm_val : ‖∑ i ∈ F, K.entry r a i * star (K.entry r a i)‖ ^ 2 = s ^ 2 := by
      have h : (∑ i ∈ F, K.entry r a i * star (K.entry r a i)) = (s : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [h, Complex.norm_real, Real.norm_of_nonneg hs0]
    rw [hterm_val, hsum_val] at hle
    nlinarith
  have hs := summable_of_sum_le (fun _ => sq_nonneg _) hbound
  exact ⟨hs, hs.tsum_le_of_sum_le hbound⟩

lemma summable_cauchy_schwarz_pair {f g : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    (hf : Summable (fun i => f i ^ 2)) (hg : Summable (fun i => g i ^ 2)) :
    Summable (fun i => f i * g i) ∧
    (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * (∑' i, g i ^ 2) := by
  have hs : Summable (fun i => f i * g i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hf0 i) (hg0 i))
      (fun i => by nlinarith [sq_nonneg (f i - g i)]) ((hf.add hg).div_const 2)
  have hbound : ∀ F : Finset ℕ, (∑ i ∈ F, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * (∑' i, g i ^ 2) := by
    intro F
    calc
      (∑ i ∈ F, f i * g i) ^ 2 ≤ (∑ i ∈ F, f i ^ 2) * (∑ i ∈ F, g i ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq F f g
      _ ≤ (∑' i, f i ^ 2) * (∑' i, g i ^ 2) :=
        mul_le_mul (hf.sum_le_tsum F fun _ _ => sq_nonneg _)
          (hg.sum_le_tsum F fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (tsum_nonneg fun _ => sq_nonneg _)
  have hle : (∑' i, f i * g i) ≤ Real.sqrt ((∑' i, f i ^ 2) * (∑' i, g i ^ 2)) :=
    hs.tsum_le_of_sum_le fun F => by
      have := hbound F
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ => mul_nonneg (hf0 i) (hg0 i))]
      exact Real.sqrt_le_sqrt this
  refine ⟨hs, ?_⟩
  calc
    (∑' i, f i * g i) ^ 2 ≤ (Real.sqrt ((∑' i, f i ^ 2) * (∑' i, g i ^ 2))) ^ 2 :=
      pow_le_pow_left₀ (tsum_nonneg fun i => mul_nonneg (hf0 i) (hg0 i)) hle 2
    _ = (∑' i, f i ^ 2) * (∑' i, g i ^ 2) :=
      Real.sq_sqrt (mul_nonneg (tsum_nonneg fun _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))

lemma instrument_summable_apply (K : Instrument) (r a : ℕ) {ψ : Amplitude} (hψ : L2 ψ) (b : ℕ) :
    Summable (fun i : ℕ => ‖K.entry r a i * ψ i b‖) ∧
    (∑' i, ‖K.entry r a i * ψ i b‖) ≤ Real.sqrt (sqNorm ψ) := by
  have hrow := instrument_row_norm_le_one K r a
  have hcol := summable_col hψ b
  have hcs := summable_cauchy_schwarz_pair (fun i => norm_nonneg (K.entry r a i))
    (fun i => norm_nonneg (ψ i b)) hrow.1 hcol
  have h1 : (∑' i, ‖K.entry r a i‖ ^ 2) * (∑' i, ‖ψ i b‖ ^ 2) ≤ sqNorm ψ := by
    calc
      (∑' i, ‖K.entry r a i‖ ^ 2) * (∑' i, ‖ψ i b‖ ^ 2)
          ≤ 1 * sqNorm ψ := mul_le_mul hrow.2 (tsum_col_le_sqNorm hψ b)
              (tsum_nonneg fun _ => sq_nonneg _) zero_le_one
      _ = sqNorm ψ := one_mul _
  refine ⟨by simpa only [norm_mul] using hcs.1, ?_⟩
  have hle_sq : (∑' i, ‖K.entry r a i * ψ i b‖) ^ 2 ≤ sqNorm ψ := by
    simpa only [norm_mul] using le_trans hcs.2 h1
  rw [← Real.sqrt_sq (tsum_nonneg fun _ => norm_nonneg _)]
  exact Real.sqrt_le_sqrt hle_sq

lemma onAlice_bessel (K : Instrument) {ψ : Amplitude} (hψ : L2 ψ) :
    Summable (fun p : ℕ × (ℕ × ℕ) => ‖onAlice K p.1 ψ p.2.1 p.2.2‖ ^ 2) ∧
    (∑' p : ℕ × (ℕ × ℕ), ‖onAlice K p.1 ψ p.2.1 p.2.2‖ ^ 2) ≤ sqNorm ψ := by
  have hcol_bound : ∀ (b : ℕ) (S : Finset (ℕ × ℕ)),
      ∑ z ∈ S, ‖onAlice K z.1 ψ z.2 b‖ ^ 2 ≤ ∑' i : ℕ, ‖ψ i b‖ ^ 2 := by
    intro b S
    have htend : ∀ z : ℕ × ℕ, Filter.Tendsto
        (fun N : ℕ => ‖∑ i ∈ Finset.range N, K.entry z.1 z.2 i * ψ i b‖ ^ 2)
        Filter.atTop (nhds (‖onAlice K z.1 ψ z.2 b‖ ^ 2)) := by
      intro z
      have hs := Summable.of_norm (instrument_summable_apply K z.1 z.2 hψ b).1
      exact hs.hasSum.tendsto_sum_nat.norm.pow 2
    have hsum_t : Filter.Tendsto
        (fun N : ℕ => ∑ z ∈ S, ‖∑ i ∈ Finset.range N, K.entry z.1 z.2 i * ψ i b‖ ^ 2)
        Filter.atTop (nhds (∑ z ∈ S, ‖onAlice K z.1 ψ z.2 b‖ ^ 2)) :=
      tendsto_finsetSum S fun z _ => htend z
    refine le_of_tendsto hsum_t (Filter.Eventually.of_forall fun N => ?_)
    have hiso := instrument_isometry_finset K (Finset.range N) (fun i => ψ i b)
    have hS : ∑ z ∈ S, ‖∑ i ∈ Finset.range N, K.entry z.1 z.2 i * ψ i b‖ ^ 2 ≤
        ∑ i ∈ Finset.range N, ‖ψ i b‖ ^ 2 := by
      have := hiso.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)
      rwa [hiso.tsum_eq] at this
    exact le_trans hS ((summable_col hψ b).sum_le_tsum _ fun _ _ => sq_nonneg _)
  have hcols := tsum_cols_eq_sqNorm hψ
  have hbound : ∀ T : Finset (ℕ × (ℕ × ℕ)),
      ∑ p ∈ T, ‖onAlice K p.1 ψ p.2.1 p.2.2‖ ^ 2 ≤ sqNorm ψ := by
    intro T
    let B : Finset ℕ := T.image (fun p => p.2.2)
    calc
      ∑ p ∈ T, ‖onAlice K p.1 ψ p.2.1 p.2.2‖ ^ 2
          = ∑ b ∈ B, ∑ p ∈ T.filter (fun p => p.2.2 = b), ‖onAlice K p.1 ψ p.2.1 p.2.2‖ ^ 2 := by
            exact (Finset.sum_fiberwise_of_maps_to
              (g := fun p : ℕ × (ℕ × ℕ) => p.2.2)
              (fun p hp => Finset.mem_image_of_mem (fun q : ℕ × (ℕ × ℕ) => q.2.2) hp) _).symm
      _ ≤ ∑ b ∈ B, ∑' i : ℕ, ‖ψ i b‖ ^ 2 := by
            refine Finset.sum_le_sum fun b _ => ?_
            let S : Finset (ℕ × ℕ) := (T.filter (fun p => p.2.2 = b)).image (fun p => (p.1, p.2.1))
            have hEq : ∑ p ∈ T.filter (fun p => p.2.2 = b), ‖onAlice K p.1 ψ p.2.1 p.2.2‖ ^ 2 =
                ∑ z ∈ S, ‖onAlice K z.1 ψ z.2 b‖ ^ 2 := by
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
              · intro p1 hp1 p2 hp2 he
                have hb1 := (Finset.mem_filter.mp hp1).2
                have hb2 := (Finset.mem_filter.mp hp2).2
                have h1 := (Prod.mk.inj he).1
                have h2 := (Prod.mk.inj he).2
                ext <;> simp [h1, h2, hb1, hb2]
            rw [hEq]; exact hcol_bound b S
      _ ≤ sqNorm ψ := by
            have := hcols.summable.sum_le_tsum B (fun _ _ => tsum_nonneg fun _ => sq_nonneg _)
            rwa [hcols.tsum_eq] at this
  have hs := summable_of_sum_le (fun _ => sq_nonneg _) hbound
  exact ⟨hs, hs.tsum_le_of_sum_le hbound⟩

lemma onAlice_l2 (K : Instrument) (r : ℕ) {ψ : Amplitude} (hψ : L2 ψ) : L2 (onAlice K r ψ) :=
  Summable.comp_injective (onAlice_bessel K hψ).1 (i := fun z : ℕ × ℕ => (r, z))
    fun _ _ h => (Prod.mk.inj h).2

lemma onAlice_sqNorm_sum (K : Instrument) {ψ : Amplitude} (hψ : L2 ψ) :
    Summable (fun r : ℕ => sqNorm (onAlice K r ψ)) ∧
    (∑' r : ℕ, sqNorm (onAlice K r ψ)) ≤ sqNorm ψ := by
  have hb := onAlice_bessel K hψ
  have h := (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hb.1
  refine ⟨h.2, ?_⟩
  have heq : (∑' r : ℕ, sqNorm (onAlice K r ψ)) =
      ∑' p : ℕ × (ℕ × ℕ), ‖onAlice K p.1 ψ p.2.1 p.2.2‖ ^ 2 := hb.1.tsum_prod.symm
  rw [heq]; exact hb.2

lemma onBob_l2 (K : Instrument) (r : ℕ) {ψ : Amplitude} (hψ : L2 ψ) : L2 (onBob K r ψ) :=
  l2_swapAmp (onAlice_l2 K r (l2_swapAmp hψ))

lemma onBob_sqNorm_sum (K : Instrument) {ψ : Amplitude} (hψ : L2 ψ) :
    Summable (fun r : ℕ => sqNorm (onBob K r ψ)) ∧
    (∑' r : ℕ, sqNorm (onBob K r ψ)) ≤ sqNorm ψ := by
  have h := onAlice_sqNorm_sum K (l2_swapAmp hψ)
  simpa only [show ∀ r, sqNorm (onBob K r ψ) = sqNorm (onAlice K r (swapAmp ψ)) from
    fun r => sqNorm_swapAmp _, sqNorm_swapAmp] using h

lemma onAlice_sameDensity_single {ι₁ ι₂ : Type} (K : Instrument) (r : ℕ)
    {u : ι₁ → Amplitude} {v : ι₂ → Amplitude} (h : SameDensity u v) :
    SameDensity (fun i : ι₁ => onAlice K r (u i))
      (fun j : ι₂ => onAlice K r (v j)) := by
  rcases h with ⟨hu, hv, hsu, hsv, hden⟩
  have hsu' : Summable (fun i : ι₁ => sqNorm (onAlice K r (u i))) :=
    Summable.of_nonneg_of_le (fun _ => sqNorm_nonneg _)
      (fun i => le_trans ((onAlice_sqNorm_sum K (hu i)).1.le_tsum r fun _ _ => sqNorm_nonneg _)
        (onAlice_sqNorm_sum K (hu i)).2) hsu
  have hsv' : Summable (fun j : ι₂ => sqNorm (onAlice K r (v j))) :=
    Summable.of_nonneg_of_le (fun _ => sqNorm_nonneg _)
      (fun j => le_trans ((onAlice_sqNorm_sum K (hv j)).1.le_tsum r fun _ _ => sqNorm_nonneg _)
        (onAlice_sqNorm_sum K (hv j)).2) hsv
  have hfix : ∀ (a1 b1 a2 b2 : ℕ) {ι : Type} (w : ι → Amplitude),
      (∀ i, L2 (w i)) → Summable (fun i => sqNorm (w i)) →
      (∑' i, onAlice K r (w i) a1 b1 * star (onAlice K r (w i) a2 b2)) =
      ∑' p : ℕ × ℕ, (K.entry r a1 p.1 * star (K.entry r a2 p.2)) *
        (∑' i, w i p.1 b1 * star (w i p.2 b2)) := by
    intro a1 b1 a2 b2 ι w hw hsw
    have hprod_norm : Summable (fun q : ι × (ℕ × ℕ) =>
        ‖(K.entry r a1 q.2.1 * w q.1 q.2.1 b1) * star (K.entry r a2 q.2.2 * w q.1 q.2.2 b2)‖) := by
      have hinner : ∀ i : ι, Summable (fun p : ℕ × ℕ =>
          ‖(K.entry r a1 p.1 * w i p.1 b1) * star (K.entry r a2 p.2 * w i p.2 b2)‖) ∧
          (∑' p : ℕ × ℕ, ‖(K.entry r a1 p.1 * w i p.1 b1) * star (K.entry r a2 p.2 * w i p.2 b2)‖) ≤
            sqNorm (w i) := by
        intro i
        have h1 := instrument_summable_apply K r a1 (hw i) b1
        have h2 := instrument_summable_apply K r a2 (hw i) b2
        have h1n : Summable (fun x : ℕ => ‖‖K.entry r a1 x * w i x b1‖‖) := by
          simpa only [norm_norm] using h1.1
        have h2n : Summable (fun y : ℕ => ‖‖K.entry r a2 y * w i y b2‖‖) := by
          simpa only [norm_norm] using h2.1
        have hs : Summable (fun p : ℕ × ℕ =>
            ‖K.entry r a1 p.1 * w i p.1 b1‖ * ‖K.entry r a2 p.2 * w i p.2 b2‖) :=
          summable_mul_of_summable_norm h1n h2n
        refine ⟨hs.congr fun p => by rw [norm_mul (K.entry r a1 p.1 * w i p.1 b1), norm_star], ?_⟩
        have heq : (∑' p : ℕ × ℕ,
              ‖(K.entry r a1 p.1 * w i p.1 b1) * star (K.entry r a2 p.2 * w i p.2 b2)‖) =
              (∑' i1, ‖K.entry r a1 i1 * w i i1 b1‖) * (∑' i2, ‖K.entry r a2 i2 * w i i2 b2‖) := by
          rw [tsum_mul_tsum_of_summable_norm h1n h2n]
          congr 1; funext p; rw [norm_mul, norm_star]
        rw [heq]
        calc
          (∑' i1, ‖K.entry r a1 i1 * w i i1 b1‖) * (∑' i2, ‖K.entry r a2 i2 * w i i2 b2‖)
              ≤ Real.sqrt (sqNorm (w i)) * Real.sqrt (sqNorm (w i)) :=
                mul_le_mul h1.2 h2.2 (tsum_nonneg fun _ => norm_nonneg _) (Real.sqrt_nonneg _)
          _ = sqNorm (w i) := Real.mul_self_sqrt (sqNorm_nonneg _)
      rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
      exact ⟨fun i => (hinner i).1,
        Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
          (fun i => (hinner i).2) hsw⟩
    have hprod := Summable.of_norm hprod_norm
    have hstep1 : ∀ i : ι, onAlice K r (w i) a1 b1 * star (onAlice K r (w i) a2 b2) =
        ∑' p : ℕ × ℕ, (K.entry r a1 p.1 * w i p.1 b1) * star (K.entry r a2 p.2 * w i p.2 b2) := by
      intro i
      unfold onAlice
      have h1n := (instrument_summable_apply K r a1 (hw i) b1).1
      have h2n := (instrument_summable_apply K r a2 (hw i) b2).1
      have h2n' : Summable (fun j : ℕ => ‖star (K.entry r a2 j * w i j b2)‖) := by
        simpa only [norm_star] using h2n
      have hconj : star (∑' j : ℕ, K.entry r a2 j * w i j b2) =
          ∑' j : ℕ, star (K.entry r a2 j * w i j b2) := by
        rw [Complex.star_def, ← Complex.conjCLE_apply]
        simpa only [Complex.conjCLE_apply, ← Complex.star_def] using
          Complex.conjCLE.map_tsum (f := fun j : ℕ => K.entry r a2 j * w i j b2)
      rw [hconj]
      exact tsum_mul_tsum_of_summable_norm h1n h2n'
    simp_rw [hstep1]
    have hcomm : (∑' i : ι, ∑' p : ℕ × ℕ,
        (K.entry r a1 p.1 * w i p.1 b1) * star (K.entry r a2 p.2 * w i p.2 b2)) =
        ∑' p : ℕ × ℕ, ∑' i : ι,
        (K.entry r a1 p.1 * w i p.1 b1) * star (K.entry r a2 p.2 * w i p.2 b2) :=
      (Summable.tsum_comm (f := fun (i : ι) (p : ℕ × ℕ) =>
        (K.entry r a1 p.1 * w i p.1 b1) * star (K.entry r a2 p.2 * w i p.2 b2)) hprod).symm
    rw [hcomm]
    congr 1; funext p
    have hfac : ∀ i : ι, (K.entry r a1 p.1 * w i p.1 b1) * star (K.entry r a2 p.2 * w i p.2 b2) =
        (K.entry r a1 p.1 * star (K.entry r a2 p.2)) * (w i p.1 b1 * star (w i p.2 b2)) :=
      fun i => by simp [star_mul]; ring
    simp_rw [hfac, tsum_mul_left]
  refine ⟨fun i => onAlice_l2 K r (hu i), fun j => onAlice_l2 K r (hv j), hsu', hsv', ?_⟩
  intro a1 b1 a2 b2
  rw [hfix a1 b1 a2 b2 u hu hsu, hfix a1 b1 a2 b2 v hv hsv]
  congr 1; funext p
  rw [hden]

lemma onBob_sameDensity_single {ι₁ ι₂ : Type} (K : Instrument) (r : ℕ)
    {u : ι₁ → Amplitude} {v : ι₂ → Amplitude} (h : SameDensity u v) :
    SameDensity (fun i : ι₁ => onBob K r (u i))
      (fun j : ι₂ => onBob K r (v j)) :=
  sameDensity_swapAmp (onAlice_sameDensity_single K r (sameDensity_swapAmp h))

noncomputable def noiseInstrument {s : ℝ} (hs : 0 ≤ s) : Instrument where
  entry r a' a :=
    let p := Nat.unpair r
    let z' := Nat.unpair a'
    let z := Nat.unpair a
    if z'.1 = z.1 ∧ p.1 ≤ z.2 ∧ z'.2 + p.1 = z.2 + p.2 then
      (coefficient s p.1 p.2 (z.2 - p.1) : ℂ)
    else 0
  complete i j := by
    let zi := Nat.unpair i
    let zj := Nat.unpair j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have htr := Complex.ofRealCLM.hasSum (phi_trace_eq_one hs zi.2)
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one] at htr
      have hinj : Function.Injective (fun p : ℕ × ℕ =>
          (Nat.pair p.1 p.2, Nat.pair zi.1 (zi.2 - p.1 + p.2))) := by
        intro ⟨l1, g1⟩ ⟨l2, g2⟩ h
        have h1 := congrArg Nat.unpair (Prod.mk.inj h).1
        simp only [Nat.unpair_pair] at h1
        exact h1
      rw [← hinj.hasSum_iff]
      · refine htr.congr_fun fun ⟨l, g⟩ => ?_
        simp only [Function.comp_apply, Nat.unpair_pair]
        by_cases hlm : l ≤ zi.2
        · have hsub : zi.2 - l + g + l = zi.2 + g := by omega
          rw [if_pos hlm, if_pos ⟨rfl, hlm, hsub⟩, Complex.star_def,
              Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]
        · rw [if_neg hlm, if_neg (by intro hc; exact hlm hc.2.1), star_zero, zero_mul, Complex.ofReal_zero]
      · intro ⟨r, a'⟩ hne
        dsimp only
        split_ifs with hc
        · exfalso; apply hne
          refine ⟨Nat.unpair r, Prod.ext (Nat.pair_unpair r) ?_⟩
          have h1 := Nat.pair_unpair a'
          have h2 : zi.1 = (Nat.unpair a').1 := hc.1.symm
          have h3 : zi.2 - (Nat.unpair r).1 + (Nat.unpair r).2 = (Nat.unpair a').2 := by
            have ha := hc.2.1; have hb := hc.2.2; dsimp [zi]; omega
          change Nat.pair zi.1 (zi.2 - (Nat.unpair r).1 + (Nat.unpair r).2) = a'
          rw [h2, h3, h1]
        · simp
    · rw [if_neg hij]
      refine (hasSum_zero (α := ℂ)).congr_fun fun ⟨r, a'⟩ => ?_
      dsimp only
      split_ifs with h1 h2
      · exfalso; apply hij
        have heq : Nat.unpair i = Nat.unpair j := Prod.ext (by omega) (by omega)
        rw [← Nat.pair_unpair i, ← Nat.pair_unpair j, heq]
      · simp
      · simp
      · simp

lemma hasSum_coeff_sq_unital {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    HasSum (fun w : ℕ × ℕ => if w.2 ≤ p then coefficient t w.1 w.2 (p - w.2) ^ 2 else 0) 1 := by
  have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (phi_trace_eq_one ht p)
  refine h.congr_fun fun ⟨l, g⟩ => ?_
  change (if g ≤ p then coefficient t l g (p - g) ^ 2 else 0) =
    (if g ≤ p then coefficient t g l (p - g) ^ 2 else 0)
  by_cases hgp : g ≤ p
  · rw [if_pos hgp, if_pos hgp, coefficient_symm]
  · rw [if_neg hgp, if_neg hgp]

lemma throughChannel_sqNorm_hasSum {t : ℝ} (ht : 0 ≤ t) {ψ : Amplitude} (hψ : L2 ψ) :
    (∀ z : ℕ × ℕ, L2 (throughChannel t z.1 z.2 ψ)) ∧
    HasSum (fun z : ℕ × ℕ => sqNorm (throughChannel t z.1 z.2 ψ)) (sqNorm ψ) := by
  let f : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun ⟨⟨l, g⟩, ⟨a, b⟩⟩ =>
    ‖throughChannel t l g ψ a b‖ ^ 2
  let E : (ℕ × ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun ⟨⟨a, m, rB⟩, ⟨l, g⟩⟩ =>
    if l ≤ m then coefficient t l g (m - l) ^ 2 * ‖ψ (Nat.pair a m) rB‖ ^ 2 else 0
  have hE_inner : ∀ x : ℕ × ℕ × ℕ,
      HasSum (fun z : ℕ × ℕ => E (x, z)) (‖ψ (Nat.pair x.1 x.2.1) x.2.2‖ ^ 2) := by
    intro ⟨a, m, rB⟩
    have h := (phi_trace_eq_one ht m).mul_right (‖ψ (Nat.pair a m) rB‖ ^ 2)
    rw [one_mul] at h
    refine h.congr_fun fun ⟨l, g⟩ => by dsimp [E]; split_ifs <;> ring
  let e3 : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ) :=
    { toFun := fun ⟨a, m, rB⟩ => (Nat.pair a m, rB)
      invFun := fun ⟨u, rB⟩ => ((Nat.unpair u).1, (Nat.unpair u).2, rB)
      left_inv := fun ⟨a, m, rB⟩ => by simp
      right_inv := fun ⟨u, rB⟩ => by simp }
  have hψ_3 : HasSum (fun x : ℕ × ℕ × ℕ => ‖ψ (Nat.pair x.1 x.2.1) x.2.2‖ ^ 2) (sqNorm ψ) :=
    e3.hasSum_iff.mpr hψ.hasSum
  have hE_sum : HasSum E (sqNorm ψ) := by
    have hs : Summable E := by
      rw [summable_prod_of_nonneg (fun _ => by dsimp [E]; split_ifs <;> positivity)]
      exact ⟨fun x => (hE_inner x).summable,
        hψ_3.summable.congr fun x => (hE_inner x).tsum_eq.symm⟩
    have heq : (∑' q, E q) = sqNorm ψ := by
      rw [hs.tsum_prod, show (∑' x : ℕ × ℕ × ℕ, ∑' z : ℕ × ℕ, E (x, z)) =
          ∑' x : ℕ × ℕ × ℕ, ‖ψ (Nat.pair x.1 x.2.1) x.2.2‖ ^ 2 by
        congr 1; funext x; exact (hE_inner x).tsum_eq]
      exact hψ_3.tsum_eq
    exact heq ▸ hs.hasSum
  let e_sub : {q : (ℕ × ℕ × ℕ) × (ℕ × ℕ) // q.2.1 ≤ q.1.2.1} ≃
      {z : (ℕ × ℕ) × (ℕ × ℕ) // z.1.2 ≤ (Nat.unpair z.2.2).2} :=
    { toFun := fun ⟨⟨⟨a, m, rB⟩, ⟨l, g⟩⟩, _⟩ =>
        ⟨((l, g), (a, Nat.pair rB (m - l + g))), by simp⟩
      invFun := fun ⟨⟨⟨l, g⟩, ⟨a, b⟩⟩, _⟩ =>
        ⟨((a, (Nat.unpair b).2 - g + l, (Nat.unpair b).1), (l, g)), by dsimp; omega⟩
      left_inv := fun ⟨⟨⟨a, m, rB⟩, ⟨l, g⟩⟩, h⟩ => by
        dsimp only at h
        apply Subtype.ext; dsimp only; simp; omega
      right_inv := fun ⟨⟨⟨l, g⟩, ⟨a, b⟩⟩, h⟩ => by
        dsimp only at h
        apply Subtype.ext; dsimp only
        rw [show (Nat.unpair b).2 - g + l - l + g = (Nat.unpair b).2 by omega, Nat.pair_unpair] }
  have hE_sub : HasSum (fun q : {q : (ℕ × ℕ × ℕ) × (ℕ × ℕ) // q.2.1 ≤ q.1.2.1} => E q.1) (sqNorm ψ) := by
    have hsup : Function.support E ⊆ {q : (ℕ × ℕ × ℕ) × (ℕ × ℕ) | q.2.1 ≤ q.1.2.1} := by
      intro q hq; by_contra hnot; apply hq; dsimp [E]; exact if_neg hnot
    exact (hasSum_subtype_iff_of_support_subset hsup).mpr hE_sum
  have hf_sub : HasSum (fun z : {z : (ℕ × ℕ) × (ℕ × ℕ) // z.1.2 ≤ (Nat.unpair z.2.2).2} => f z.1) (sqNorm ψ) := by
    have h := e_sub.symm.hasSum_iff.mpr hE_sub
    refine h.congr_fun fun ⟨⟨⟨l, g⟩, ⟨a, b⟩⟩, hb⟩ => ?_
    have he_val : (e_sub.symm ⟨((l, g), (a, b)), hb⟩).1 =
        ((a, (Nat.unpair b).2 - g + l, (Nat.unpair b).1), (l, g)) := rfl
    change f ((l, g), (a, b)) = E (e_sub.symm ⟨((l, g), (a, b)), hb⟩).1
    rw [he_val]
    dsimp only [E, f, throughChannel]
    rw [if_pos hb, if_pos (Nat.le_add_left l _), norm_mul, mul_pow,
        Complex.norm_real, Real.norm_of_nonneg (coefficient_nonneg _ _ _),
        Nat.add_sub_cancel]
  have hφ_sum : HasSum f (sqNorm ψ) := by
    have hsup : Function.support f ⊆ {z : (ℕ × ℕ) × (ℕ × ℕ) | z.1.2 ≤ (Nat.unpair z.2.2).2} := by
      intro ⟨⟨l, g⟩, ⟨a, b⟩⟩ hz; by_contra hnot; apply hz
      dsimp only [f, throughChannel]
      have hgt : ¬ g ≤ (Nat.unpair b).2 := hnot
      rw [if_neg hgt, norm_zero, zero_pow (by norm_num)]
    exact (hasSum_subtype_iff_of_support_subset hsup).mp hf_sub
  have hl2 : ∀ z : ℕ × ℕ, L2 (throughChannel t z.1 z.2 ψ) := fun z =>
    Summable.comp_injective hφ_sum.summable (i := fun ab : ℕ × ℕ => (z, ab))
      fun _ _ h => (Prod.mk.inj h).2
  have hsq_s : Summable (fun z : ℕ × ℕ => sqNorm (throughChannel t z.1 z.2 ψ)) :=
    ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hφ_sum.summable).2
  have hsq_eq : (∑' z : ℕ × ℕ, sqNorm (throughChannel t z.1 z.2 ψ)) = sqNorm ψ := by
    calc
      (∑' z : ℕ × ℕ, sqNorm (throughChannel t z.1 z.2 ψ))
          = ∑' z : ℕ × ℕ, ∑' ab : ℕ × ℕ, f (z, ab) := rfl
      _ = ∑' q : (ℕ × ℕ) × (ℕ × ℕ), f q := hφ_sum.summable.tsum_prod.symm
      _ = sqNorm ψ := hφ_sum.tsum_eq
  exact ⟨hl2, hsq_eq ▸ hsq_s.hasSum⟩

lemma throughChannel_l2 {t : ℝ} (ht : 0 ≤ t) (l g : ℕ) {ψ : Amplitude} (hψ : L2 ψ) :
    L2 (throughChannel t l g ψ) :=
  (throughChannel_sqNorm_hasSum ht hψ).1 (l, g)

private noncomputable def compAmp (s t₂ : ℝ) (w : (ℕ × ℕ) × (ℕ × ℕ)) (p : ℕ) : ℝ :=
  if w.2.2 ≤ p ∧ w.1.2 ≤ p - w.2.2 + w.2.1 then
    coefficient t₂ w.2.1 w.2.2 (p - w.2.2) *
      coefficient s w.1.1 w.1.2 (p - w.2.2 + w.2.1 - w.1.2)
  else 0

private def compIn (w : (ℕ × ℕ) × (ℕ × ℕ)) (p : ℕ) : ℕ :=
  p - w.2.2 + w.2.1 - w.1.2 + w.1.1

private lemma through_noise_eq {s t₂ : ℝ} (hs : 0 ≤ s) (r : ℕ) (l2 g2 : ℕ)
    (ψ : Amplitude) (a b : ℕ) :
    throughChannel t₂ l2 g2 (onAlice (noiseInstrument hs) r ψ) a b =
    let p := (Nat.unpair b).2
    let rB := (Nat.unpair b).1
    let w : (ℕ × ℕ) × (ℕ × ℕ) := (Nat.unpair r, (l2, g2))
    (compAmp s t₂ w p : ℂ) * ψ (Nat.pair a (compIn w p)) rB := by
  dsimp only [throughChannel, onAlice, compAmp, compIn]
  let p := (Nat.unpair b).2
  let rB := (Nat.unpair b).1
  let l1 := (Nat.unpair r).1
  let g1 := (Nat.unpair r).2
  by_cases hg2 : g2 ≤ p
  · rw [if_pos hg2]
    let q := p - g2 + l2
    by_cases hg1 : g1 ≤ q
    · rw [if_pos ⟨hg2, hg1⟩]
      rw [tsum_eq_single (Nat.pair a (q - g1 + l1))]
      · dsimp [noiseInstrument]
        simp only [Nat.unpair_pair, true_and]
        rw [if_pos ⟨by omega, by omega⟩, show q - g1 + l1 - l1 = q - g1 by omega,
            Complex.ofReal_mul, mul_assoc]
      · intro x hx
        dsimp [noiseInstrument]
        simp only [Nat.unpair_pair]
        split_ifs with hc
        · exfalso; apply hx
          have h1 : (Nat.unpair x).1 = a := hc.1.symm
          have h2 : (Nat.unpair x).2 = q - g1 + l1 := by
            have := hc.2.1; have := hc.2.2; omega
          rw [← Nat.pair_unpair x, h1, h2]
        · simp
    · rw [if_neg (by intro h; exact hg1 h.2), Complex.ofReal_zero, zero_mul]
      have h0 : ∀ x : ℕ, (noiseInstrument hs).entry r (Nat.pair a q) x * ψ x rB = 0 := by
        intro x; dsimp [noiseInstrument]; simp only [Nat.unpair_pair]
        rw [if_neg (by omega), zero_mul]
      have ht0 : (∑' x : ℕ, (noiseInstrument hs).entry r (Nat.pair a q) x * ψ x rB) = 0 := by
        simp_rw [h0]; exact tsum_zero
      rw [show (∑' i : ℕ, (noiseInstrument hs).entry r (Nat.pair a ((Nat.unpair b).2 - g2 + l2)) i * ψ i (Nat.unpair b).1) = 0 from ht0, mul_zero]
  · rw [if_neg hg2, if_neg (by intro h; exact hg2 h.1), Complex.ofReal_zero, zero_mul]

private lemma compAmp_nonneg (s t₂ : ℝ) (w : (ℕ × ℕ) × (ℕ × ℕ)) (p : ℕ) :
    0 ≤ compAmp s t₂ w p := by
  dsimp [compAmp]; split_ifs
  · exact mul_nonneg (coefficient_nonneg _ _ _) (coefficient_nonneg _ _ _)
  · exact le_rfl

private lemma hasSum_compAmp_sq {s t₂ : ℝ} (hs : 0 ≤ s) (ht₂ : 0 ≤ t₂) (p : ℕ) :
    HasSum (fun w : (ℕ × ℕ) × (ℕ × ℕ) => compAmp s t₂ w p ^ 2) 1 := by
  have h1 : ∀ z2 : ℕ × ℕ, HasSum (fun z1 : ℕ × ℕ => compAmp s t₂ (z1, z2) p ^ 2)
      (if z2.2 ≤ p then coefficient t₂ z2.1 z2.2 (p - z2.2) ^ 2 else 0) := by
    intro ⟨l2, g2⟩
    by_cases hg2 : g2 ≤ p
    · rw [if_pos hg2]
      have h := (hasSum_coeff_sq_unital hs (p - g2 + l2)).mul_left
        (coefficient t₂ l2 g2 (p - g2) ^ 2)
      rw [mul_one] at h
      refine h.congr_fun fun ⟨l1, g1⟩ => ?_
      dsimp [compAmp]
      by_cases hg1 : g1 ≤ p - g2 + l2
      · rw [if_pos ⟨hg2, hg1⟩, if_pos hg1, mul_pow]
      · rw [if_neg (fun hc => hg1 hc.2), if_neg hg1, zero_pow (by norm_num), mul_zero]
    · rw [if_neg hg2]
      refine (hasSum_zero (α := ℝ)).congr_fun fun ⟨l1, g1⟩ => ?_
      dsimp [compAmp]; rw [if_neg (fun hc => hg2 hc.1), zero_pow (by norm_num)]
  have h2 := hasSum_coeff_sq_unital ht₂ p
  have hsw : Summable (fun w : (ℕ × ℕ) × (ℕ × ℕ) => compAmp s t₂ (w.2, w.1) p ^ 2) := by
    rw [summable_prod_of_nonneg (f := fun w : (ℕ × ℕ) × (ℕ × ℕ) => compAmp s t₂ (w.2, w.1) p ^ 2)
      (fun _ => sq_nonneg _)]
    refine ⟨fun z2 => (h1 z2).summable, ?_⟩
    have heq_f : (fun z2 : ℕ × ℕ => ∑' z1 : ℕ × ℕ, compAmp s t₂ (z1, z2) p ^ 2) =
        fun z2 : ℕ × ℕ => if z2.2 ≤ p then coefficient t₂ z2.1 z2.2 (p - z2.2) ^ 2 else 0 :=
      funext fun z2 => (h1 z2).tsum_eq
    rw [heq_f]; exact h2.summable
  have hs_all : Summable (fun w : (ℕ × ℕ) × (ℕ × ℕ) => compAmp s t₂ w p ^ 2) :=
    (Equiv.prodComm (ℕ × ℕ) (ℕ × ℕ)).summable_iff (f := fun w : (ℕ × ℕ) × (ℕ × ℕ) => compAmp s t₂ w p ^ 2) |>.mp hsw
  have heq : (∑' w : (ℕ × ℕ) × (ℕ × ℕ), compAmp s t₂ w p ^ 2) = 1 := by
    have hswap : (∑' w : (ℕ × ℕ) × (ℕ × ℕ), compAmp s t₂ (w.2, w.1) p ^ 2) =
        ∑' w : (ℕ × ℕ) × (ℕ × ℕ), compAmp s t₂ w p ^ 2 :=
      (Equiv.prodComm (ℕ × ℕ) (ℕ × ℕ)).tsum_eq (fun w : (ℕ × ℕ) × (ℕ × ℕ) => compAmp s t₂ w p ^ 2)
    rw [← hswap, hsw.tsum_prod]
    rw [show (fun z2 : ℕ × ℕ => ∑' z1 : ℕ × ℕ, compAmp s t₂ (z1, z2) p ^ 2) =
        fun z2 : ℕ × ℕ => if z2.2 ≤ p then coefficient t₂ z2.1 z2.2 (p - z2.2) ^ 2 else 0 from
      funext fun z2 => (h1 z2).tsum_eq]
    exact h2.tsum_eq
  exact heq ▸ hs_all.hasSum

private lemma comp_sum_eq_phi {s t₂ : ℝ} (hs : 0 ≤ s) (ht₂ : 0 ≤ t₂) (m1 m2 p1 p2 : ℕ) :
    HasSum (fun w : (ℕ × ℕ) × (ℕ × ℕ) =>
      if compIn w p1 = m1 ∧ compIn w p2 = m2 then
        compAmp s t₂ w p1 * compAmp s t₂ w p2
      else 0) (phiElem (t₂ + s) m1 m2 p1 p2) := by
  have hq : ∀ q : ℕ × ℕ,
      HasSum (fun w : (ℕ × ℕ) × (ℕ × ℕ) =>
        if (w.2.2 ≤ p1 ∧ w.2.2 ≤ p2 ∧ p1 - w.2.2 + w.2.1 = q.1 ∧ p2 - w.2.2 + w.2.1 = q.2) ∧
            (w.1.2 ≤ q.1 ∧ w.1.2 ≤ q.2 ∧ q.1 - w.1.2 + w.1.1 = m1 ∧ q.2 - w.1.2 + w.1.1 = m2) then
          compAmp s t₂ w p1 * compAmp s t₂ w p2
        else 0)
      (phiElem s m1 m2 q.1 q.2 * phiElem t₂ q.1 q.2 p1 p2) := by
    intro ⟨q1, q2⟩
    let a : ℕ × ℕ → ℝ := fun z =>
      if z.2 ≤ q1 ∧ z.2 ≤ q2 ∧ q1 + z.1 = m1 + z.2 ∧ q2 + z.1 = m2 + z.2 then
        coefficient s z.1 z.2 (q1 - z.2) * coefficient s z.1 z.2 (q2 - z.2)
      else 0
    let b : ℕ × ℕ → ℝ := fun z =>
      if z.2 ≤ p1 ∧ z.2 ≤ p2 ∧ p1 + z.1 = q1 + z.2 ∧ p2 + z.1 = q2 + z.2 then
        coefficient t₂ z.1 z.2 (p1 - z.2) * coefficient t₂ z.1 z.2 (p2 - z.2)
      else 0
    have h1 : HasSum a (phiElem s m1 m2 q1 q2) := phiElem_eq_tsum_coeff s m1 m2 q1 q2
    have h2 : HasSum b (phiElem t₂ q1 q2 p1 p2) := phiElem_eq_tsum_coeff t₂ q1 q2 p1 p2
    have ha0 : ∀ z, 0 ≤ a z := fun z => by
      dsimp [a]; split_ifs
      · exact mul_nonneg (coefficient_nonneg _ _ _) (coefficient_nonneg _ _ _)
      · exact le_rfl
    have hb0 : ∀ z, 0 ≤ b z := fun z => by
      dsimp [b]; split_ifs
      · exact mul_nonneg (coefficient_nonneg _ _ _) (coefficient_nonneg _ _ _)
      · exact le_rfl
    have hsn1 : Summable (fun z => ‖a z‖) := h1.summable.congr fun z => (Real.norm_of_nonneg (ha0 z)).symm
    have hsn2 : Summable (fun z => ‖b z‖) := h2.summable.congr fun z => (Real.norm_of_nonneg (hb0 z)).symm
    have hm_s : Summable (fun w : (ℕ × ℕ) × (ℕ × ℕ) => a w.1 * b w.2) :=
      summable_mul_of_summable_norm hsn1 hsn2
    have hm_eq : (∑' w : (ℕ × ℕ) × (ℕ × ℕ), a w.1 * b w.2) =
        phiElem s m1 m2 q1 q2 * phiElem t₂ q1 q2 p1 p2 := by
      rw [← tsum_mul_tsum_of_summable_norm hsn1 hsn2, h1.tsum_eq, h2.tsum_eq]
    have hm : HasSum (fun w : (ℕ × ℕ) × (ℕ × ℕ) => a w.1 * b w.2)
        (phiElem s m1 m2 q1 q2 * phiElem t₂ q1 q2 p1 p2) := hm_eq ▸ hm_s.hasSum
    refine hm.congr_fun fun ⟨⟨l1, g1⟩, ⟨l2, g2⟩⟩ => ?_
    dsimp [a, b, compAmp]
    by_cases hc : (g2 ≤ p1 ∧ g2 ≤ p2 ∧ p1 - g2 + l2 = q1 ∧ p2 - g2 + l2 = q2) ∧
        (g1 ≤ q1 ∧ g1 ≤ q2 ∧ q1 - g1 + l1 = m1 ∧ q2 - g1 + l1 = m2)
    · rcases hc with ⟨⟨hg21, hg22, hq1, hq2⟩, ⟨hg11, hg12, hm1, hm2⟩⟩
      have ha_eq : (if g1 ≤ q1 ∧ g1 ≤ q2 ∧ q1 + l1 = m1 + g1 ∧ q2 + l1 = m2 + g1 then
          coefficient s l1 g1 (q1 - g1) * coefficient s l1 g1 (q2 - g1) else 0) =
          coefficient s l1 g1 (q1 - g1) * coefficient s l1 g1 (q2 - g1) :=
        if_pos ⟨hg11, hg12, by omega, by omega⟩
      have hb_eq : (if g2 ≤ p1 ∧ g2 ≤ p2 ∧ p1 + l2 = q1 + g2 ∧ p2 + l2 = q2 + g2 then
          coefficient t₂ l2 g2 (p1 - g2) * coefficient t₂ l2 g2 (p2 - g2) else 0) =
          coefficient t₂ l2 g2 (p1 - g2) * coefficient t₂ l2 g2 (p2 - g2) :=
        if_pos ⟨hg21, hg22, by omega, by omega⟩
      have hc1 : (if g2 ≤ p1 ∧ g1 ≤ p1 - g2 + l2 then
          coefficient t₂ l2 g2 (p1 - g2) * coefficient s l1 g1 (p1 - g2 + l2 - g1) else 0) =
          coefficient t₂ l2 g2 (p1 - g2) * coefficient s l1 g1 (q1 - g1) := by
        rw [if_pos ⟨hg21, by omega⟩, hq1]
      have hc2 : (if g2 ≤ p2 ∧ g1 ≤ p2 - g2 + l2 then
          coefficient t₂ l2 g2 (p2 - g2) * coefficient s l1 g1 (p2 - g2 + l2 - g1) else 0) =
          coefficient t₂ l2 g2 (p2 - g2) * coefficient s l1 g1 (q2 - g1) := by
        rw [if_pos ⟨hg22, by omega⟩, hq2]
      rw [if_pos ⟨⟨hg21, hg22, hq1, hq2⟩, ⟨hg11, hg12, hm1, hm2⟩⟩, ha_eq, hb_eq, hc1, hc2]
      ring
    · rw [if_neg hc]
      by_cases h1c : g1 ≤ q1 ∧ g1 ≤ q2 ∧ q1 + l1 = m1 + g1 ∧ q2 + l1 = m2 + g1
      · rw [if_pos h1c, if_neg (show ¬(g2 ≤ p1 ∧ g2 ≤ p2 ∧ p1 + l2 = q1 + g2 ∧ p2 + l2 = q2 + g2) by omega), mul_zero]
      · rw [if_neg h1c, zero_mul]
  have hphi := phi_comp_hasSum hs ht₂ m1 m2 p1 p2
  rw [add_comm s t₂] at hphi
  let G : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ := fun ⟨q, w⟩ =>
    if (w.2.2 ≤ p1 ∧ w.2.2 ≤ p2 ∧ p1 - w.2.2 + w.2.1 = q.1 ∧ p2 - w.2.2 + w.2.1 = q.2) ∧
        (w.1.2 ≤ q.1 ∧ w.1.2 ≤ q.2 ∧ q.1 - w.1.2 + w.1.1 = m1 ∧ q.2 - w.1.2 + w.1.1 = m2) then
      compAmp s t₂ w p1 * compAmp s t₂ w p2
    else 0
  have hG0 : ∀ x, 0 ≤ G x := fun ⟨_, _⟩ => by
    dsimp [G]; split_ifs
    · exact mul_nonneg (compAmp_nonneg _ _ _ _) (compAmp_nonneg _ _ _ _)
    · exact le_rfl
  have hGs : Summable G := by
    rw [summable_prod_of_nonneg (f := G) hG0]
    refine ⟨fun q => (hq q).summable, ?_⟩
    rw [show (fun q : ℕ × ℕ => ∑' w : (ℕ × ℕ) × (ℕ × ℕ), G (q, w)) =
        fun q : ℕ × ℕ => phiElem s m1 m2 q.1 q.2 * phiElem t₂ q.1 q.2 p1 p2 from
      funext fun q => (hq q).tsum_eq]
    exact hphi.summable
  have hGsw : Summable (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => G (p.2, p.1)) :=
    (Equiv.prodComm ((ℕ × ℕ) × (ℕ × ℕ)) (ℕ × ℕ)).summable_iff (f := G) |>.mpr hGs
  have hG_s2 : Summable (fun w : (ℕ × ℕ) × (ℕ × ℕ) => ∑' q : ℕ × ℕ, G (q, w)) :=
    ((summable_prod_of_nonneg (f := fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => G (p.2, p.1))
      (fun p => hG0 (p.2, p.1))).mp hGsw).2
  have hG_eq : (∑' w : (ℕ × ℕ) × (ℕ × ℕ), ∑' q : ℕ × ℕ, G (q, w)) = phiElem (t₂ + s) m1 m2 p1 p2 := by
    rw [Summable.tsum_comm (f := fun q w => G (q, w)) hGs]
    rw [show (fun q : ℕ × ℕ => ∑' w : (ℕ × ℕ) × (ℕ × ℕ), G (q, w)) =
        fun q : ℕ × ℕ => phiElem s m1 m2 q.1 q.2 * phiElem t₂ q.1 q.2 p1 p2 from
      funext fun q => (hq q).tsum_eq]
    exact hphi.tsum_eq
  refine (hG_eq ▸ hG_s2.hasSum).congr_fun fun w => ?_
  by_cases hw : (w.2.2 ≤ p1 ∧ w.1.2 ≤ p1 - w.2.2 + w.2.1) ∧
      (w.2.2 ≤ p2 ∧ w.1.2 ≤ p2 - w.2.2 + w.2.1) ∧
      (compIn w p1 = m1 ∧ compIn w p2 = m2)
  · rw [if_pos hw.2.2]
    rw [tsum_eq_single (p1 - w.2.2 + w.2.1, p2 - w.2.2 + w.2.1)]
    · dsimp only [G, compIn] at hw ⊢
      rw [if_pos ⟨⟨hw.1.1, hw.2.1.1, rfl, rfl⟩, ⟨hw.1.2, hw.2.1.2, hw.2.2.1, hw.2.2.2⟩⟩]
    · intro ⟨q1, q2⟩ hne
      dsimp only [G]
      exact if_neg fun hc => hne (Prod.ext hc.1.2.2.1.symm hc.1.2.2.2.symm)
  · have hzero : (∑' q : ℕ × ℕ, G (q, w)) = 0 := by
      have h0 : ∀ q : ℕ × ℕ, G (q, w) = 0 := fun ⟨q1, q2⟩ =>
        if_neg fun hc => hw ⟨⟨hc.1.1, by omega⟩, ⟨hc.1.2.1, by omega⟩,
          ⟨by dsimp [compIn]; omega, by dsimp [compIn]; omega⟩⟩
      simp_rw [h0]; exact tsum_zero
    rw [hzero]
    by_cases hm : compIn w p1 = m1 ∧ compIn w p2 = m2
    · rw [if_pos hm]
      dsimp only [compAmp]
      by_cases h1 : w.2.2 ≤ p1 ∧ w.1.2 ≤ p1 - w.2.2 + w.2.1
      · by_cases h2 : w.2.2 ≤ p2 ∧ w.1.2 ≤ p2 - w.2.2 + w.2.1
        · exact False.elim (hw ⟨h1, h2, hm⟩)
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · rw [if_neg hm]

lemma sameDensity_comp_channel {ι₁ ι₂ : Type} {t₂ s : ℝ} (ht₂ : 0 ≤ t₂) (hs : 0 ≤ s)
    {u : ι₁ → Amplitude} {v : ι₂ → Amplitude} (h : SameDensity u v) :
    SameDensity
      (fun p : ι₁ × (ℕ × (ℕ × ℕ)) =>
        throughChannel t₂ p.2.2.1 p.2.2.2 (onAlice (noiseInstrument hs) p.2.1 (u p.1)))
      (fun q : ι₂ × (ℕ × ℕ) => throughChannel (t₂ + s) q.2.1 q.2.2 (v q.1)) := by
  rcases h with ⟨hu, hv, hsu, hsv, hden⟩
  have hsu' : Summable (fun p : ι₁ × (ℕ × (ℕ × ℕ)) =>
      sqNorm (throughChannel t₂ p.2.2.1 p.2.2.2 (onAlice (noiseInstrument hs) p.2.1 (u p.1)))) := by
    have hmid : Summable (fun q : ι₁ × ℕ => sqNorm (onAlice (noiseInstrument hs) q.2 (u q.1))) := by
      rw [summable_prod_of_nonneg (fun _ => sqNorm_nonneg _)]
      exact ⟨fun i => (onAlice_sqNorm_sum (noiseInstrument hs) (hu i)).1,
        Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sqNorm_nonneg _)
          (fun i => (onAlice_sqNorm_sum (noiseInstrument hs) (hu i)).2) hsu⟩
    let e : ι₁ × (ℕ × (ℕ × ℕ)) ≃ (ι₁ × ℕ) × (ℕ × ℕ) :=
      (Equiv.prodAssoc ι₁ ℕ (ℕ × ℕ)).symm
    have hRHS : Summable (fun q : (ι₁ × ℕ) × (ℕ × ℕ) =>
        sqNorm (throughChannel t₂ q.2.1 q.2.2 (onAlice (noiseInstrument hs) q.1.2 (u q.1.1)))) := by
      rw [summable_prod_of_nonneg (fun _ => sqNorm_nonneg _)]
      exact ⟨fun q => (throughChannel_sqNorm_hasSum ht₂ (onAlice_l2 (noiseInstrument hs) q.2 (hu q.1))).2.summable,
        hmid.congr fun q => (throughChannel_sqNorm_hasSum ht₂ (onAlice_l2 (noiseInstrument hs) q.2 (hu q.1))).2.tsum_eq.symm⟩
    exact e.summable_iff.mpr hRHS
  have hsv' : Summable (fun q : ι₂ × (ℕ × ℕ) => sqNorm (throughChannel (t₂ + s) q.2.1 q.2.2 (v q.1))) := by
    rw [summable_prod_of_nonneg (fun _ => sqNorm_nonneg _)]
    exact ⟨fun j => (throughChannel_sqNorm_hasSum (by linarith) (hv j)).2.summable,
      hsv.congr fun j => (throughChannel_sqNorm_hasSum (by linarith) (hv j)).2.tsum_eq.symm⟩
  refine ⟨fun p => throughChannel_l2 ht₂ p.2.2.1 p.2.2.2 (onAlice_l2 (noiseInstrument hs) p.2.1 (hu p.1)),
    fun q => throughChannel_l2 (by linarith) q.2.1 q.2.2 (hv q.1), hsu', hsv', ?_⟩
  intro a1 b1 a2 b2
  let rB1 := (Nat.unpair b1).1
  let p1 := (Nat.unpair b1).2
  let rB2 := (Nat.unpair b2).1
  let p2 := (Nat.unpair b2).2
  have hlhs_eq :
      (∑' p : ι₁ × (ℕ × (ℕ × ℕ)),
        throughChannel t₂ p.2.2.1 p.2.2.2 (onAlice (noiseInstrument hs) p.2.1 (u p.1)) a1 b1 *
        star (throughChannel t₂ p.2.2.1 p.2.2.2 (onAlice (noiseInstrument hs) p.2.1 (u p.1)) a2 b2)) =
      ∑' m : ℕ × ℕ, ((phiElem (t₂ + s) m.1 m.2 p1 p2 : ℝ) : ℂ) *
        (∑' i : ι₁, u i (Nat.pair a1 m.1) rB1 * star (u i (Nat.pair a2 m.2) rB2)) := by
    let eW : (ℕ × (ℕ × ℕ)) ≃ ((ℕ × ℕ) × (ℕ × ℕ)) :=
      Equiv.prodCongr
        { toFun := Nat.unpair
          invFun := fun p => Nat.pair p.1 p.2
          left_inv := Nat.pair_unpair
          right_inv := fun p => Nat.unpair_pair p.1 p.2 }
        (Equiv.refl (ℕ × ℕ))
    have hreidx : (∑' p : ι₁ × (ℕ × (ℕ × ℕ)),
        throughChannel t₂ p.2.2.1 p.2.2.2 (onAlice (noiseInstrument hs) p.2.1 (u p.1)) a1 b1 *
        star (throughChannel t₂ p.2.2.1 p.2.2.2 (onAlice (noiseInstrument hs) p.2.1 (u p.1)) a2 b2)) =
      ∑' p : ι₁ × ((ℕ × ℕ) × (ℕ × ℕ)),
        ((compAmp s t₂ p.2 p1 * compAmp s t₂ p.2 p2 : ℝ) : ℂ) *
          (u p.1 (Nat.pair a1 (compIn p.2 p1)) rB1 * star (u p.1 (Nat.pair a2 (compIn p.2 p2)) rB2)) := by
      rw [← (Equiv.prodCongr (Equiv.refl ι₁) eW).symm.tsum_eq]
      congr 1; funext ⟨i, w⟩
      dsimp [eW, Equiv.prodCongr_apply, Equiv.refl_apply]
      rw [through_noise_eq hs, through_noise_eq hs]
      simp [Nat.unpair_pair, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    rw [hreidx]
    let term : (ι₁ × ((ℕ × ℕ) × (ℕ × ℕ))) → ℂ := fun ⟨i, w⟩ =>
      ((compAmp s t₂ w p1 * compAmp s t₂ w p2 : ℝ) : ℂ) *
        (u i (Nat.pair a1 (compIn w p1)) rB1 * star (u i (Nat.pair a2 (compIn w p2)) rB2))
    let G : (ℕ × ℕ) × (ι₁ × ((ℕ × ℕ) × (ℕ × ℕ))) → ℂ := fun ⟨m, p⟩ =>
      if compIn p.2 p1 = m.1 ∧ compIn p.2 p2 = m.2 then term p else 0
    have hnorm_bound : ∀ p : ι₁ × ((ℕ × ℕ) × (ℕ × ℕ)),
        ‖term p‖ ≤ sqNorm (u p.1) * ((compAmp s t₂ p.2 p1 ^ 2 + compAmp s t₂ p.2 p2 ^ 2) / 2) := by
      intro ⟨i, w⟩
      dsimp [term]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (compAmp_nonneg _ _ _ _) (compAmp_nonneg _ _ _ _))]
      have h1 := norm_mul_star_le_sqNorm (hu i) (Nat.pair a1 (compIn w p1)) rB1 (Nat.pair a2 (compIn w p2)) rB2
      have h2 : compAmp s t₂ w p1 * compAmp s t₂ w p2 ≤ (compAmp s t₂ w p1 ^ 2 + compAmp s t₂ w p2 ^ 2) / 2 := by
        nlinarith [sq_nonneg (compAmp s t₂ w p1 - compAmp s t₂ w p2)]
      calc
        compAmp s t₂ w p1 * compAmp s t₂ w p2 *
            ‖u i (Nat.pair a1 (compIn w p1)) rB1 * star (u i (Nat.pair a2 (compIn w p2)) rB2)‖
            ≤ compAmp s t₂ w p1 * compAmp s t₂ w p2 * sqNorm (u i) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg (compAmp_nonneg _ _ _ _) (compAmp_nonneg _ _ _ _))
        _ ≤ (compAmp s t₂ w p1 ^ 2 + compAmp s t₂ w p2 ^ 2) / 2 * sqNorm (u i) :=
              mul_le_mul_of_nonneg_right h2 (sqNorm_nonneg _)
        _ = _ := mul_comm _ _
    have hterm_ns : Summable (fun p => ‖term p‖) := by
      have h12 : HasSum (fun w : (ℕ × ℕ) × (ℕ × ℕ) => (compAmp s t₂ w p1 ^ 2 + compAmp s t₂ w p2 ^ 2) / 2) 1 := by
        simpa only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using
          ((hasSum_compAmp_sq hs ht₂ p1).add (hasSum_compAmp_sq hs ht₂ p2)).div_const 2
      have hdom : Summable (fun p : ι₁ × ((ℕ × ℕ) × (ℕ × ℕ)) =>
          sqNorm (u p.1) * ((compAmp s t₂ p.2 p1 ^ 2 + compAmp s t₂ p.2 p2 ^ 2) / 2)) := by
        rw [summable_prod_of_nonneg (f := fun p : ι₁ × ((ℕ × ℕ) × (ℕ × ℕ)) =>
          sqNorm (u p.1) * ((compAmp s t₂ p.2 p1 ^ 2 + compAmp s t₂ p.2 p2 ^ 2) / 2))
          (fun _ => mul_nonneg (sqNorm_nonneg _)
            (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)))]
        refine ⟨fun i => h12.summable.mul_left (sqNorm (u i)), ?_⟩
        rw [show (fun i : ι₁ => ∑' w : (ℕ × ℕ) × (ℕ × ℕ),
            sqNorm (u i) * ((compAmp s t₂ w p1 ^ 2 + compAmp s t₂ w p2 ^ 2) / 2)) =
            fun i : ι₁ => sqNorm (u i) from funext fun i => by
          rw [tsum_mul_left, h12.tsum_eq, mul_one]]
        exact hsu
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_bound hdom
    have hG_ns : Summable (fun x => ‖G x‖) := by
      let S : Set ((ℕ × ℕ) × (ι₁ × ((ℕ × ℕ) × (ℕ × ℕ)))) :=
        {x | compIn x.2.2 p1 = x.1.1 ∧ compIn x.2.2 p2 = x.1.2}
      let eG : S ≃ ι₁ × ((ℕ × ℕ) × (ℕ × ℕ)) :=
        { toFun := fun ⟨⟨_, p⟩, _⟩ => p
          invFun := fun p => ⟨((compIn p.2 p1, compIn p.2 p2), p), ⟨rfl, rfl⟩⟩
          left_inv := fun ⟨⟨⟨m1, m2⟩, p⟩, ⟨h1, h2⟩⟩ => by
            apply Subtype.ext; dsimp only at h1 h2 ⊢; rw [h1, h2]
          right_inv := fun _ => rfl }
      have hsub : Summable (fun y : S => ‖term (eG y)‖) :=
        (eG.summable_iff (f := fun p => ‖term p‖)).mpr hterm_ns
      have hsub' : Summable (fun y : S => ‖G y.1‖) :=
        hsub.congr fun ⟨⟨m, p⟩, h⟩ => by
          have h' : compIn p.2 p1 = m.1 ∧ compIn p.2 p2 = m.2 := h
          change ‖term p‖ = ‖G (m, p)‖; dsimp only [G]; rw [if_pos h']
      have hsup : Function.support (fun x => ‖G x‖) ⊆ S := by
        intro x hx; by_contra hnot; apply hx
        have hnot' : ¬(compIn x.2.2 p1 = x.1.1 ∧ compIn x.2.2 p2 = x.1.2) := hnot
        dsimp only [G]; rw [if_neg hnot', norm_zero]
      exact ((hasSum_subtype_iff_of_support_subset hsup).mp hsub'.hasSum).summable
    have hG_s := Summable.of_norm hG_ns
    have hstepA : (∑' p, term p) = ∑' m : ℕ × ℕ, ∑' p, G (m, p) := by
      have h1 : (∑' p, term p) = ∑' p, ∑' m : ℕ × ℕ, G (m, p) := by
        congr 1; funext p
        rw [tsum_eq_single (compIn p.2 p1, compIn p.2 p2)]
        · simp [G]
        · intro ⟨m1, m2⟩ hne; simp [G]; intro h1 h2; exfalso; apply hne; ext <;> omega
      rw [h1]
      exact Summable.tsum_comm (f := fun m p => G (m, p)) hG_s
    change (∑' p, term p) = _
    rw [hstepA]
    congr 1; funext ⟨m1, m2⟩
    have hm_s : Summable (fun p : ι₁ × ((ℕ × ℕ) × (ℕ × ℕ)) => G ((m1, m2), p)) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun p => by dsimp only [G]; split_ifs; exact le_rfl; simp) hterm_ns)
    rw [hm_s.tsum_prod]
    have hfac : (fun i : ι₁ => ∑' w : (ℕ × ℕ) × (ℕ × ℕ), G ((m1, m2), (i, w))) =
        fun i : ι₁ => ((phiElem (t₂ + s) m1 m2 p1 p2 : ℝ) : ℂ) *
          (u i (Nat.pair a1 m1) rB1 * star (u i (Nat.pair a2 m2) rB2)) := by
      funext i
      have hcs := Complex.ofRealCLM.hasSum (comp_sum_eq_phi hs ht₂ m1 m2 p1 p2)
      simp only [Complex.ofRealCLM_apply] at hcs
      have := hcs.mul_right (u i (Nat.pair a1 m1) rB1 * star (u i (Nat.pair a2 m2) rB2))
      rw [← this.tsum_eq]
      congr 1; funext w
      dsimp [G, term]
      by_cases hmw : compIn w p1 = m1 ∧ compIn w p2 = m2
      · rw [if_pos hmw, if_pos hmw, hmw.1, hmw.2]
      · rw [if_neg hmw, if_neg hmw, Complex.ofReal_zero, zero_mul]
    rw [hfac, tsum_mul_left]
  have hrhs_eq :
      (∑' q : ι₂ × (ℕ × ℕ),
        throughChannel (t₂ + s) q.2.1 q.2.2 (v q.1) a1 b1 *
        star (throughChannel (t₂ + s) q.2.1 q.2.2 (v q.1) a2 b2)) =
      ∑' m : ℕ × ℕ, ((phiElem (t₂ + s) m.1 m.2 p1 p2 : ℝ) : ℂ) *
        (∑' j : ι₂, v j (Nat.pair a1 m.1) rB1 * star (v j (Nat.pair a2 m.2) rB2)) := by
    let term : ι₂ × (ℕ × ℕ) → ℂ := fun ⟨j, ⟨l, g⟩⟩ =>
      ((if g ≤ p1 ∧ g ≤ p2 then
          coefficient (t₂ + s) l g (p1 - g) * coefficient (t₂ + s) l g (p2 - g)
        else 0 : ℝ) : ℂ) *
        (v j (Nat.pair a1 (p1 - g + l)) rB1 * star (v j (Nat.pair a2 (p2 - g + l)) rB2))
    let G : (ℕ × ℕ) × (ι₂ × (ℕ × ℕ)) → ℂ := fun ⟨m, ⟨j, ⟨l, g⟩⟩⟩ =>
      if p1 - g + l = m.1 ∧ p2 - g + l = m.2 then term (j, (l, g)) else 0
    have hreidx : ∀ q : ι₂ × (ℕ × ℕ),
        throughChannel (t₂ + s) q.2.1 q.2.2 (v q.1) a1 b1 *
        star (throughChannel (t₂ + s) q.2.1 q.2.2 (v q.1) a2 b2) = term q := by
      intro ⟨j, ⟨l, g⟩⟩
      dsimp [throughChannel, term, p1, rB1, p2, rB2]
      by_cases h1 : g ≤ (Nat.unpair b1).2 <;> by_cases h2 : g ≤ (Nat.unpair b2).2
      · simp [h1, h2, Complex.conj_ofReal, Complex.ofReal_mul]; ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hreidx]
    have hterm_ns : Summable (fun q => ‖term q‖) := by
      have h12 : HasSum (fun z : ℕ × ℕ =>
          ((if z.2 ≤ p1 then coefficient (t₂ + s) z.1 z.2 (p1 - z.2) ^ 2 else 0) +
            (if z.2 ≤ p2 then coefficient (t₂ + s) z.1 z.2 (p2 - z.2) ^ 2 else 0)) / 2) 1 := by
        simpa only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using
          ((hasSum_coeff_sq_unital (by linarith) p1).add
            (hasSum_coeff_sq_unital (by linarith) p2)).div_const 2
      have hdom : Summable (fun q : ι₂ × (ℕ × ℕ) =>
          sqNorm (v q.1) * (((if q.2.2 ≤ p1 then coefficient (t₂ + s) q.2.1 q.2.2 (p1 - q.2.2) ^ 2 else 0) +
            (if q.2.2 ≤ p2 then coefficient (t₂ + s) q.2.1 q.2.2 (p2 - q.2.2) ^ 2 else 0)) / 2)) := by
        rw [summable_prod_of_nonneg (f := fun q : ι₂ × (ℕ × ℕ) =>
          sqNorm (v q.1) * (((if q.2.2 ≤ p1 then coefficient (t₂ + s) q.2.1 q.2.2 (p1 - q.2.2) ^ 2 else 0) +
            (if q.2.2 ≤ p2 then coefficient (t₂ + s) q.2.1 q.2.2 (p2 - q.2.2) ^ 2 else 0)) / 2))
          (fun _ => mul_nonneg (sqNorm_nonneg _) (div_nonneg (add_nonneg (by split_ifs <;> positivity)
            (by split_ifs <;> positivity)) (by norm_num)))]
        refine ⟨fun j => h12.summable.mul_left (sqNorm (v j)), ?_⟩
        rw [show (fun j : ι₂ => ∑' z : ℕ × ℕ,
            sqNorm (v j) * (((if z.2 ≤ p1 then coefficient (t₂ + s) z.1 z.2 (p1 - z.2) ^ 2 else 0) +
              (if z.2 ≤ p2 then coefficient (t₂ + s) z.1 z.2 (p2 - z.2) ^ 2 else 0)) / 2)) =
            fun j : ι₂ => sqNorm (v j) from funext fun j => by
          rw [tsum_mul_left, h12.tsum_eq, mul_one]]
        exact hsv
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨j, ⟨l, g⟩⟩ => ?_) hdom
      dsimp [term]
      by_cases hc : g ≤ p1 ∧ g ≤ p2
      · rw [if_pos hc, if_pos hc.1, if_pos hc.2, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (coefficient_nonneg _ _ _) (coefficient_nonneg _ _ _))]
        have h1 := norm_mul_star_le_sqNorm (hv j) (Nat.pair a1 (p1 - g + l)) rB1 (Nat.pair a2 (p2 - g + l)) rB2
        have h2 : coefficient (t₂ + s) l g (p1 - g) * coefficient (t₂ + s) l g (p2 - g) ≤
            (coefficient (t₂ + s) l g (p1 - g) ^ 2 + coefficient (t₂ + s) l g (p2 - g) ^ 2) / 2 := by
          nlinarith [sq_nonneg (coefficient (t₂ + s) l g (p1 - g) - coefficient (t₂ + s) l g (p2 - g))]
        calc
          _ ≤ coefficient (t₂ + s) l g (p1 - g) * coefficient (t₂ + s) l g (p2 - g) * sqNorm (v j) :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg (coefficient_nonneg _ _ _) (coefficient_nonneg _ _ _))
          _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sqNorm_nonneg _)
          _ = _ := mul_comm _ _
      · rw [if_neg hc, Complex.ofReal_zero, zero_mul, norm_zero]
        exact mul_nonneg (sqNorm_nonneg _) (div_nonneg (add_nonneg (by split_ifs <;> positivity)
          (by split_ifs <;> positivity)) (by norm_num))
    have hG_ns : Summable (fun x => ‖G x‖) := by
      let S : Set ((ℕ × ℕ) × (ι₂ × (ℕ × ℕ))) :=
        {x | p1 - x.2.2.2 + x.2.2.1 = x.1.1 ∧ p2 - x.2.2.2 + x.2.2.1 = x.1.2}
      let eG : S ≃ ι₂ × (ℕ × ℕ) :=
        { toFun := fun ⟨⟨_, q⟩, _⟩ => q
          invFun := fun q => ⟨((p1 - q.2.2 + q.2.1, p2 - q.2.2 + q.2.1), q), ⟨rfl, rfl⟩⟩
          left_inv := fun ⟨⟨⟨m1, m2⟩, q⟩, ⟨h1, h2⟩⟩ => by
            apply Subtype.ext; dsimp only at h1 h2 ⊢; rw [h1, h2]
          right_inv := fun _ => rfl }
      have hsub : Summable (fun y : S => ‖term (eG y)‖) :=
        (eG.summable_iff (f := fun q => ‖term q‖)).mpr hterm_ns
      have hsub' : Summable (fun y : S => ‖G y.1‖) :=
        hsub.congr fun ⟨⟨m, ⟨j, ⟨l, g⟩⟩⟩, h⟩ => by
          have h' : p1 - g + l = m.1 ∧ p2 - g + l = m.2 := h
          change ‖term (j, (l, g))‖ = ‖G (m, (j, (l, g)))‖; dsimp only [G]; rw [if_pos h']
      have hsup : Function.support (fun x => ‖G x‖) ⊆ S := by
        intro ⟨m, ⟨j, ⟨l, g⟩⟩⟩ hx; by_contra hnot; apply hx
        have hnot' : ¬(p1 - g + l = m.1 ∧ p2 - g + l = m.2) := hnot
        dsimp only [G]; rw [if_neg hnot', norm_zero]
      exact ((hasSum_subtype_iff_of_support_subset hsup).mp hsub'.hasSum).summable
    have hG_s := Summable.of_norm hG_ns
    have hstepA : (∑' q, term q) = ∑' m : ℕ × ℕ, ∑' q, G (m, q) := by
      have h1 : (∑' q, term q) = ∑' q, ∑' m : ℕ × ℕ, G (m, q) := by
        congr 1; funext ⟨j, ⟨l, g⟩⟩
        rw [tsum_eq_single (p1 - g + l, p2 - g + l)]
        · simp [G]
        · intro ⟨m1, m2⟩ hne; simp [G]; intro h1 h2; exfalso; apply hne; ext <;> omega
      rw [h1]
      exact Summable.tsum_comm (f := fun m q => G (m, q)) hG_s
    rw [hstepA]
    congr 1; funext ⟨m1, m2⟩
    have hm_s : Summable (fun q : ι₂ × (ℕ × ℕ) => G ((m1, m2), q)) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun ⟨j, ⟨l, g⟩⟩ => by dsimp only [G]; split_ifs; exact le_rfl; simp) hterm_ns)
    rw [hm_s.tsum_prod]
    have hfac : (fun j : ι₂ => ∑' z : ℕ × ℕ, G ((m1, m2), (j, z))) =
        fun j : ι₂ => ((phiElem (t₂ + s) m1 m2 p1 p2 : ℝ) : ℂ) *
          (v j (Nat.pair a1 m1) rB1 * star (v j (Nat.pair a2 m2) rB2)) := by
      funext j
      have hcs := Complex.ofRealCLM.hasSum (phiElem_eq_tsum_coeff (t₂ + s) m1 m2 p1 p2)
      simp only [Complex.ofRealCLM_apply] at hcs
      have := hcs.mul_right (v j (Nat.pair a1 m1) rB1 * star (v j (Nat.pair a2 m2) rB2))
      rw [← this.tsum_eq]
      congr 1; funext ⟨l, g⟩
      dsimp [G, term]
      by_cases hc : g ≤ p1 ∧ g ≤ p2 ∧ p1 + l = m1 + g ∧ p2 + l = m2 + g
      · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨hc.1, hc.2.1⟩, if_pos hc,
            show p1 - g + l = m1 by omega, show p2 - g + l = m2 by omega]
      · by_cases hmp : p1 - g + l = m1 ∧ p2 - g + l = m2
        · rw [if_pos hmp, if_neg (by omega), if_neg hc, Complex.ofReal_zero, zero_mul, zero_mul]
        · rw [if_neg hmp, if_neg (by omega), Complex.ofReal_zero, zero_mul]
    rw [hfac, tsum_mul_left]
  rw [hlhs_eq, hrhs_eq]
  congr 1; funext ⟨m1, m2⟩
  rw [hden]

open Filter

/-! ### Part 4: Protocol bounds, local-noise simulation, and main theorem -/

lemma protocol_bounds {t : ℝ} (ht : 0 ≤ t) {d : ℕ} (hd : 0 < d) {n : ℕ} {f : Amplitude → ℝ}
    (hf : Protocol t d n f) : ∀ ψ : Amplitude, L2 ψ → 0 ≤ f ψ ∧ f ψ ≤ sqNorm ψ := by
  induction hf with
  | finish =>
    intro ψ hψ
    exact ⟨bellOverlap_nonneg d ψ, (bellOverlap_summable_and_le hd hψ).2⟩
  | alice K f _ ih =>
    intro ψ hψ
    have hsum := onAlice_sqNorm_sum K hψ
    have hle : ∀ r, 0 ≤ f r (onAlice K r ψ) ∧ f r (onAlice K r ψ) ≤ sqNorm (onAlice K r ψ) :=
      fun r => ih r (onAlice K r ψ) (onAlice_l2 K r hψ)
    have hs : Summable (fun r => f r (onAlice K r ψ)) :=
      Summable.of_nonneg_of_le (fun r => (hle r).1) (fun r => (hle r).2) hsum.1
    exact ⟨tsum_nonneg fun r => (hle r).1,
      le_trans (hs.tsum_le_tsum (fun r => (hle r).2) hsum.1) hsum.2⟩
  | bob K f _ ih =>
    intro ψ hψ
    have hsum := onBob_sqNorm_sum K hψ
    have hle : ∀ r, 0 ≤ f r (onBob K r ψ) ∧ f r (onBob K r ψ) ≤ sqNorm (onBob K r ψ) :=
      fun r => ih r (onBob K r ψ) (onBob_l2 K r hψ)
    have hs : Summable (fun r => f r (onBob K r ψ)) :=
      Summable.of_nonneg_of_le (fun r => (hle r).1) (fun r => (hle r).2) hsum.1
    exact ⟨tsum_nonneg fun r => (hle r).1,
      le_trans (hs.tsum_le_tsum (fun r => (hle r).2) hsum.1) hsum.2⟩
  | transmit f _ ih =>
    intro ψ hψ
    have hsum := throughChannel_sqNorm_hasSum ht hψ
    have hle : ∀ z : ℕ × ℕ, 0 ≤ f (throughChannel t z.1 z.2 ψ) ∧
        f (throughChannel t z.1 z.2 ψ) ≤ sqNorm (throughChannel t z.1 z.2 ψ) :=
      fun z => ih (throughChannel t z.1 z.2 ψ) (hsum.1 z)
    have hs : Summable (fun z : ℕ × ℕ => f (throughChannel t z.1 z.2 ψ)) :=
      Summable.of_nonneg_of_le (fun z => (hle z).1) (fun z => (hle z).2) hsum.2.summable
    exact ⟨tsum_nonneg fun z => (hle z).1,
      le_trans (hs.tsum_le_tsum (fun z => (hle z).2) hsum.2.summable) hsum.2.tsum_eq.le⟩

lemma protocol_summable {t : ℝ} (ht : 0 ≤ t) {d : ℕ} (hd : 0 < d) {n : ℕ} {f : Amplitude → ℝ}
    (hf : Protocol t d n f) {ι : Type} {u : ι → Amplitude}
    (hu : ∀ i, L2 (u i)) (hs : Summable (fun i => sqNorm (u i))) :
    Summable (fun i => f (u i)) :=
  Summable.of_nonneg_of_le (fun i => (protocol_bounds ht hd hf (u i) (hu i)).1)
    (fun i => (protocol_bounds ht hd hf (u i) (hu i)).2) hs

lemma protocol_sim {t₂ s : ℝ} (ht₂ : 0 ≤ t₂) (hs : 0 ≤ s) {d : ℕ} (hd : 0 < d)
    {n : ℕ} {f : Amplitude → ℝ} (hf : Protocol (t₂ + s) d n f) :
    ∃ g : Amplitude → ℝ, Protocol t₂ d n g ∧
      ∀ {ι₁ ι₂ : Type} (u : ι₁ → Amplitude) (v : ι₂ → Amplitude),
        SameDensity u v → (∑' i, g (u i)) = (∑' j, f (v j)) := by
  induction hf with
  | finish =>
    exact ⟨bellOverlap d, Protocol.finish, fun _ _ h => bellOverlap_sameDensity hd h⟩
  | alice K f next ih =>
    choose g hg heq using ih
    refine ⟨fun ψ => ∑' r, g r (onAlice K r ψ), Protocol.alice K g hg, ?_⟩
    intro ι₁ ι₂ u v huv
    have hs_u : Summable (fun p : ι₁ × ℕ => g p.2 (onAlice K p.2 (u p.1))) := by
      rw [summable_prod_of_nonneg (fun p => (protocol_bounds ht₂ hd (hg p.2) _ (onAlice_l2 K p.2 (huv.1 p.1))).1)]
      have hb : ∀ i, Summable (fun r => sqNorm (onAlice K r (u i))) ∧
          (∑' r, sqNorm (onAlice K r (u i))) ≤ sqNorm (u i) :=
        fun i => onAlice_sqNorm_sum K (huv.1 i)
      refine ⟨fun i => Summable.of_nonneg_of_le
          (fun r => (protocol_bounds ht₂ hd (hg r) _ (onAlice_l2 K r (huv.1 i))).1)
          (fun r => (protocol_bounds ht₂ hd (hg r) _ (onAlice_l2 K r (huv.1 i))).2) (hb i).1,
        Summable.of_nonneg_of_le
          (fun _ => tsum_nonneg fun r => (protocol_bounds ht₂ hd (hg r) _ (onAlice_l2 K r (huv.1 _))).1)
          (fun i => le_trans
            ((Summable.of_nonneg_of_le
              (fun r => (protocol_bounds ht₂ hd (hg r) _ (onAlice_l2 K r (huv.1 i))).1)
              (fun r => (protocol_bounds ht₂ hd (hg r) _ (onAlice_l2 K r (huv.1 i))).2) (hb i).1).tsum_le_tsum
              (fun r => (protocol_bounds ht₂ hd (hg r) _ (onAlice_l2 K r (huv.1 i))).2) (hb i).1)
            (hb i).2) huv.2.2.1⟩
    have hs_v : Summable (fun q : ι₂ × ℕ => f q.2 (onAlice K q.2 (v q.1))) := by
      rw [summable_prod_of_nonneg (fun q => (protocol_bounds (by linarith) hd (next q.2) _ (onAlice_l2 K q.2 (huv.2.1 q.1))).1)]
      have hb : ∀ j, Summable (fun r => sqNorm (onAlice K r (v j))) ∧
          (∑' r, sqNorm (onAlice K r (v j))) ≤ sqNorm (v j) :=
        fun j => onAlice_sqNorm_sum K (huv.2.1 j)
      refine ⟨fun j => Summable.of_nonneg_of_le
          (fun r => (protocol_bounds (by linarith) hd (next r) _ (onAlice_l2 K r (huv.2.1 j))).1)
          (fun r => (protocol_bounds (by linarith) hd (next r) _ (onAlice_l2 K r (huv.2.1 j))).2) (hb j).1,
        Summable.of_nonneg_of_le
          (fun _ => tsum_nonneg fun r => (protocol_bounds (by linarith) hd (next r) _ (onAlice_l2 K r (huv.2.1 _))).1)
          (fun j => le_trans
            ((Summable.of_nonneg_of_le
              (fun r => (protocol_bounds (by linarith) hd (next r) _ (onAlice_l2 K r (huv.2.1 j))).1)
              (fun r => (protocol_bounds (by linarith) hd (next r) _ (onAlice_l2 K r (huv.2.1 j))).2) (hb j).1).tsum_le_tsum
              (fun r => (protocol_bounds (by linarith) hd (next r) _ (onAlice_l2 K r (huv.2.1 j))).2) (hb j).1)
            (hb j).2) huv.2.2.2.1⟩
    rw [(Summable.tsum_comm (f := fun i r => g r (onAlice K r (u i))) hs_u).symm,
        (Summable.tsum_comm (f := fun j r => f r (onAlice K r (v j))) hs_v).symm]
    congr 1; funext r
    exact heq r _ _ (onAlice_sameDensity_single K r huv)
  | bob K f next ih =>
    choose g hg heq using ih
    refine ⟨fun ψ => ∑' r, g r (onBob K r ψ), Protocol.bob K g hg, ?_⟩
    intro ι₁ ι₂ u v huv
    have hs_u : Summable (fun p : ι₁ × ℕ => g p.2 (onBob K p.2 (u p.1))) := by
      rw [summable_prod_of_nonneg (fun p => (protocol_bounds ht₂ hd (hg p.2) _ (onBob_l2 K p.2 (huv.1 p.1))).1)]
      have hb : ∀ i, Summable (fun r => sqNorm (onBob K r (u i))) ∧
          (∑' r, sqNorm (onBob K r (u i))) ≤ sqNorm (u i) :=
        fun i => onBob_sqNorm_sum K (huv.1 i)
      refine ⟨fun i => Summable.of_nonneg_of_le
          (fun r => (protocol_bounds ht₂ hd (hg r) _ (onBob_l2 K r (huv.1 i))).1)
          (fun r => (protocol_bounds ht₂ hd (hg r) _ (onBob_l2 K r (huv.1 i))).2) (hb i).1,
        Summable.of_nonneg_of_le
          (fun _ => tsum_nonneg fun r => (protocol_bounds ht₂ hd (hg r) _ (onBob_l2 K r (huv.1 _))).1)
          (fun i => le_trans
            ((Summable.of_nonneg_of_le
              (fun r => (protocol_bounds ht₂ hd (hg r) _ (onBob_l2 K r (huv.1 i))).1)
              (fun r => (protocol_bounds ht₂ hd (hg r) _ (onBob_l2 K r (huv.1 i))).2) (hb i).1).tsum_le_tsum
              (fun r => (protocol_bounds ht₂ hd (hg r) _ (onBob_l2 K r (huv.1 i))).2) (hb i).1)
            (hb i).2) huv.2.2.1⟩
    have hs_v : Summable (fun q : ι₂ × ℕ => f q.2 (onBob K q.2 (v q.1))) := by
      rw [summable_prod_of_nonneg (fun q => (protocol_bounds (by linarith) hd (next q.2) _ (onBob_l2 K q.2 (huv.2.1 q.1))).1)]
      have hb : ∀ j, Summable (fun r => sqNorm (onBob K r (v j))) ∧
          (∑' r, sqNorm (onBob K r (v j))) ≤ sqNorm (v j) :=
        fun j => onBob_sqNorm_sum K (huv.2.1 j)
      refine ⟨fun j => Summable.of_nonneg_of_le
          (fun r => (protocol_bounds (by linarith) hd (next r) _ (onBob_l2 K r (huv.2.1 j))).1)
          (fun r => (protocol_bounds (by linarith) hd (next r) _ (onBob_l2 K r (huv.2.1 j))).2) (hb j).1,
        Summable.of_nonneg_of_le
          (fun _ => tsum_nonneg fun r => (protocol_bounds (by linarith) hd (next r) _ (onBob_l2 K r (huv.2.1 _))).1)
          (fun j => le_trans
            ((Summable.of_nonneg_of_le
              (fun r => (protocol_bounds (by linarith) hd (next r) _ (onBob_l2 K r (huv.2.1 j))).1)
              (fun r => (protocol_bounds (by linarith) hd (next r) _ (onBob_l2 K r (huv.2.1 j))).2) (hb j).1).tsum_le_tsum
              (fun r => (protocol_bounds (by linarith) hd (next r) _ (onBob_l2 K r (huv.2.1 j))).2) (hb j).1)
            (hb j).2) huv.2.2.2.1⟩
    rw [(Summable.tsum_comm (f := fun i r => g r (onBob K r (u i))) hs_u).symm,
        (Summable.tsum_comm (f := fun j r => f r (onBob K r (v j))) hs_v).symm]
    congr 1; funext r
    exact heq r _ _ (onBob_sameDensity_single K r huv)
  | transmit f next ih =>
    obtain ⟨g, hg, heq⟩ := ih
    let K := noiseInstrument hs
    refine ⟨fun ψ => ∑' r, ∑' z : ℕ × ℕ, g (throughChannel t₂ z.1 z.2 (onAlice K r ψ)),
      Protocol.alice K (fun _ ψ => ∑' z : ℕ × ℕ, g (throughChannel t₂ z.1 z.2 ψ))
        (fun _ => Protocol.transmit g hg), ?_⟩
    intro ι₁ ι₂ u v huv
    have hsd := sameDensity_comp_channel ht₂ hs huv
    have h1 := heq _ _ hsd
    have hsu_mid : Summable (fun p : ι₁ × (ℕ × (ℕ × ℕ)) =>
        g (throughChannel t₂ p.2.2.1 p.2.2.2 (onAlice K p.2.1 (u p.1)))) :=
      protocol_summable ht₂ hd hg hsd.1 hsd.2.2.1
    have hsv_mid : Summable (fun q : ι₂ × (ℕ × ℕ) =>
        f (throughChannel (t₂ + s) q.2.1 q.2.2 (v q.1))) :=
      protocol_summable (by linarith) hd next hsd.2.1 hsd.2.2.2.1
    have hlhs : (∑' i : ι₁, ∑' r : ℕ, ∑' z : ℕ × ℕ,
        g (throughChannel t₂ z.1 z.2 (onAlice K r (u i)))) =
        ∑' p : ι₁ × (ℕ × (ℕ × ℕ)),
          g (throughChannel t₂ p.2.2.1 p.2.2.2 (onAlice K p.2.1 (u p.1))) := by
      rw [hsu_mid.tsum_prod]
      congr 1; funext i
      exact (hsu_mid.comp_injective fun _ _ h => (Prod.mk.inj h).2).tsum_prod.symm
    have hrhs : (∑' j : ι₂, ∑' z : ℕ × ℕ, f (throughChannel (t₂ + s) z.1 z.2 (v j))) =
        ∑' q : ι₂ × (ℕ × ℕ), f (throughChannel (t₂ + s) q.2.1 q.2.2 (v q.1)) :=
      hsv_mid.tsum_prod.symm
    rw [hlhs, hrhs, h1]

end OMA.P_qtw_h2

theorem OMA.solution : OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R1.H2 := by
  intro x y hx hxy hy
  by_cases heq : x = y
  · rw [heq]
  · have hlt : x < y := lt_of_le_of_ne hxy heq
    have ht₂ : 0 ≤ 1 - y := by linarith
    have hs : 0 ≤ y - x := by linarith
    have hsum : (1 - y) + (y - x) = 1 - x := by ring
    unfold OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.capacity
    refine sSup_le_sSup ?_
    rintro _ ⟨R, ⟨hR, f, hf, htend⟩, rfl⟩
    refine ⟨R, ⟨hR, ?_⟩, rfl⟩
    have hsim : ∀ n : ℕ, ∃ g : OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.Amplitude → ℝ,
        OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.Protocol (1 - y)
          (2 ^ ⌊(n : ℝ) * R⌋₊) n g ∧
        g OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial =
          f n OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial := by
      intro n
      have hfn : OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.Protocol
          ((1 - y) + (y - x)) (2 ^ ⌊(n : ℝ) * R⌋₊) n (f n) := hsum ▸ hf n
      obtain ⟨g, hg, hEq⟩ := OMA.P_qtw_h2.protocol_sim ht₂ hs (Nat.two_pow_pos _) hfn
      refine ⟨g, hg, ?_⟩
      have := hEq (fun _ : Unit => OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial)
        (fun _ : Unit => OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.initial)
        (OMA.P_qtw_h2.sameDensity_refl (fun _ => OMA.P_qtw_h2.l2_initial)
          (summable_of_hasFiniteSupport (Set.toFinite _)))
      simpa using this
    choose g hg hgeq using hsim
    exact ⟨g, hg, by simpa only [hgeq] using htend⟩

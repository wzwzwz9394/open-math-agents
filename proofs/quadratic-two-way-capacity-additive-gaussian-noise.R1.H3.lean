import OMAReductions.R_quadratic_two_way_capacity_additive_gaussian_noise_R1
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Proof of `OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R1.H3`:
repetition + Pauli twirling + random symplectic Clifford encoding + Z-measurement
of the top `3k` qubits + syndrome Pauli correction on the bottom `k` qubits
achieves asymptotic rate `1 / (4 * n)` from any single-block protocol yielding
one Bell pair of fidelity at least `9 / 10` in `n` channel uses.

Self-contained original Lean 4.33.1 / Mathlib formalization.
Uses rational Chernoff bounds:
  - atypical error probability squared <= (7984925229121 / 8192000000000)^k -> 0
  - (|T| / 2^(3k))^2 <= (786432 / 823543)^k -> 0
with `m = 4k = k + 3k` and unused `N - 4kn` channel uses absorbed via dummy transmission.
-/

namespace QtwH3

section Part1
open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise
open Filter Finset
open scoped ENNReal BigOperators Classical
noncomputable section

lemma testBit_add_two_pow_of_lt {j m : ℕ} (hj : j < m) (s : ℕ) :
    (s + 2 ^ m).testBit j = s.testBit j := by
  have hdvd : 2 ^ j ∣ 2 ^ m := Nat.pow_dvd_pow 2 hj.le
  obtain ⟨q, hq⟩ := hdvd
  have hq_even : 2 ∣ q := by
    have h1 : 2 ^ (j + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 hj
    rw [hq, pow_succ] at h1
    exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ j)).mp h1
  obtain ⟨q', hq'⟩ := hq_even
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hdiv : (s + 2 ^ m) / 2 ^ j = s / 2 ^ j + q := by
    rw [hq, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ j)]
  rw [hdiv, hq']
  simp [Nat.add_mul_mod_self_left]

lemma testBit_two_pow_add_of_lt {s m : ℕ} (hs : s < 2 ^ m) :
    (s + 2 ^ m).testBit m = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (by positivity : 0 < 2 ^ m),
    Nat.div_eq_of_lt hs]
  simp

/-! ### 1. L² norm helpers -/

def normSqE (ψ : Amplitude) : ℝ≥0∞ :=
  ∑' z : ℕ × ℕ, ‖ψ z.1 z.2‖ₑ ^ 2

def normSq (ψ : Amplitude) : ℝ :=
  (normSqE ψ).toReal

lemma enorm_sq_eq_ofReal (c : ℂ) : ‖c‖ₑ ^ 2 = ENNReal.ofReal (‖c‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

lemma summable_enorm_sq_iff {α : Type*} (f : α → ℂ) :
    (∑' x, ‖f x‖ₑ ^ 2) ≠ ⊤ ↔ Summable (fun x => ‖f x‖ ^ 2) := by
  simp_rw [enorm_sq_eq_ofReal]
  constructor
  · intro h
    refine summable_of_sum_le (c := (∑' x, ENNReal.ofReal (‖f x‖ ^ 2)).toReal)
      (fun x => sq_nonneg _) fun s => ?_
    have hle : ENNReal.ofReal (∑ x ∈ s, ‖f x‖ ^ 2) ≤ ∑' x, ENNReal.ofReal (‖f x‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => sq_nonneg _)]
      exact ENNReal.sum_le_tsum s
    have hto := ENNReal.toReal_mono h hle
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ => sq_nonneg _)] at hto
  · intro h
    exact h.tsum_ofReal_ne_top

lemma tsum_enorm_sq_eq_ofReal {α : Type*} (f : α → ℂ) (hf : Summable (fun x => ‖f x‖ ^ 2)) :
    ∑' x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∑' x, ‖f x‖ ^ 2) := by
  simp_rw [enorm_sq_eq_ofReal]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun x => sq_nonneg _) hf).symm

lemma normSqE_ne_top_iff (ψ : Amplitude) :
    normSqE ψ ≠ ⊤ ↔ Summable (fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ ^ 2) :=
  summable_enorm_sq_iff (fun z : ℕ × ℕ => ψ z.1 z.2)

lemma normSq_eq_tsum (ψ : Amplitude) (hψ : normSqE ψ ≠ ⊤) :
    normSq ψ = ∑' z : ℕ × ℕ, ‖ψ z.1 z.2‖ ^ 2 := by
  have hs := (normSqE_ne_top_iff ψ).mp hψ
  rw [normSq, normSqE, tsum_enorm_sq_eq_ofReal _ hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)]

lemma normSq_nonneg (ψ : Amplitude) : 0 ≤ normSq ψ := ENNReal.toReal_nonneg

lemma normSqE_initial : normSqE initial = 1 := by
  unfold normSqE initial
  rw [tsum_eq_single ((0 : ℕ), (0 : ℕ))]
  · simp
  · intro z hz
    have : ¬ (z.1 = 0 ∧ z.2 = 0) := fun ⟨h1, h2⟩ => hz (Prod.ext h1 h2)
    simp [this]

lemma normSqE_initial_ne_top : normSqE initial ≠ ⊤ := by
  rw [normSqE_initial]; exact ENNReal.one_ne_top

lemma normSq_initial : normSq initial = 1 := by
  simp [normSq, normSqE_initial]

lemma normSqE_zero : normSqE (fun _ _ => 0) = 0 := by simp [normSqE]

lemma normSqE_smul (c : ℂ) (ψ : Amplitude) :
    normSqE (fun a b => c * ψ a b) = ‖c‖ₑ ^ 2 * normSqE ψ := by
  unfold normSqE
  simp_rw [enorm_mul, mul_pow, ENNReal.tsum_mul_left]

lemma normSq_smul (c : ℂ) (ψ : Amplitude) :
    normSq (fun a b => c * ψ a b) = ‖c‖ ^ 2 * normSq ψ := by
  rw [normSq, normSqE_smul, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm, normSq]

lemma normSqE_swap (ψ : Amplitude) :
    normSqE (fun a b => ψ b a) = normSqE ψ := by
  unfold normSqE
  exact (Equiv.prodComm ℕ ℕ).tsum_eq (fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ₑ ^ 2)

lemma normSq_swap (ψ : Amplitude) :
    normSq (fun a b => ψ b a) = normSq ψ := by
  simp [normSq, normSqE_swap]

lemma normSqE_eq_ofReal (ψ : Amplitude) (hψ : normSqE ψ ≠ ⊤) :
    normSqE ψ = ENNReal.ofReal (normSq ψ) :=
  (ENNReal.ofReal_toReal hψ).symm

lemma normSqE_sum_eq_ofReal {ι : Type*} [Fintype ι] (φ : ι → Amplitude)
    (hφ : ∀ i, normSqE (φ i) ≠ ⊤) :
    (∑ i, normSqE (φ i)) = ENNReal.ofReal (∑ i, normSq (φ i)) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => normSq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => normSqE_eq_ofReal _ (hφ i)

lemma ennreal_tsum_shift (f : ℕ → ℝ≥0∞) (g : ℕ) (hlow : ∀ n, n < g → f n = 0) :
    ∑' n : ℕ, f n = ∑' k : ℕ, f (k + g) := by
  have h := tsum_eq_tsum_of_ne_zero_bij
    (f := f) (g := fun k : ℕ => f (k + g))
    (i := fun k => k.1 + g)
    (fun a b h => Subtype.ext (by dsimp at h; omega))
    (fun n hn => by
      by_cases hlt : n < g
      · exact (hn (hlow n hlt)).elim
      · exact ⟨⟨n - g, by change f (n - g + g) ≠ 0; rwa [Nat.sub_add_cancel (by omega)]⟩,
          Nat.sub_add_cancel (by omega)⟩)
    (fun k => rfl)
  exact h

lemma ennreal_tsum_ite_le (f : ℕ → ℝ≥0∞) (l : ℕ) :
    ∑' k : ℕ, f (k + l) = ∑' m : ℕ, if l ≤ m then f m else 0 := by
  symm
  rw [ennreal_tsum_shift (fun m => if l ≤ m then f m else 0) l (fun n hn => by simp [hn.not_ge])]
  exact tsum_congr fun k => by simp

lemma ennreal_tsum_finset_sum {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑' a : α, ∑ i ∈ s, f i a = ∑ i ∈ s, ∑' a : α, f i a :=
  Summable.tsum_finsetSum fun _ _ => ENNReal.summable

lemma ennreal_tsum_mul_left_prod {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    ∑' z : α × β, f z.1 * g z.2 = (∑' a, f a) * (∑' b, g b) := by
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  exact ENNReal.tsum_mul_right

lemma tsum_normSq_of_le {ι : Type*} (f : ι → ℝ) (hf_nn : ∀ i, 0 ≤ f i)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal C) :
    Summable f ∧ ∑' i, f i ≤ C := by
  have hne : ∑' i, ENNReal.ofReal (f i) ≠ ⊤ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hs : Summable f := by
    refine summable_of_sum_le (c := C) hf_nn fun s => ?_
    have h1 : ENNReal.ofReal (∑ i ∈ s, f i) ≤ ENNReal.ofReal C := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf_nn i)]
      exact (ENNReal.sum_le_tsum s).trans hle
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp h1
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn hs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hle

/-! ### 2. Tensor product of amplitudes -/

def tensorAmp (ψ φ : Amplitude) : Amplitude :=
  fun a b => ψ (Nat.unpair a).1 (Nat.unpair b).1 * φ (Nat.unpair a).2 (Nat.unpair b).2

def pairProdEquiv : (ℕ × ℕ) × (ℕ × ℕ) ≃ ℕ × ℕ where
  toFun p := (Nat.pair p.1.1 p.2.1, Nat.pair p.1.2 p.2.2)
  invFun z := (((Nat.unpair z.1).1, (Nat.unpair z.2).1), ((Nat.unpair z.1).2, (Nat.unpair z.2).2))
  left_inv p := by simp [Nat.unpair_pair]
  right_inv z := by simp [Nat.pair_unpair]

lemma normSqE_tensor (ψ φ : Amplitude) :
    normSqE (tensorAmp ψ φ) = normSqE ψ * normSqE φ := by
  unfold normSqE tensorAmp
  rw [← pairProdEquiv.tsum_eq]
  simp only [pairProdEquiv, Equiv.coe_fn_mk, Nat.unpair_pair, enorm_mul, mul_pow]
  exact ennreal_tsum_mul_left_prod
    (fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ₑ ^ 2) (fun z : ℕ × ℕ => ‖φ z.1 z.2‖ₑ ^ 2)

lemma normSq_tensor (ψ φ : Amplitude) :
    normSq (tensorAmp ψ φ) = normSq ψ * normSq φ := by
  simp [normSq, normSqE_tensor, ENNReal.toReal_mul]

lemma normSqE_tensor_ne_top {ψ φ : Amplitude} (hψ : normSqE ψ ≠ ⊤) (hφ : normSqE φ ≠ ⊤) :
    normSqE (tensorAmp ψ φ) ≠ ⊤ := by
  rw [normSqE_tensor]; exact ENNReal.mul_ne_top hψ hφ

/-! ### 3. Instrument isometry & linearity -/

lemma hasSum_col_norm (K : Instrument) (i : ℕ) :
    HasSum (fun z : ℕ × ℕ => ‖K.entry z.1 z.2 i‖ ^ 2) 1 := by
  have h := K.complete i i
  simp only [↓reduceIte] at h
  have hre := Complex.reCLM.hasSum h
  refine hre.congr_fun ?_ |>.trans_eq (by simp)
  intro z
  have hc : star (K.entry z.1 z.2 i) * K.entry z.1 z.2 i =
      ((‖K.entry z.1 z.2 i‖ ^ 2 : ℝ) : ℂ) := by
    simpa using Complex.conj_mul' (K.entry z.1 z.2 i)
  change ‖K.entry z.1 z.2 i‖ ^ 2 = (star (K.entry z.1 z.2 i) * K.entry z.1 z.2 i).re
  rw [hc, Complex.ofReal_re]

lemma summable_mul_of_l2 {α : Type*} {f g : α → ℂ}
    (hf : Summable (fun x => ‖f x‖ ^ 2)) (hg : Summable (fun x => ‖g x‖ ^ 2)) :
    Summable (fun x => f x * g x) := by
  refine Summable.of_norm_bounded (g := fun x => (‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2)
    ((hf.add hg).div_const 2) fun x => ?_
  rw [norm_mul]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

lemma instrument_isometry_vec (K : Instrument) (v : ℕ → ℂ)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    Summable (fun z : ℕ × ℕ => ‖∑' i, K.entry z.1 z.2 i * v i‖ ^ 2) ∧
    (∑' z : ℕ × ℕ, ‖∑' i, K.entry z.1 z.2 i * v i‖ ^ 2) = ∑' i, ‖v i‖ ^ 2 := by
  have hmem : ∀ i, Memℓp (fun z : ℕ × ℕ => K.entry z.1 z.2 i) 2 := by
    intro i
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (hasSum_col_norm K i).summable
  let col : ℕ → lp (fun _ : ℕ × ℕ => ℂ) 2 := fun i => ⟨fun z => K.entry z.1 z.2 i, hmem i⟩
  have hinner : ∀ i j, inner ℂ (col i) (col j) = if i = j then (1 : ℂ) else 0 := by
    intro i j
    rw [lp.inner_eq_tsum (col i) (col j)]
    have hs := (K.complete i j).tsum_eq
    convert hs using 1
    refine tsum_congr fun z => ?_
    change inner ℂ (K.entry z.1 z.2 i) (K.entry z.1 z.2 j) =
      star (K.entry z.1 z.2 i) * K.entry z.1 z.2 j
    rw [RCLike.inner_apply, mul_comm]
    rfl
  have horth : Orthonormal ℂ col := orthonormal_iff_ite.mpr hinner
  have hvmem : Memℓp v 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact hv
  let vlp : lp (fun _ : ℕ => ℂ) 2 := ⟨v, hvmem⟩
  let Φ := horth.orthogonalFamily.linearIsometry
  let w : lp (fun _ : ℕ × ℕ => ℂ) 2 := Φ vlp
  have hw_eq : ∀ z : ℕ × ℕ, w z = ∑' i, K.entry z.1 z.2 i * v i := by
    intro z
    have hsum : HasSum (fun i => v i • col i) w := by
      simpa [w, Φ, OrthogonalFamily.linearIsometry_apply] using
        (horth.orthogonalFamily.summable_of_lp vlp).hasSum
    have hev := (lp.evalCLM ℂ (fun _ : ℕ × ℕ => ℂ) 2 z).hasSum hsum
    have hval : HasSum (fun i => K.entry z.1 z.2 i * v i) (w z) := by
      refine hev.congr_fun fun i => ?_
      have h1 : (lp.evalCLM ℂ (fun _ : ℕ × ℕ => ℂ) 2 z) (v i • col i) = v i * K.entry z.1 z.2 i := rfl
      rw [h1, mul_comm]
    exact hval.tsum_eq.symm
  have hnorm_w : ‖w‖ ^ 2 = ∑' z : ℕ × ℕ, ‖w z‖ ^ 2 := by
    have := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using this
  have hnorm_v : ‖vlp‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
    have := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) vlp
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using this
  have hnorm_eq : ‖w‖ = ‖vlp‖ := Φ.norm_map vlp
  have hw_sum : Summable (fun z : ℕ × ℕ => ‖w z‖ ^ 2) := by
    have := (lp.memℓp w).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using this
  constructor
  · simpa [hw_eq] using hw_sum
  · calc ∑' z : ℕ × ℕ, ‖∑' i, K.entry z.1 z.2 i * v i‖ ^ 2
        = ∑' z : ℕ × ℕ, ‖w z‖ ^ 2 := tsum_congr fun z => by rw [hw_eq z]
      _ = ‖w‖ ^ 2 := hnorm_w.symm
      _ = ‖vlp‖ ^ 2 := by rw [hnorm_eq]
      _ = ∑' i, ‖v i‖ ^ 2 := hnorm_v

lemma normSqE_onAlice_sum (K : Instrument) (ψ : Amplitude) (hψ : normSqE ψ ≠ ⊤) :
    ∑' r : ℕ, normSqE (onAlice K r ψ) = normSqE ψ := by
  have hs := (normSqE_ne_top_iff ψ).mp hψ
  have hs_col : ∀ b : ℕ, Summable (fun i => ‖ψ i b‖ ^ 2) := fun b =>
    summable_of_sum_le (c := ∑' z : ℕ × ℕ, ‖ψ z.1 z.2‖ ^ 2) (fun _ => sq_nonneg _) fun s => by
      let emb : ℕ ↪ ℕ × ℕ := ⟨fun i => (i, b), fun _ _ h => congrArg Prod.fst h⟩
      have hmap : ∑ i ∈ s, ‖ψ i b‖ ^ 2 = ∑ z ∈ s.map emb, ‖ψ z.1 z.2‖ ^ 2 :=
        (Finset.sum_map s emb (fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ ^ 2)).symm
      rw [hmap]
      exact hs.sum_le_tsum (s.map emb) (fun _ _ => sq_nonneg _)
  have hstep : ∀ b : ℕ,
      (∑' z : ℕ × ℕ, ‖onAlice K z.1 ψ z.2 b‖ₑ ^ 2) = ∑' i : ℕ, ‖ψ i b‖ₑ ^ 2 := by
    intro b
    have hiso := instrument_isometry_vec K (fun i => ψ i b) (hs_col b)
    have h1 := tsum_enorm_sq_eq_ofReal (fun z : ℕ × ℕ => ∑' i, K.entry z.1 z.2 i * ψ i b) hiso.1
    have h2 := tsum_enorm_sq_eq_ofReal (fun i => ψ i b) (hs_col b)
    exact (h1.trans (congrArg ENNReal.ofReal hiso.2)).trans h2.symm
  have h0 : ∀ r : ℕ, normSqE (onAlice K r ψ) = ∑' a : ℕ, ∑' b : ℕ, ‖onAlice K r ψ a b‖ₑ ^ 2 :=
    fun r => ENNReal.tsum_prod' (f := fun z : ℕ × ℕ => ‖onAlice K r ψ z.1 z.2‖ₑ ^ 2)
  have h1 : ∀ r : ℕ, (∑' a : ℕ, ∑' b : ℕ, ‖onAlice K r ψ a b‖ₑ ^ 2) =
      ∑' b : ℕ, ∑' a : ℕ, ‖onAlice K r ψ a b‖ₑ ^ 2 :=
    fun r => ENNReal.tsum_comm (f := fun a b => ‖onAlice K r ψ a b‖ₑ ^ 2)
  have h2 : (∑' r : ℕ, ∑' b : ℕ, ∑' a : ℕ, ‖onAlice K r ψ a b‖ₑ ^ 2) =
      ∑' b : ℕ, ∑' r : ℕ, ∑' a : ℕ, ‖onAlice K r ψ a b‖ₑ ^ 2 :=
    ENNReal.tsum_comm (f := fun r b => ∑' a, ‖onAlice K r ψ a b‖ₑ ^ 2)
  have h3 : ∀ b : ℕ, (∑' r : ℕ, ∑' a : ℕ, ‖onAlice K r ψ a b‖ₑ ^ 2) =
      ∑' z : ℕ × ℕ, ‖onAlice K z.1 ψ z.2 b‖ₑ ^ 2 :=
    fun b => (ENNReal.tsum_prod' (f := fun z : ℕ × ℕ => ‖onAlice K z.1 ψ z.2 b‖ₑ ^ 2)).symm
  have h4 : (∑' b : ℕ, ∑' i : ℕ, ‖ψ i b‖ₑ ^ 2) = ∑' i : ℕ, ∑' b : ℕ, ‖ψ i b‖ₑ ^ 2 :=
    ENNReal.tsum_comm (f := fun b i => ‖ψ i b‖ₑ ^ 2)
  have h5 : (∑' i : ℕ, ∑' b : ℕ, ‖ψ i b‖ₑ ^ 2) = normSqE ψ :=
    (ENNReal.tsum_prod' (f := fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ₑ ^ 2)).symm
  exact (tsum_congr h0).trans ((tsum_congr h1).trans (h2.trans
    ((tsum_congr h3).trans ((tsum_congr hstep).trans (h4.trans h5)))))

lemma onAlice_normSqE_le (K : Instrument) (r : ℕ) (ψ : Amplitude) (hψ : normSqE ψ ≠ ⊤) :
    normSqE (onAlice K r ψ) ≤ normSqE ψ := by
  rw [← normSqE_onAlice_sum K ψ hψ]
  exact ENNReal.le_tsum r

lemma onAlice_normSqE_ne_top (K : Instrument) (r : ℕ) (ψ : Amplitude) (hψ : normSqE ψ ≠ ⊤) :
    normSqE (onAlice K r ψ) ≠ ⊤ :=
  ((onAlice_normSqE_le K r ψ hψ).trans_lt hψ.lt_top).ne

lemma normSqE_onBob_sum (K : Instrument) (ψ : Amplitude) (hψ : normSqE ψ ≠ ⊤) :
    ∑' r : ℕ, normSqE (onBob K r ψ) = normSqE ψ := by
  have hψ' : normSqE (fun x y => ψ y x) ≠ ⊤ := by rwa [normSqE_swap]
  calc ∑' r, normSqE (onBob K r ψ)
      = ∑' r, normSqE (onAlice K r (fun x y => ψ y x)) :=
          tsum_congr fun _ => normSqE_swap _
    _ = normSqE (fun x y => ψ y x) := normSqE_onAlice_sum K _ hψ'
    _ = normSqE ψ := normSqE_swap _

lemma onBob_normSqE_le (K : Instrument) (r : ℕ) (ψ : Amplitude) (hψ : normSqE ψ ≠ ⊤) :
    normSqE (onBob K r ψ) ≤ normSqE ψ := by
  rw [← normSqE_onBob_sum K ψ hψ]
  exact ENNReal.le_tsum r

lemma onBob_normSqE_ne_top (K : Instrument) (r : ℕ) (ψ : Amplitude) (hψ : normSqE ψ ≠ ⊤) :
    normSqE (onBob K r ψ) ≠ ⊤ :=
  ((onBob_normSqE_le K r ψ hψ).trans_lt hψ.lt_top).ne

lemma onAlice_smul (K : Instrument) (r : ℕ) (c : ℂ) (ψ : Amplitude) :
    onAlice K r (fun a b => c * ψ a b) = fun a b => c * onAlice K r ψ a b := by
  ext a b; unfold onAlice; rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring

lemma onBob_smul (K : Instrument) (r : ℕ) (c : ℂ) (ψ : Amplitude) :
    onBob K r (fun a b => c * ψ a b) = fun a b => c * onBob K r ψ a b := by
  ext a b; unfold onBob; rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring

/-! ### 4. Channel norm preservation -/

lemma coefficient_nonneg (t : ℝ) (l g k : ℕ) : 0 ≤ coefficient t l g k := Real.sqrt_nonneg _

lemma coefficient_sq {t : ℝ} (ht : 0 ≤ t) (l g k : ℕ) :
    coefficient t l g k ^ 2 =
      ((Nat.choose (k + l) l : ℝ) * Nat.choose (k + g) g * t ^ (l + g)) /
        (1 + t) ^ (2 * k + l + g + 1) := by
  unfold coefficient
  exact Real.sq_sqrt (by positivity)

lemma hasSum_coeff_sq_g {t : ℝ} (ht0 : 0 < t) (k l : ℕ) :
    HasSum (fun g : ℕ => coefficient t l g k ^ 2)
      ((Nat.choose (k + l) l : ℝ) * t ^ l / (1 + t) ^ (k + l)) := by
  have hr : ‖t / (1 + t)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one (by positivity)]; linarith
  have hnb := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) k hr
  have h1r : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp; ring
  have hmul := hnb.mul_left ((Nat.choose (k + l) l : ℝ) * t ^ l / (1 + t) ^ (2 * k + l + 1))
  have hsum_eq : (Nat.choose (k + l) l : ℝ) * t ^ l / (1 + t) ^ (2 * k + l + 1) *
      (1 / (1 - t / (1 + t)) ^ (k + 1)) =
      (Nat.choose (k + l) l : ℝ) * t ^ l / (1 + t) ^ (k + l) := by
    have h1t : (1 + t : ℝ) ≠ 0 := by positivity
    rw [h1r, show 2 * k + l + 1 = (k + l) + (k + 1) by omega, pow_add]
    have hpow : (1 / (1 + t)) ^ (k + 1) = 1 / (1 + t) ^ (k + 1) := one_div_pow _ _
    rw [hpow]
    field_simp
  rw [← hsum_eq]
  refine hmul.congr_fun fun g => ?_
  rw [coefficient_sq ht0.le, show g + k = k + g by omega,
    show (k + g).choose k = (k + g).choose g by
      rw [← Nat.choose_symm (Nat.le_add_right k g), Nat.add_sub_cancel_left],
    pow_add, div_pow]
  have h1t : (1 + t : ℝ) ≠ 0 := by positivity
  rw [show 2 * k + l + g + 1 = (2 * k + l + 1) + g by omega, pow_add]
  field_simp

lemma sum_coeff_sq_lg {t : ℝ} (ht0 : 0 < t) (m : ℕ) :
    (∑ l ∈ Finset.range (m + 1), ∑' g : ℕ, coefficient t l g (m - l) ^ 2) = 1 := by
  have hstep : ∀ l ∈ Finset.range (m + 1),
      (∑' g : ℕ, coefficient t l g (m - l) ^ 2) =
        (t / (1 + t)) ^ l * (1 / (1 + t)) ^ (m - l) * (Nat.choose m l : ℝ) := by
    intro l hl
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [(hasSum_coeff_sq_g ht0 (m - l) l).tsum_eq,
      show m - l + l = m by omega, div_pow, one_div_pow]
    have h1t : (1 + t : ℝ) ≠ 0 := by positivity
    field_simp
    rw [mul_assoc, ← pow_add, show l + (m - l) = m by omega]
  rw [Finset.sum_congr rfl hstep, ← add_pow (t / (1 + t)) (1 / (1 + t)) m]
  have h1t : (1 + t : ℝ) ≠ 0 := by positivity
  rw [show t / (1 + t) + 1 / (1 + t) = 1 by field_simp; ring]
  simp

lemma tsum_coeff_sq_lg_ennreal {t : ℝ} (ht0 : 0 < t) (m : ℕ) :
    (∑' z : ℕ × ℕ, if z.1 ≤ m then ENNReal.ofReal (coefficient t z.1 z.2 (m - z.1) ^ 2) else 0) = 1 := by
  rw [ENNReal.tsum_prod']
  have hinner : ∀ l : ℕ,
      (∑' g : ℕ, if l ≤ m then ENNReal.ofReal (coefficient t l g (m - l) ^ 2) else 0) =
      if l ≤ m then ENNReal.ofReal (∑' g : ℕ, coefficient t l g (m - l) ^ 2) else 0 := by
    intro l
    by_cases hlm : l ≤ m
    · simp only [hlm, ↓reduceIte]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
        (hasSum_coeff_sq_g ht0 (m - l) l).summable).symm
    · simp [hlm]
  simp_rw [hinner]
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · have : ∀ l ∈ Finset.range (m + 1),
        (if l ≤ m then ENNReal.ofReal (∑' g : ℕ, coefficient t l g (m - l) ^ 2) else 0) =
        ENNReal.ofReal (∑' g : ℕ, coefficient t l g (m - l) ^ 2) := by
      intro l hl; simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)]
    rw [Finset.sum_congr rfl this,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => tsum_nonneg fun _ => sq_nonneg _),
      sum_coeff_sq_lg ht0 m, ENNReal.ofReal_one]
  · intro l hl
    have : ¬ l ≤ m := fun h => hl (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [this]

lemma normSqE_throughChannel_sum {t : ℝ} (ht0 : 0 < t) (ψ : Amplitude) :
    ∑' z : ℕ × ℕ, normSqE (throughChannel t z.1 z.2 ψ) = normSqE ψ := by
  let e : (ℕ × ℕ) × ℕ ≃ ℕ × ℕ :=
    { toFun := fun ⟨⟨a, b1⟩, b2⟩ => (a, Nat.pair b1 b2)
      invFun := fun ⟨a, b⟩ => ((a, (Nat.unpair b).1), (Nat.unpair b).2)
      left_inv := fun ⟨⟨a, b1⟩, b2⟩ => by simp [Nat.unpair_pair]
      right_inv := fun ⟨a, b⟩ => by simp [Nat.pair_unpair] }
  let e2 : (ℕ × ℕ) × ℕ ≃ ℕ × ℕ :=
    { toFun := fun ⟨⟨a, b1⟩, m⟩ => (Nat.pair a m, b1)
      invFun := fun ⟨a, b1⟩ => (((Nat.unpair a).1, b1), (Nat.unpair a).2)
      left_inv := fun ⟨⟨a, b1⟩, m⟩ => by simp [Nat.unpair_pair]
      right_inv := fun ⟨a, b1⟩ => by simp [Nat.pair_unpair] }
  have h1 : ∀ l g : ℕ,
      normSqE (throughChannel t l g ψ) =
      ∑' p : ℕ × ℕ, ∑' m : ℕ,
        if l ≤ m then ENNReal.ofReal (coefficient t l g (m - l) ^ 2) *
          ‖ψ (Nat.pair p.1 m) p.2‖ₑ ^ 2 else 0 := by
    intro l g
    unfold normSqE
    rw [← e.tsum_eq, ENNReal.tsum_prod']
    refine tsum_congr fun p => ?_
    calc ∑' b2 : ℕ, ‖throughChannel t l g ψ p.1 (Nat.pair p.2 b2)‖ₑ ^ 2
        = ∑' k : ℕ, ‖throughChannel t l g ψ p.1 (Nat.pair p.2 (k + g))‖ₑ ^ 2 :=
            ennreal_tsum_shift _ g fun b2 hb2 => by
              simp [throughChannel, Nat.unpair_pair, hb2.not_ge]
      _ = ∑' k : ℕ, ENNReal.ofReal (coefficient t l g k ^ 2) *
            ‖ψ (Nat.pair p.1 (k + l)) p.2‖ₑ ^ 2 := by
            refine tsum_congr fun k => ?_
            simp only [throughChannel, Nat.unpair_pair, Nat.le_add_left, ↓reduceIte,
              Nat.add_sub_cancel, enorm_mul, mul_pow]
            congr 1
            rw [← ofReal_norm, Complex.norm_real,
              Real.norm_of_nonneg (coefficient_nonneg t l g k),
              ENNReal.ofReal_pow (coefficient_nonneg t l g k)]
      _ = ∑' m : ℕ, if l ≤ m then ENNReal.ofReal (coefficient t l g (m - l) ^ 2) *
            ‖ψ (Nat.pair p.1 m) p.2‖ₑ ^ 2 else 0 := by
            have := ennreal_tsum_ite_le (fun m =>
              ENNReal.ofReal (coefficient t l g (m - l) ^ 2) * ‖ψ (Nat.pair p.1 m) p.2‖ₑ ^ 2) l
            simpa only [Nat.add_sub_cancel] using this
  calc ∑' z : ℕ × ℕ, normSqE (throughChannel t z.1 z.2 ψ)
      = ∑' z : ℕ × ℕ, ∑' p : ℕ × ℕ, ∑' m : ℕ,
          if z.1 ≤ m then ENNReal.ofReal (coefficient t z.1 z.2 (m - z.1) ^ 2) *
            ‖ψ (Nat.pair p.1 m) p.2‖ₑ ^ 2 else 0 := tsum_congr fun z => h1 z.1 z.2
    _ = ∑' p : ℕ × ℕ, ∑' z : ℕ × ℕ, ∑' m : ℕ,
          if z.1 ≤ m then ENNReal.ofReal (coefficient t z.1 z.2 (m - z.1) ^ 2) *
            ‖ψ (Nat.pair p.1 m) p.2‖ₑ ^ 2 else 0 := ENNReal.tsum_comm
    _ = ∑' p : ℕ × ℕ, ∑' m : ℕ, ∑' z : ℕ × ℕ,
          if z.1 ≤ m then ENNReal.ofReal (coefficient t z.1 z.2 (m - z.1) ^ 2) *
            ‖ψ (Nat.pair p.1 m) p.2‖ₑ ^ 2 else 0 := tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' p : ℕ × ℕ, ∑' m : ℕ, ‖ψ (Nat.pair p.1 m) p.2‖ₑ ^ 2 := by
          refine tsum_congr fun p => tsum_congr fun m => ?_
          have hfac : ∀ z : ℕ × ℕ,
              (if z.1 ≤ m then ENNReal.ofReal (coefficient t z.1 z.2 (m - z.1) ^ 2) *
                ‖ψ (Nat.pair p.1 m) p.2‖ₑ ^ 2 else 0) =
              (if z.1 ≤ m then ENNReal.ofReal (coefficient t z.1 z.2 (m - z.1) ^ 2) else 0) *
                ‖ψ (Nat.pair p.1 m) p.2‖ₑ ^ 2 := by
            intro z; split_ifs <;> simp
          simp_rw [hfac, ENNReal.tsum_mul_right, tsum_coeff_sq_lg_ennreal ht0 m, one_mul]
    _ = normSqE ψ := by
          unfold normSqE
          rw [← ENNReal.tsum_prod' (f := fun z : (ℕ × ℕ) × ℕ => ‖ψ (Nat.pair z.1.1 z.2) z.1.2‖ₑ ^ 2)]
          exact e2.tsum_eq (fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ₑ ^ 2)

lemma throughChannel_normSqE_le {t : ℝ} (ht0 : 0 < t) (l g : ℕ) (ψ : Amplitude) :
    normSqE (throughChannel t l g ψ) ≤ normSqE ψ := by
  rw [← normSqE_throughChannel_sum ht0 ψ]
  exact ENNReal.le_tsum (l, g)

lemma throughChannel_normSqE_ne_top {t : ℝ} (ht0 : 0 < t) (l g : ℕ) {ψ : Amplitude}
    (hψ : normSqE ψ ≠ ⊤) : normSqE (throughChannel t l g ψ) ≠ ⊤ :=
  ((throughChannel_normSqE_le ht0 l g ψ).trans_lt hψ.lt_top).ne

lemma throughChannel_smul (t : ℝ) (l g : ℕ) (c : ℂ) (ψ : Amplitude) :
    throughChannel t l g (fun a b => c * ψ a b) = fun a b => c * throughChannel t l g ψ a b := by
  ext a b; unfold throughChannel; dsimp only; split_ifs <;> ring

/-! ### 5. Protocol basic properties -/

lemma protocol_nonneg {t : ℝ} {d n : ℕ} {f : Amplitude → ℝ}
    (hf : Protocol t d n f) : ∀ ψ, 0 ≤ f ψ := by
  induction hf with
  | finish => intro ψ; exact tsum_nonneg fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  | alice _ _ _ ih => intro ψ; exact tsum_nonneg fun r => ih r _
  | bob _ _ _ ih => intro ψ; exact tsum_nonneg fun r => ih r _
  | transmit _ _ ih => intro ψ; exact tsum_nonneg fun z => ih _

lemma protocol_smul {t : ℝ} {d n : ℕ} {f : Amplitude → ℝ}
    (hf : Protocol t d n f) :
    ∀ (c : ℂ) (ψ : Amplitude), f (fun a b => c * ψ a b) = ‖c‖ ^ 2 * f ψ := by
  induction hf with
  | finish =>
    intro c ψ
    unfold bellOverlap
    rw [← tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [← Finset.mul_sum, norm_mul, mul_pow]; ring
  | alice K f _ ih =>
    intro c ψ; rw [← tsum_mul_left]; exact tsum_congr fun r => by rw [onAlice_smul, ih]
  | bob K f _ ih =>
    intro c ψ; rw [← tsum_mul_left]; exact tsum_congr fun r => by rw [onBob_smul, ih]
  | transmit f _ ih =>
    intro c ψ; rw [← tsum_mul_left]; exact tsum_congr fun z => by rw [throughChannel_smul, ih]

lemma protocol_zero {t : ℝ} {d n : ℕ} {f : Amplitude → ℝ}
    (hf : Protocol t d n f) : f (fun _ _ => 0) = 0 := by
  simpa using protocol_smul hf 0 (fun _ _ => 0)

lemma bellOverlap_le_normSqE (d : ℕ) (ψ : Amplitude) :
    ∑' z : ℕ × ℕ, ENNReal.ofReal
        (‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 / (d : ℝ)) ≤ normSqE ψ := by
  by_cases hd : d = 0
  · subst hd; simp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hcs : ∀ z : ℕ × ℕ,
      ‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 / (d : ℝ) ≤
        ∑ i ∈ Finset.range d, ‖ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 := by
    intro z
    rw [div_le_iff₀ hd_pos]
    calc ‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2
        ≤ (∑ i ∈ Finset.range d, ‖ψ (z.1 * d + i) (z.2 * d + i)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (∑ i ∈ Finset.range d, (1 : ℝ) ^ 2) *
            (∑ i ∈ Finset.range d, ‖ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2) := by
            simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range d)
              (fun _ => (1 : ℝ)) (fun i => ‖ψ (z.1 * d + i) (z.2 * d + i)‖)
      _ = (∑ i ∈ Finset.range d, ‖ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2) * (d : ℝ) := by
            simp [mul_comm]
  calc ∑' z : ℕ × ℕ, ENNReal.ofReal
          (‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 / (d : ℝ))
      ≤ ∑' z : ℕ × ℕ, ∑ i ∈ Finset.range d, ‖ψ (z.1 * d + i) (z.2 * d + i)‖ₑ ^ 2 := by
          refine ENNReal.tsum_le_tsum fun z => ?_
          refine (ENNReal.ofReal_le_ofReal (hcs z)).trans_eq ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
          exact Finset.sum_congr rfl fun _ _ => (enorm_sq_eq_ofReal _).symm
    _ = ∑' p : (ℕ × ℕ) × Fin d, ‖ψ (p.1.1 * d + p.2.val) (p.1.2 * d + p.2.val)‖ₑ ^ 2 := by
          rw [ENNReal.tsum_prod' (f := fun p : (ℕ × ℕ) × Fin d =>
            ‖ψ (p.1.1 * d + p.2.val) (p.1.2 * d + p.2.val)‖ₑ ^ 2)]
          refine tsum_congr fun z => ?_
          rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun i => ‖ψ (z.1 * d + i) (z.2 * d + i)‖ₑ ^ 2)]
    _ ≤ normSqE ψ := by
          unfold normSqE
          have hinj : Function.Injective
              (fun p : (ℕ × ℕ) × Fin d => (p.1.1 * d + p.2.val, p.1.2 * d + p.2.val)) := by
            intro p q hpq
            have h1 : p.1.1 * d + p.2.val = q.1.1 * d + q.2.val := congrArg Prod.fst hpq
            have h2 : p.1.2 * d + p.2.val = q.1.2 * d + q.2.val := congrArg Prod.snd hpq
            have hp := p.2.isLt
            have hq := q.2.isLt
            have hpos := Nat.pos_of_ne_zero hd
            have hr1 : p.1.1 = q.1.1 := by
              have := congrArg (· / d) h1
              rw [mul_comm p.1.1 d, mul_comm q.1.1 d,
                Nat.mul_add_div hpos, Nat.mul_add_div hpos,
                Nat.div_eq_of_lt hp, Nat.div_eq_of_lt hq, add_zero, add_zero] at this
              exact this
            have hr2 : p.1.2 = q.1.2 := by
              have := congrArg (· / d) h2
              rw [mul_comm p.1.2 d, mul_comm q.1.2 d,
                Nat.mul_add_div hpos, Nat.mul_add_div hpos,
                Nat.div_eq_of_lt hp, Nat.div_eq_of_lt hq, add_zero, add_zero] at this
              exact this
            have hi : p.2.val = q.2.val := by rw [hr1] at h1; omega
            exact Prod.ext (Prod.ext hr1 hr2) (Fin.ext hi)
          exact ENNReal.tsum_comp_le_tsum_of_injective hinj (fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ₑ ^ 2)

lemma protocol_le_normSq_step {α : Type*} (f : α → ℝ) (hf_nn : ∀ a, 0 ≤ f a)
    (T : α → Amplitude) (ψ : Amplitude)
    (hsum : ∑' a, normSqE (T a) = normSqE ψ)
    (hψ : normSqE ψ ≠ ⊤)
    (hle : ∀ a, normSqE (T a) ≠ ⊤ → f a ≤ normSq (T a)) :
    Summable f ∧ ∑' a, f a ≤ normSq ψ := by
  refine tsum_normSq_of_le f hf_nn (normSq_nonneg ψ) ?_
  calc ∑' a, ENNReal.ofReal (f a)
      ≤ ∑' a, normSqE (T a) := by
          refine ENNReal.tsum_le_tsum fun a => ?_
          have hTa : normSqE (T a) ≠ ⊤ :=
            ((ENNReal.le_tsum a).trans_eq hsum |>.trans_lt hψ.lt_top).ne
          exact (ENNReal.ofReal_le_ofReal (hle a hTa)).trans_eq (normSqE_eq_ofReal _ hTa).symm
    _ = normSqE ψ := hsum
    _ = ENNReal.ofReal (normSq ψ) := normSqE_eq_ofReal ψ hψ

lemma protocol_le_normSq {t : ℝ} (ht0 : 0 < t) {d n : ℕ} {f : Amplitude → ℝ}
    (hf : Protocol t d n f) :
    ∀ ψ, normSqE ψ ≠ ⊤ → f ψ ≤ normSq ψ := by
  induction hf with
  | finish =>
    intro ψ hψ
    have hle : ∑' z : ℕ × ℕ, ENNReal.ofReal
        (‖∑ i ∈ Finset.range d, ψ (z.1 * d + i) (z.2 * d + i)‖ ^ 2 / (d : ℝ)) ≤
        ENNReal.ofReal (normSq ψ) :=
      (bellOverlap_le_normSqE d ψ).trans_eq (normSqE_eq_ofReal ψ hψ)
    exact (tsum_normSq_of_le _ (fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (normSq_nonneg ψ) hle).2
  | alice K f hnext ih =>
    intro ψ hψ
    exact (protocol_le_normSq_step (fun r => f r (onAlice K r ψ))
      (fun r => protocol_nonneg (hnext r) _) (fun r => onAlice K r ψ) ψ
      (normSqE_onAlice_sum K ψ hψ) hψ (fun r h => ih r _ h)).2
  | bob K f hnext ih =>
    intro ψ hψ
    exact (protocol_le_normSq_step (fun r => f r (onBob K r ψ))
      (fun r => protocol_nonneg (hnext r) _) (fun r => onBob K r ψ) ψ
      (normSqE_onBob_sum K ψ hψ) hψ (fun r h => ih r _ h)).2
  | transmit f hnext ih =>
    intro ψ hψ
    exact (protocol_le_normSq_step (fun z : ℕ × ℕ => f (throughChannel t z.1 z.2 ψ))
      (fun _ => protocol_nonneg hnext _) (fun z : ℕ × ℕ => throughChannel t z.1 z.2 ψ) ψ
      (normSqE_throughChannel_sum ht0 ψ) hψ (fun _ h => ih _ h)).2

/-! ### 6. Deterministic Instruments -/

def instOfInj (φ : ℕ → ℕ) (hφ : Function.Injective φ) : Instrument where
  entry r a i := if r = 0 ∧ a = φ i then 1 else 0
  complete i j := by
    refine hasSum_ite_eq ((0 : ℕ), φ i) (if i = j then (1 : ℂ) else 0) |>.congr_fun ?_
    intro z
    by_cases hz : z = (0, φ i)
    · subst hz
      simp only [↓reduceIte, true_and]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hφ.ne hij]
    · simp only [hz, ↓reduceIte]
      have : ¬ (z.1 = 0 ∧ z.2 = φ i) := fun ⟨h1, h2⟩ => hz (Prod.ext h1 h2)
      rw [if_neg this, star_zero, zero_mul]

lemma onAlice_instOfEquiv (e : ℕ ≃ ℕ) (ψ : Amplitude) (a b : ℕ) :
    onAlice (instOfInj e e.injective) 0 ψ a b = ψ (e.symm a) b := by
  unfold onAlice instOfInj
  dsimp only
  rw [tsum_eq_single (e.symm a)]
  · simp
  · intro i hi
    have : a ≠ e i := fun h => hi (by simpa [h] using e.symm_apply_apply i |>.symm)
    simp [this]

lemma onAlice_instOfEquiv_ne_zero (e : ℕ ≃ ℕ) (r : ℕ) (hr : r ≠ 0) (ψ : Amplitude) :
    onAlice (instOfInj e e.injective) r ψ = fun _ _ => 0 := by
  ext a b; unfold onAlice instOfInj; simp [hr]

lemma onBob_instOfEquiv (e : ℕ ≃ ℕ) (ψ : Amplitude) (a b : ℕ) :
    onBob (instOfInj e e.injective) 0 ψ a b = ψ a (e.symm b) := by
  unfold onBob instOfInj
  dsimp only
  rw [tsum_eq_single (e.symm b)]
  · simp
  · intro i hi
    have : b ≠ e i := fun h => hi (by simpa [h] using e.symm_apply_apply i |>.symm)
    simp [this]

lemma onBob_instOfEquiv_ne_zero (e : ℕ ≃ ℕ) (r : ℕ) (hr : r ≠ 0) (ψ : Amplitude) :
    onBob (instOfInj e e.injective) r ψ = fun _ _ => 0 := by
  ext a b; unfold onBob instOfInj; simp [hr]

lemma onAlice_instOfInj_eq (φ : ℕ → ℕ) (hφ : Function.Injective φ) (ψ : Amplitude) (a b : ℕ) :
    onAlice (instOfInj φ hφ) 0 ψ a b =
      if h : ∃ i, a = φ i then ψ h.choose b else 0 := by
  unfold onAlice instOfInj
  dsimp only
  split_ifs with h
  · rw [tsum_eq_single h.choose]
    · rw [if_pos ⟨rfl, h.choose_spec⟩, one_mul]
    · intro i hi
      have : a ≠ φ i := fun ha => hi (hφ (ha.symm.trans h.choose_spec))
      rw [if_neg (fun ⟨_, h2⟩ => this h2), zero_mul]
  · simp_rw [show ∀ i, ¬ (a = φ i) from fun i ha => h ⟨i, ha⟩]
    simp

lemma onAlice_instOfInj_ne_zero (φ : ℕ → ℕ) (hφ : Function.Injective φ) (r : ℕ) (hr : r ≠ 0)
    (ψ : Amplitude) : onAlice (instOfInj φ hφ) r ψ = fun _ _ => 0 := by
  ext a b; unfold onAlice instOfInj; simp [hr]

lemma onBob_instOfInj_eq (φ : ℕ → ℕ) (hφ : Function.Injective φ) (ψ : Amplitude) (a b : ℕ) :
    onBob (instOfInj φ hφ) 0 ψ a b =
      if h : ∃ i, b = φ i then ψ a h.choose else 0 := by
  unfold onBob instOfInj
  dsimp only
  split_ifs with h
  · rw [tsum_eq_single h.choose]
    · rw [if_pos ⟨rfl, h.choose_spec⟩, one_mul]
    · intro i hi
      have : b ≠ φ i := fun hb => hi (hφ (hb.symm.trans h.choose_spec))
      rw [if_neg (fun ⟨_, h2⟩ => this h2), zero_mul]
  · simp_rw [show ∀ i, ¬ (b = φ i) from fun i hb => h ⟨i, hb⟩]
    simp

lemma onBob_instOfInj_ne_zero (φ : ℕ → ℕ) (hφ : Function.Injective φ) (r : ℕ) (hr : r ≠ 0)
    (ψ : Amplitude) : onBob (instOfInj φ hφ) r ψ = fun _ _ => 0 := by
  ext a b; unfold onBob instOfInj; simp [hr]

def instOfPairRead : Instrument where
  entry r a i := if Nat.pair a r = i then 1 else 0
  complete i j := by
    refine hasSum_ite_eq ((Nat.unpair i).2, (Nat.unpair i).1) (if i = j then (1 : ℂ) else 0)
      |>.congr_fun ?_
    intro z
    by_cases hz : z = ((Nat.unpair i).2, (Nat.unpair i).1)
    · subst hz
      simp only [↓reduceIte, Nat.pair_unpair]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp only [hz, ↓reduceIte]
      have : Nat.pair z.2 z.1 ≠ i := by
        intro h
        apply hz
        have := congrArg Nat.unpair h
        rw [Nat.unpair_pair] at this
        exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this)
      simp [this]

lemma onBob_instOfPairRead (r : ℕ) (ψ : Amplitude) (a b : ℕ) :
    onBob instOfPairRead r ψ a b = ψ a (Nat.pair b r) := by
  unfold onBob instOfPairRead
  dsimp only
  rw [tsum_eq_single (Nat.pair b r)]
  · simp
  · intro i hi; simp [hi.symm]

def liftRightInst (K : Instrument) : Instrument where
  entry r a i :=
    if (Nat.unpair a).1 = (Nat.unpair i).1 then
      K.entry r (Nat.unpair a).2 (Nat.unpair i).2
    else 0
  complete i j := by
    by_cases h1 : (Nat.unpair i).1 = (Nat.unpair j).1
    · have hij : (i = j) ↔ ((Nat.unpair i).2 = (Nat.unpair j).2) := by
        constructor
        · intro h; rw [h]
        · intro h2; rw [← Nat.pair_unpair i, ← Nat.pair_unpair j, h1, h2]
      let emb : ℕ × ℕ → ℕ × ℕ := fun z => (z.1, Nat.pair (Nat.unpair i).1 z.2)
      have hemb : Function.Injective emb := by
        intro x y h
        have hx := congrArg Prod.fst h
        have hy := congrArg (fun p => (Nat.unpair p.2).2) h
        simp [emb, Nat.unpair_pair] at hy
        exact Prod.ext hx hy
      have hcomp := K.complete (Nat.unpair i).2 (Nat.unpair j).2
      simp only [hij]
      refine (Function.Injective.hasSum_iff hemb ?_).mp ?_
      · intro z hz
        have hne : (Nat.unpair z.2).1 ≠ (Nat.unpair i).1 := by
          intro heq
          apply hz ⟨(z.1, (Nat.unpair z.2).2), ?_⟩
          simp [emb, ← heq, Nat.pair_unpair]
        simp [hne]
      · exact hcomp.congr_fun fun z => by simp [emb, Nat.unpair_pair, h1]
    · have hij : i ≠ j := fun h => h1 (by rw [h])
      simp only [hij, ↓reduceIte]
      have hzero : (fun z : ℕ × ℕ =>
          star (if (Nat.unpair z.2).1 = (Nat.unpair i).1 then
                  K.entry z.1 (Nat.unpair z.2).2 (Nat.unpair i).2 else 0) *
          (if (Nat.unpair z.2).1 = (Nat.unpair j).1 then
                  K.entry z.1 (Nat.unpair z.2).2 (Nat.unpair j).2 else 0)) = 0 := by
        funext z
        by_cases hz : (Nat.unpair z.2).1 = (Nat.unpair i).1
        · have hz' : (Nat.unpair z.2).1 ≠ (Nat.unpair j).1 := by rw [hz]; exact h1
          change star (if (Nat.unpair z.2).1 = (Nat.unpair i).1 then
              K.entry z.1 (Nat.unpair z.2).2 (Nat.unpair i).2 else 0) *
            (if (Nat.unpair z.2).1 = (Nat.unpair j).1 then
              K.entry z.1 (Nat.unpair z.2).2 (Nat.unpair j).2 else 0) = 0
          rw [if_pos hz, if_neg hz', mul_zero]
        · change star (if (Nat.unpair z.2).1 = (Nat.unpair i).1 then
              K.entry z.1 (Nat.unpair z.2).2 (Nat.unpair i).2 else 0) *
            (if (Nat.unpair z.2).1 = (Nat.unpair j).1 then
              K.entry z.1 (Nat.unpair z.2).2 (Nat.unpair j).2 else 0) = 0
          rw [if_neg hz, star_zero, zero_mul]
      rw [hzero]; exact hasSum_zero

lemma onAlice_liftRight_tensor (K : Instrument) (r : ℕ) (ψ φ : Amplitude) :
    onAlice (liftRightInst K) r (tensorAmp ψ φ) = tensorAmp ψ (onAlice K r φ) := by
  ext a b
  unfold onAlice liftRightInst tensorAmp
  dsimp only
  let emb : ℕ → ℕ := fun i2 => Nat.pair (Nat.unpair a).1 i2
  have hemb : Function.Injective emb := fun x y h => by
    simpa [emb, Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).2) h
  rw [← Function.Injective.tsum_eq hemb]
  · simp only [emb, Nat.unpair_pair, if_true]
    rw [← tsum_mul_left]
    exact tsum_congr fun i2 => by ring
  · intro i hi
    by_cases heq : (Nat.unpair a).1 = (Nat.unpair i).1
    · exact ⟨(Nat.unpair i).2, by simp [emb, heq, Nat.pair_unpair]⟩
    · exfalso; apply hi; simp [heq]

lemma onBob_liftRight_tensor (K : Instrument) (r : ℕ) (ψ φ : Amplitude) :
    onBob (liftRightInst K) r (tensorAmp ψ φ) = tensorAmp ψ (onBob K r φ) := by
  ext a b
  unfold onBob liftRightInst tensorAmp
  dsimp only
  let emb : ℕ → ℕ := fun i2 => Nat.pair (Nat.unpair b).1 i2
  have hemb : Function.Injective emb := fun x y h => by
    simpa [emb, Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).2) h
  rw [← Function.Injective.tsum_eq hemb]
  · simp only [emb, Nat.unpair_pair, if_true]
    rw [← tsum_mul_left]
    exact tsum_congr fun i2 => by ring
  · intro i hi
    by_cases heq : (Nat.unpair b).1 = (Nat.unpair i).1
    · exact ⟨(Nat.unpair i).2, by simp [emb, heq, Nat.pair_unpair]⟩
    · exfalso; apply hi; simp [heq]

def pairAssocEquiv : ℕ ≃ ℕ where
  toFun n :=
    let x := Nat.unpair n
    let y := Nat.unpair x.2
    Nat.pair (Nat.pair x.1 y.1) y.2
  invFun n :=
    let x := Nat.unpair n
    let y := Nat.unpair x.1
    Nat.pair y.1 (Nat.pair y.2 x.2)
  left_inv n := by simp [Nat.unpair_pair, Nat.pair_unpair]
  right_inv n := by simp [Nat.unpair_pair, Nat.pair_unpair]

lemma channel_liftRight_tensor (t : ℝ) (l g : ℕ) (ψ φ : Amplitude) :
    onBob (instOfInj pairAssocEquiv.symm pairAssocEquiv.symm.injective) 0
      (throughChannel t l g
        (onAlice (instOfInj pairAssocEquiv pairAssocEquiv.injective) 0 (tensorAmp ψ φ))) =
    tensorAmp ψ (throughChannel t l g φ) := by
  ext a b
  rw [onBob_instOfEquiv, Equiv.symm_symm]
  unfold throughChannel
  dsimp only
  rw [onAlice_instOfEquiv]
  unfold tensorAmp
  simp only [pairAssocEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Nat.unpair_pair]
  split_ifs <;> ring

/-! ### 7. ProtocolCont (continuation-passing style) -/

inductive ProtocolCont (t : ℝ) : ℕ → ((Amplitude → ℝ) → Amplitude → ℝ) → Prop where
  | finish : ProtocolCont t 0 (fun k ψ => k ψ)
  | alice {n : ℕ} (K : Instrument) (F : ℕ → (Amplitude → ℝ) → Amplitude → ℝ)
      (next : ∀ r, ProtocolCont t n (F r)) :
      ProtocolCont t n (fun k ψ => ∑' r, F r k (onAlice K r ψ))
  | bob {n : ℕ} (K : Instrument) (F : ℕ → (Amplitude → ℝ) → Amplitude → ℝ)
      (next : ∀ r, ProtocolCont t n (F r)) :
      ProtocolCont t n (fun k ψ => ∑' r, F r k (onBob K r ψ))
  | transmit {n : ℕ} (F : (Amplitude → ℝ) → Amplitude → ℝ) (next : ProtocolCont t n F) :
      ProtocolCont t (n + 1) (fun k ψ => ∑' z : ℕ × ℕ, F k (throughChannel t z.1 z.2 ψ))

lemma protocol_to_cont {t : ℝ} {d n : ℕ} {f : Amplitude → ℝ} (hf : Protocol t d n f) :
    ∃ F, ProtocolCont t n F ∧ F (bellOverlap d) = f := by
  induction hf with
  | finish => exact ⟨fun k ψ => k ψ, ProtocolCont.finish, rfl⟩
  | alice K _ _ ih =>
    choose F hF hFeq using ih
    refine ⟨fun k ψ => ∑' r, F r k (onAlice K r ψ), ProtocolCont.alice K F hF, ?_⟩
    funext ψ; exact tsum_congr fun r => by rw [hFeq r]
  | bob K _ _ ih =>
    choose F hF hFeq using ih
    refine ⟨fun k ψ => ∑' r, F r k (onBob K r ψ), ProtocolCont.bob K F hF, ?_⟩
    funext ψ; exact tsum_congr fun r => by rw [hFeq r]
  | transmit _ _ ih =>
    obtain ⟨F, hF, hFeq⟩ := ih
    refine ⟨fun k ψ => ∑' z : ℕ × ℕ, F k (throughChannel t z.1 z.2 ψ),
      ProtocolCont.transmit F hF, ?_⟩
    funext ψ; exact tsum_congr fun z => by rw [hFeq]

lemma ProtocolCont.apply_protocol {t : ℝ} {d n₁ n₂ : ℕ}
    {F : (Amplitude → ℝ) → Amplitude → ℝ} (hF : ProtocolCont t n₁ F)
    {k : Amplitude → ℝ} (hk : Protocol t d n₂ k) :
    Protocol t d (n₁ + n₂) (F k) := by
  induction hF with
  | finish => simpa using hk
  | alice K _ _ ih => exact Protocol.alice K _ (fun r => ih r)
  | bob K _ _ ih => exact Protocol.bob K _ (fun r => ih r)
  | transmit F' hnext ih =>
    rename_i n'
    change Protocol t d (n' + 1 + n₂) (fun ψ => ∑' z : ℕ × ℕ, F' k (throughChannel t z.1 z.2 ψ))
    rw [show n' + 1 + n₂ = (n' + n₂) + 1 by omega]
    exact Protocol.transmit _ ih

lemma ProtocolCont.comp {t : ℝ} {n₁ n₂ : ℕ}
    {F₁ : (Amplitude → ℝ) → Amplitude → ℝ} (hF₁ : ProtocolCont t n₁ F₁)
    {F₂ : (Amplitude → ℝ) → Amplitude → ℝ} (hF₂ : ProtocolCont t n₂ F₂) :
    ProtocolCont t (n₁ + n₂) (fun k => F₁ (F₂ k)) := by
  induction hF₁ with
  | finish => simpa using hF₂
  | alice K _ _ ih => exact ProtocolCont.alice K _ ih
  | bob K _ _ ih => exact ProtocolCont.bob K _ ih
  | transmit F' hnext ih =>
    rename_i n'
    change ProtocolCont t (n' + 1 + n₂) (fun k ψ => ∑' z : ℕ × ℕ, F' (F₂ k) (throughChannel t z.1 z.2 ψ))
    rw [show n' + 1 + n₂ = (n' + n₂) + 1 by omega]
    exact ProtocolCont.transmit _ ih

lemma ProtocolCont.congr_on_valid {t : ℝ} (ht0 : 0 < t) {n : ℕ}
    {F : (Amplitude → ℝ) → Amplitude → ℝ} (hF : ProtocolCont t n F)
    {k₁ k₂ : Amplitude → ℝ} (heq : ∀ ψ, normSqE ψ ≠ ⊤ → k₁ ψ = k₂ ψ) :
    ∀ ψ, normSqE ψ ≠ ⊤ → F k₁ ψ = F k₂ ψ := by
  induction hF with
  | finish => exact heq
  | alice K _ _ ih =>
    intro ψ hψ
    exact tsum_congr fun r => ih r _ (onAlice_normSqE_ne_top K r ψ hψ)
  | bob K _ _ ih =>
    intro ψ hψ
    exact tsum_congr fun r => ih r _ (onBob_normSqE_ne_top K r ψ hψ)
  | transmit _ _ ih =>
    intro ψ hψ
    exact tsum_congr fun z => ih _ (throughChannel_normSqE_ne_top ht0 z.1 z.2 hψ)

lemma ProtocolCont.nonneg {t : ℝ} {n : ℕ} {F : (Amplitude → ℝ) → Amplitude → ℝ}
    (hF : ProtocolCont t n F) {k : Amplitude → ℝ} (hk : ∀ ψ, 0 ≤ k ψ) :
    ∀ ψ, 0 ≤ F k ψ := by
  induction hF with
  | finish => exact hk
  | alice _ _ _ ih => intro ψ; exact tsum_nonneg fun r => ih r _
  | bob _ _ _ ih => intro ψ; exact tsum_nonneg fun r => ih r _
  | transmit _ _ ih => intro ψ; exact tsum_nonneg fun z => ih _

lemma ProtocolCont.le_normSq {t : ℝ} (ht0 : 0 < t) {n : ℕ}
    {F : (Amplitude → ℝ) → Amplitude → ℝ} (hF : ProtocolCont t n F)
    {k : Amplitude → ℝ} (hk_nn : ∀ ψ, 0 ≤ k ψ)
    (hk_le : ∀ ψ, normSqE ψ ≠ ⊤ → k ψ ≤ normSq ψ) :
    ∀ ψ, normSqE ψ ≠ ⊤ → F k ψ ≤ normSq ψ := by
  induction hF with
  | finish => exact hk_le
  | alice K F' hnext ih =>
    intro ψ hψ
    exact (protocol_le_normSq_step (fun r => F' r k (onAlice K r ψ))
      (fun r => (hnext r).nonneg hk_nn _) (fun r => onAlice K r ψ) ψ
      (normSqE_onAlice_sum K ψ hψ) hψ (fun r h => ih r _ h)).2
  | bob K F' hnext ih =>
    intro ψ hψ
    exact (protocol_le_normSq_step (fun r => F' r k (onBob K r ψ))
      (fun r => (hnext r).nonneg hk_nn _) (fun r => onBob K r ψ) ψ
      (normSqE_onBob_sum K ψ hψ) hψ (fun r h => ih r _ h)).2
  | transmit F' hnext ih =>
    intro ψ hψ
    exact (protocol_le_normSq_step (fun z : ℕ × ℕ => F' k (throughChannel t z.1 z.2 ψ))
      (fun _ => hnext.nonneg hk_nn _) (fun z : ℕ × ℕ => throughChannel t z.1 z.2 ψ) ψ
      (normSqE_throughChannel_sum ht0 ψ) hψ (fun _ h => ih _ h)).2

lemma ProtocolCont.summable_branch_of_le {t : ℝ} (ht0 : 0 < t) {n : ℕ}
    {F : (Amplitude → ℝ) → Amplitude → ℝ} (hF : ProtocolCont t n F)
    {k : Amplitude → ℝ} (hk_nn : ∀ ψ, 0 ≤ k ψ)
    (hk_le : ∀ ψ, normSqE ψ ≠ ⊤ → k ψ ≤ normSq ψ)
    {α : Type*} (T : α → Amplitude → Amplitude)
    (hT : ∀ ψ, normSqE ψ ≠ ⊤ → ∀ a, normSqE (T a ψ) ≠ ⊤)
    (hTsum : ∀ ψ, normSqE ψ ≠ ⊤ → ∑' a, normSqE (T a ψ) = normSqE ψ) :
    ∀ ψ, normSqE ψ ≠ ⊤ → Summable (fun a => F k (T a ψ)) := by
  intro ψ hψ
  have hle : ∑' a, ENNReal.ofReal (F k (T a ψ)) ≤ ENNReal.ofReal (normSq ψ) := by
    calc ∑' a, ENNReal.ofReal (F k (T a ψ))
        ≤ ∑' a, ENNReal.ofReal (normSq (T a ψ)) :=
            ENNReal.tsum_le_tsum fun a =>
              ENNReal.ofReal_le_ofReal (hF.le_normSq ht0 hk_nn hk_le _ (hT ψ hψ a))
      _ = ∑' a, normSqE (T a ψ) :=
            tsum_congr fun a => (normSqE_eq_ofReal _ (hT ψ hψ a)).symm
      _ = normSqE ψ := hTsum ψ hψ
      _ = ENNReal.ofReal (normSq ψ) := normSqE_eq_ofReal ψ hψ
  exact (tsum_normSq_of_le _ (fun a => hF.nonneg hk_nn _) (normSq_nonneg ψ) hle).1

lemma ProtocolCont.linear_finset {t : ℝ} (ht0 : 0 < t) {n : ℕ}
    {F : (Amplitude → ℝ) → Amplitude → ℝ} (hF : ProtocolCont t n F)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (k : ι → Amplitude → ℝ)
    (hk_nn : ∀ i ∈ s, ∀ ψ, 0 ≤ k i ψ)
    (hk_le : ∀ i ∈ s, ∀ ψ, normSqE ψ ≠ ⊤ → k i ψ ≤ normSq ψ) :
    ∀ ψ, normSqE ψ ≠ ⊤ →
      F (fun φ => ∑ i ∈ s, c i * k i φ) ψ = ∑ i ∈ s, c i * F (k i) ψ := by
  induction hF with
  | finish => intro ψ _; rfl
  | alice K F' hnext ih =>
    intro ψ hψ
    dsimp only
    have hstep : ∀ r, F' r (fun φ => ∑ i ∈ s, c i * k i φ) (onAlice K r ψ) =
        ∑ i ∈ s, c i * F' r (k i) (onAlice K r ψ) :=
      fun r => ih r _ (onAlice_normSqE_ne_top K r ψ hψ)
    rw [tsum_congr hstep]
    have hsum : ∀ i ∈ s, Summable (fun r => c i * F' r (k i) (onAlice K r ψ)) := fun i hi =>
      (protocol_le_normSq_step (fun r => F' r (k i) (onAlice K r ψ))
        (fun r => (hnext r).nonneg (hk_nn i hi) _) (fun r => onAlice K r ψ) ψ
        (normSqE_onAlice_sum K ψ hψ) hψ
        (fun r h => (hnext r).le_normSq ht0 (hk_nn i hi) (hk_le i hi) _ h)).1.mul_left (c i)
    rw [Summable.tsum_finsetSum hsum]
    exact Finset.sum_congr rfl fun i hi => tsum_mul_left
  | bob K F' hnext ih =>
    intro ψ hψ
    dsimp only
    have hstep : ∀ r, F' r (fun φ => ∑ i ∈ s, c i * k i φ) (onBob K r ψ) =
        ∑ i ∈ s, c i * F' r (k i) (onBob K r ψ) :=
      fun r => ih r _ (onBob_normSqE_ne_top K r ψ hψ)
    rw [tsum_congr hstep]
    have hsum : ∀ i ∈ s, Summable (fun r => c i * F' r (k i) (onBob K r ψ)) := fun i hi =>
      (protocol_le_normSq_step (fun r => F' r (k i) (onBob K r ψ))
        (fun r => (hnext r).nonneg (hk_nn i hi) _) (fun r => onBob K r ψ) ψ
        (normSqE_onBob_sum K ψ hψ) hψ
        (fun r h => (hnext r).le_normSq ht0 (hk_nn i hi) (hk_le i hi) _ h)).1.mul_left (c i)
    rw [Summable.tsum_finsetSum hsum]
    exact Finset.sum_congr rfl fun i hi => tsum_mul_left
  | transmit F' hnext ih =>
    intro ψ hψ
    dsimp only
    have hstep : ∀ z : ℕ × ℕ,
        F' (fun φ => ∑ i ∈ s, c i * k i φ) (throughChannel t z.1 z.2 ψ) =
        ∑ i ∈ s, c i * F' (k i) (throughChannel t z.1 z.2 ψ) :=
      fun z => ih _ (throughChannel_normSqE_ne_top ht0 z.1 z.2 hψ)
    rw [tsum_congr hstep]
    have hsum : ∀ i ∈ s, Summable (fun z : ℕ × ℕ => c i * F' (k i) (throughChannel t z.1 z.2 ψ)) :=
      fun i hi =>
        (protocol_le_normSq_step (fun z : ℕ × ℕ => F' (k i) (throughChannel t z.1 z.2 ψ))
          (fun _ => hnext.nonneg (hk_nn i hi) _) (fun z : ℕ × ℕ => throughChannel t z.1 z.2 ψ) ψ
          (normSqE_throughChannel_sum ht0 ψ) hψ
          (fun _ h => hnext.le_normSq ht0 (hk_nn i hi) (hk_le i hi) _ h)).1.mul_left (c i)
    rw [Summable.tsum_finsetSum hsum]
    exact Finset.sum_congr rfl fun i hi => tsum_mul_left

lemma ProtocolCont.const_mul {t : ℝ} {n : ℕ}
    {F : (Amplitude → ℝ) → Amplitude → ℝ} (hF : ProtocolCont t n F)
    (c : ℝ) (hc : 0 ≤ c) (k : Amplitude → ℝ) :
    ∀ ψ, F (fun φ => c * k φ) ψ = c * F k ψ := by
  induction hF with
  | finish => intro _; rfl
  | alice _ _ _ ih => intro _; rw [← tsum_mul_left]; exact tsum_congr fun r => ih r _
  | bob _ _ _ ih => intro _; rw [← tsum_mul_left]; exact tsum_congr fun r => ih r _
  | transmit _ _ ih => intro _; rw [← tsum_mul_left]; exact tsum_congr fun z => ih _

lemma ProtocolCont.smul {t : ℝ} {n : ℕ}
    {F : (Amplitude → ℝ) → Amplitude → ℝ} (hF : ProtocolCont t n F)
    {k : Amplitude → ℝ} (hk : ∀ (c : ℂ) ψ, k (fun a b => c * ψ a b) = ‖c‖ ^ 2 * k ψ) :
    ∀ (c : ℂ) ψ, F k (fun a b => c * ψ a b) = ‖c‖ ^ 2 * F k ψ := by
  induction hF with
  | finish => exact hk
  | alice K _ _ ih =>
    intro c ψ; rw [← tsum_mul_left]; exact tsum_congr fun r => by rw [onAlice_smul, ih r]
  | bob K _ _ ih =>
    intro c ψ; rw [← tsum_mul_left]; exact tsum_congr fun r => by rw [onBob_smul, ih r]
  | transmit _ _ ih =>
    intro c ψ; rw [← tsum_mul_left]; exact tsum_congr fun z => by rw [throughChannel_smul, ih]

lemma protocolCont_normSq_eq_step {α : Type*} (T : α → Amplitude) (ψ : Amplitude)
    (hsum : ∑' a, normSqE (T a) = normSqE ψ) (hψ : normSqE ψ ≠ ⊤) :
    ∑' a, normSq (T a) = normSq ψ := by
  have hTa : ∀ a, normSqE (T a) ≠ ⊤ := fun a =>
    ((ENNReal.le_tsum a).trans_eq hsum |>.trans_lt hψ.lt_top).ne
  have hs : Summable (fun a => normSq (T a)) :=
    (protocol_le_normSq_step (fun a => normSq (T a)) (fun _ => normSq_nonneg _)
      T ψ hsum hψ (fun _ _ => le_rfl)).1
  have heq : ENNReal.ofReal (∑' a, normSq (T a)) = ENNReal.ofReal (normSq ψ) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => normSq_nonneg _) hs]
    exact ((tsum_congr fun a => (normSqE_eq_ofReal (T a) (hTa a)).symm).trans hsum).trans
      (normSqE_eq_ofReal ψ hψ)
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => normSq_nonneg _) (normSq_nonneg ψ)).mp heq

lemma ProtocolCont.normSq_eq {t : ℝ} (ht0 : 0 < t) {n : ℕ}
    {F : (Amplitude → ℝ) → Amplitude → ℝ} (hF : ProtocolCont t n F) :
    ∀ ψ, normSqE ψ ≠ ⊤ → F normSq ψ = normSq ψ := by
  induction hF with
  | finish => intro _ _; rfl
  | alice K F' _ ih =>
    intro ψ hψ; dsimp only
    rw [tsum_congr fun r => ih r _ (onAlice_normSqE_ne_top K r ψ hψ)]
    exact protocolCont_normSq_eq_step (fun r => onAlice K r ψ) ψ (normSqE_onAlice_sum K ψ hψ) hψ
  | bob K F' _ ih =>
    intro ψ hψ; dsimp only
    rw [tsum_congr fun r => ih r _ (onBob_normSqE_ne_top K r ψ hψ)]
    exact protocolCont_normSq_eq_step (fun r => onBob K r ψ) ψ (normSqE_onBob_sum K ψ hψ) hψ
  | transmit F' _ ih =>
    intro ψ hψ; dsimp only
    have h1 : ∀ z : ℕ × ℕ, F' normSq (throughChannel t z.1 z.2 ψ) =
        normSq (throughChannel t z.1 z.2 ψ) :=
      fun z => ih (throughChannel t z.1 z.2 ψ) (throughChannel_normSqE_ne_top ht0 z.1 z.2 hψ)
    rw [tsum_congr h1]
    exact protocolCont_normSq_eq_step (fun z : ℕ × ℕ => throughChannel t z.1 z.2 ψ) ψ
      (normSqE_throughChannel_sum ht0 ψ) hψ

/-! ### 8. Helper protocol steps: Alice/Bob Equiv, Alice/Bob Inj, dummy transmit, tensor-right -/

def aliceEquivCont (t : ℝ) (e : ℕ ≃ ℕ) : (Amplitude → ℝ) → Amplitude → ℝ :=
  fun k ψ => ∑' r, k (onAlice (instOfInj e e.injective) r ψ)

lemma protocolCont_aliceEquiv (t : ℝ) (e : ℕ ≃ ℕ) :
    ProtocolCont t 0 (aliceEquivCont t e) :=
  ProtocolCont.alice _ _ (fun _ => ProtocolCont.finish)

lemma aliceEquivCont_apply {t : ℝ} {k : Amplitude → ℝ} (hk0 : k (fun _ _ => 0) = 0)
    (e : ℕ ≃ ℕ) (ψ : Amplitude) :
    aliceEquivCont t e k ψ = k (fun a b => ψ (e.symm a) b) := by
  unfold aliceEquivCont
  rw [tsum_eq_single 0]
  · congr 1; ext a b; exact onAlice_instOfEquiv e ψ a b
  · intro r hr; rw [onAlice_instOfEquiv_ne_zero e r hr, hk0]

def bobEquivCont (t : ℝ) (e : ℕ ≃ ℕ) : (Amplitude → ℝ) → Amplitude → ℝ :=
  fun k ψ => ∑' r, k (onBob (instOfInj e e.injective) r ψ)

lemma protocolCont_bobEquiv (t : ℝ) (e : ℕ ≃ ℕ) :
    ProtocolCont t 0 (bobEquivCont t e) :=
  ProtocolCont.bob _ _ (fun _ => ProtocolCont.finish)

lemma bobEquivCont_apply {t : ℝ} {k : Amplitude → ℝ} (hk0 : k (fun _ _ => 0) = 0)
    (e : ℕ ≃ ℕ) (ψ : Amplitude) :
    bobEquivCont t e k ψ = k (fun a b => ψ a (e.symm b)) := by
  unfold bobEquivCont
  rw [tsum_eq_single 0]
  · congr 1; ext a b; exact onBob_instOfEquiv e ψ a b
  · intro r hr; rw [onBob_instOfEquiv_ne_zero e r hr, hk0]

def aliceInjCont (t : ℝ) (φ : ℕ → ℕ) (hφ : Function.Injective φ) : (Amplitude → ℝ) → Amplitude → ℝ :=
  fun k ψ => ∑' r, k (onAlice (instOfInj φ hφ) r ψ)

lemma protocolCont_aliceInj (t : ℝ) (φ : ℕ → ℕ) (hφ : Function.Injective φ) :
    ProtocolCont t 0 (aliceInjCont t φ hφ) :=
  ProtocolCont.alice _ _ (fun _ => ProtocolCont.finish)

lemma aliceInjCont_apply {t : ℝ} {k : Amplitude → ℝ} (hk0 : k (fun _ _ => 0) = 0)
    (φ : ℕ → ℕ) (hφ : Function.Injective φ) (ψ : Amplitude) :
    aliceInjCont t φ hφ k ψ = k (fun a b => if h : ∃ i, a = φ i then ψ h.choose b else 0) := by
  unfold aliceInjCont
  rw [tsum_eq_single 0]
  · congr 1; ext a b; exact onAlice_instOfInj_eq φ hφ ψ a b
  · intro r hr; rw [onAlice_instOfInj_ne_zero φ hφ r hr, hk0]

def bobInjCont (t : ℝ) (φ : ℕ → ℕ) (hφ : Function.Injective φ) : (Amplitude → ℝ) → Amplitude → ℝ :=
  fun k ψ => ∑' r, k (onBob (instOfInj φ hφ) r ψ)

lemma protocolCont_bobInj (t : ℝ) (φ : ℕ → ℕ) (hφ : Function.Injective φ) :
    ProtocolCont t 0 (bobInjCont t φ hφ) :=
  ProtocolCont.bob _ _ (fun _ => ProtocolCont.finish)

lemma bobInjCont_apply {t : ℝ} {k : Amplitude → ℝ} (hk0 : k (fun _ _ => 0) = 0)
    (φ : ℕ → ℕ) (hφ : Function.Injective φ) (ψ : Amplitude) :
    bobInjCont t φ hφ k ψ = k (fun a b => if h : ∃ i, b = φ i then ψ a h.choose else 0) := by
  unfold bobInjCont
  rw [tsum_eq_single 0]
  · congr 1; ext a b; exact onBob_instOfInj_eq φ hφ ψ a b
  · intro r hr; rw [onBob_instOfInj_ne_zero φ hφ r hr, hk0]

lemma pairZeroInj : Function.Injective (fun a : ℕ => Nat.pair a 0) := fun x y h => by
  simpa [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).1) h

def tensorInitCont (t : ℝ) : (Amplitude → ℝ) → Amplitude → ℝ :=
  fun k ψ => aliceInjCont t (fun a => Nat.pair a 0) pairZeroInj
    (bobInjCont t (fun b => Nat.pair b 0) pairZeroInj k) ψ

lemma protocolCont_tensorInit (t : ℝ) : ProtocolCont t 0 (tensorInitCont t) :=
  (protocolCont_aliceInj t _ pairZeroInj).comp (protocolCont_bobInj t _ pairZeroInj)

lemma tensorInitCont_apply {t : ℝ} {k : Amplitude → ℝ} (hk0 : k (fun _ _ => 0) = 0)
    (ψ : Amplitude) :
    tensorInitCont t k ψ = k (tensorAmp ψ initial) := by
  unfold tensorInitCont
  have hbob0 : bobInjCont t (fun b => Nat.pair b 0) pairZeroInj k (fun _ _ => 0) = 0 := by
    rw [bobInjCont_apply (t := t) hk0]
    have : (fun (a b : ℕ) => if _ : ∃ i, b = Nat.pair i 0 then (0 : ℂ) else 0) = fun _ _ => 0 := by
      ext a b; split_ifs <;> rfl
    rw [this, hk0]
  rw [aliceInjCont_apply (t := t) hbob0, bobInjCont_apply (t := t) hk0]
  congr 1; ext a b
  unfold tensorAmp initial
  have ha : (∃ i, a = Nat.pair i 0) ↔ (Nat.unpair a).2 = 0 := by
    constructor
    · rintro ⟨i, rfl⟩; simp [Nat.unpair_pair]
    · intro h; exact ⟨(Nat.unpair a).1, by rw [← h, Nat.pair_unpair]⟩
  have hb : (∃ i, b = Nat.pair i 0) ↔ (Nat.unpair b).2 = 0 := by
    constructor
    · rintro ⟨i, rfl⟩; simp [Nat.unpair_pair]
    · intro h; exact ⟨(Nat.unpair b).1, by rw [← h, Nat.pair_unpair]⟩
  by_cases h1 : (Nat.unpair a).2 = 0 <;> by_cases h2 : (Nat.unpair b).2 = 0
  · have ha' := ha.mpr h1
    have hb' := hb.mpr h2
    simp only [hb', ↓reduceDIte, ha', h1, h2, and_self, ↓reduceIte, mul_one]
    have hca : ha'.choose = (Nat.unpair a).1 := by
      have := congrArg (fun n => (Nat.unpair n).1) ha'.choose_spec
      simpa [Nat.unpair_pair] using this.symm
    have hcb : hb'.choose = (Nat.unpair b).1 := by
      have := congrArg (fun n => (Nat.unpair n).1) hb'.choose_spec
      simpa [Nat.unpair_pair] using this.symm
    rw [hca, hcb]
  · have hb' : ¬ ∃ i, b = Nat.pair i 0 := mt hb.mp h2
    simp [hb', h2]
  · have ha' : ¬ ∃ i, a = Nat.pair i 0 := mt ha.mp h1
    have hb' := hb.mpr h2
    simp [hb', ha', h1]
  · have hb' : ¬ ∃ i, b = Nat.pair i 0 := mt hb.mp h2
    simp [hb', h2]

/-! ### 9. Dummy transmit (preserves exact state & fidelity) -/

def dummyTransmitCont (t : ℝ) : (Amplitude → ℝ) → Amplitude → ℝ :=
  fun k ψ =>
    aliceInjCont t (fun a => Nat.pair a 0) pairZeroInj
      (fun ψ₁ => ∑' z : ℕ × ℕ, ∑' r : ℕ, k (onBob instOfPairRead r (throughChannel t z.1 z.2 ψ₁))) ψ

lemma protocolCont_dummyTransmit (t : ℝ) : ProtocolCont t 1 (dummyTransmitCont t) :=
  (protocolCont_aliceInj t _ pairZeroInj).comp
    (ProtocolCont.transmit (fun k ψ => ∑' r, k (onBob instOfPairRead r ψ))
      (ProtocolCont.bob _ _ (fun _ => ProtocolCont.finish)))

lemma dummyTransmitCont_apply {t : ℝ} (ht0 : 0 < t) {k : Amplitude → ℝ}
    (hk_nn : ∀ ψ, 0 ≤ k ψ)
    (hk_smul : ∀ (c : ℂ) ψ, k (fun a b => c * ψ a b) = ‖c‖ ^ 2 * k ψ)
    (ψ : Amplitude) :
    dummyTransmitCont t k ψ = k ψ := by
  have hk0 : k (fun _ _ => 0) = 0 := by simpa using hk_smul 0 (fun _ _ => 0)
  have hinner0 : (∑' z : ℕ × ℕ, ∑' r : ℕ,
      k (onBob instOfPairRead r (throughChannel t z.1 z.2 (fun _ _ => 0)))) = 0 := by
    have : ∀ z : ℕ × ℕ, ∀ r : ℕ,
        onBob instOfPairRead r (throughChannel t z.1 z.2 (fun _ _ => 0)) = fun _ _ => 0 := by
      intro z r; ext a b; rw [onBob_instOfPairRead]; unfold throughChannel; simp
    simp [this, hk0]
  unfold dummyTransmitCont
  rw [aliceInjCont_apply (t := t) hinner0]
  let ψ₁ : Amplitude := fun a b =>
    if h : ∃ i, a = Nat.pair i 0 then ψ h.choose b else 0
  have hbranch : ∀ l g r : ℕ,
      onBob instOfPairRead r (throughChannel t l g ψ₁) =
        fun a b => (if l = 0 ∧ r = g then (coefficient t 0 g 0 : ℂ) else 0) * ψ a b := by
    intro l g r
    ext a b
    rw [onBob_instOfPairRead]
    unfold throughChannel
    simp only [Nat.unpair_pair]
    by_cases hg : g ≤ r
    · simp only [hg, ↓reduceIte]
      have hex : (∃ i, Nat.pair a (r - g + l) = Nat.pair i 0) ↔ (l = 0 ∧ r = g) := by
        constructor
        · rintro ⟨i, hi⟩
          have := congrArg (fun n => (Nat.unpair n).2) hi
          simp [Nat.unpair_pair] at this
          omega
        · rintro ⟨hl0, hrg⟩
          exact ⟨a, by simp [hl0, hrg]⟩
      by_cases hcond : l = 0 ∧ r = g
      · rcases hcond with ⟨rfl, rfl⟩
        have hch : (hex.mpr ⟨rfl, rfl⟩).choose = a := by
          have := congrArg (fun n => (Nat.unpair n).1) (hex.mpr ⟨rfl, rfl⟩).choose_spec
          simpa [Nat.unpair_pair] using this.symm
        simp [ψ₁, hex.mpr ⟨rfl, rfl⟩, hch]
      · have hne : ¬ ∃ i, Nat.pair a (r - g + l) = Nat.pair i 0 := mt hex.mp hcond
        dsimp only [ψ₁]
        rw [dif_neg hne, if_neg hcond, mul_zero, zero_mul]
    · have hcond : ¬ (l = 0 ∧ r = g) := fun ⟨_, hrg⟩ => hg hrg.ge
      rw [if_neg hg, if_neg hcond, zero_mul]
  have heval : ∀ z : ℕ × ℕ,
      (∑' r : ℕ, k (onBob instOfPairRead r (throughChannel t z.1 z.2 ψ₁))) =
      if z.1 = 0 then (coefficient t 0 z.2 0) ^ 2 * k ψ else 0 := by
    rintro ⟨l, g⟩
    by_cases hl : l = 0
    · subst hl
      simp only [↓reduceIte]
      rw [tsum_eq_single g]
      · rw [hbranch 0 g g, hk_smul]
        simp [Complex.norm_real, Real.norm_of_nonneg (coefficient_nonneg t 0 g 0)]
      · intro r hr
        rw [hbranch 0 g r, hk_smul]
        simp [hr]
    · simp only [hl, ↓reduceIte]
      have : ∀ r, k (onBob instOfPairRead r (throughChannel t l g ψ₁)) = 0 := by
        intro r; rw [hbranch l g r, hk_smul]; simp [hl]
      simp [this]
  rw [tsum_congr heval]
  have hsum_prod : Summable (fun z : ℕ × ℕ => if z.1 = 0 then coefficient t 0 z.2 0 ^ 2 * k ψ else 0) := by
    refine (summable_prod_of_nonneg (fun z => by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (hk_nn ψ)
      · exact le_rfl)).mpr ⟨?_, ?_⟩
    · intro l; dsimp only
      by_cases hl : l = 0
      · simp only [hl, ↓reduceIte]
        exact (hasSum_coeff_sq_g ht0 0 0).summable.mul_right (k ψ)
      · simp [hl]
    · refine summable_of_ne_finset_zero (s := {0}) fun l hl => ?_
      simp [Finset.mem_singleton.not.mp hl]
  rw [hsum_prod.tsum_prod' (fun l => by
    dsimp only; by_cases hl : l = 0
    · simp only [hl, ↓reduceIte]; exact (hasSum_coeff_sq_g ht0 0 0).summable.mul_right (k ψ)
    · simp [hl])]
  rw [tsum_eq_single 0]
  · simp only [↓reduceIte]
    rw [tsum_mul_right]
    have hsum1 := (hasSum_coeff_sq_g ht0 0 0).tsum_eq
    simp at hsum1
    rw [hsum1, one_mul]
  · intro l hl; simp [hl]

lemma dummyTransmit_iter {t : ℝ} (ht0 : 0 < t) {d n : ℕ} {f : Amplitude → ℝ}
    (hf : Protocol t d n f) :
    ∀ rem : ℕ, ∃ g : Amplitude → ℝ, Protocol t d (rem + n) g ∧ ∀ ψ, g ψ = f ψ := by
  intro rem
  induction rem with
  | zero => exact ⟨f, by simpa using hf, fun _ => rfl⟩
  | succ rem ih =>
    obtain ⟨g, hg, hgeq⟩ := ih
    refine ⟨dummyTransmitCont t g, ?_, ?_⟩
    · rw [show rem + 1 + n = 1 + (rem + n) by omega]
      exact (protocolCont_dummyTransmit t).apply_protocol hg
    · intro ψ
      rw [dummyTransmitCont_apply ht0 (protocol_nonneg hg) (protocol_smul hg), hgeq]

/-! ### 10. Lifting a ProtocolCont to the right factor of Nat.pair -/

lemma ProtocolCont.zero {t : ℝ} {n : ℕ} {F : (Amplitude → ℝ) → Amplitude → ℝ}
    (hF : ProtocolCont t n F) {k : Amplitude → ℝ} (hk0 : k (fun _ _ => 0) = 0) :
    F k (fun _ _ => 0) = 0 := by
  induction hF with
  | finish => exact hk0
  | alice K _ _ ih =>
    have h0 : ∀ r, onAlice K r (fun _ _ => 0) = fun _ _ => 0 := by
      intro r; ext a b; simp [onAlice]
    simp [h0, ih]
  | bob K _ _ ih =>
    have h0 : ∀ r, onBob K r (fun _ _ => 0) = fun _ _ => 0 := by
      intro r; ext a b; simp [onBob]
    simp [h0, ih]
  | transmit _ _ ih =>
    have h0 : ∀ z : ℕ × ℕ, throughChannel t z.1 z.2 (fun _ _ => 0) = fun _ _ => 0 := by
      intro z; ext a b; unfold throughChannel; simp
    simp [h0, ih]

lemma protocolCont_liftRight {t : ℝ} (ht0 : 0 < t) {n : ℕ}
    {F : (Amplitude → ℝ) → Amplitude → ℝ} (hF : ProtocolCont t n F) :
    ∃ G, ProtocolCont t n G ∧
      ∀ (k : Amplitude → ℝ), k (fun _ _ => 0) = 0 →
        ∀ (ψ φ : Amplitude), normSqE ψ ≠ ⊤ → normSqE φ ≠ ⊤ →
          G k (tensorAmp ψ φ) = F (fun φ' => k (tensorAmp ψ φ')) φ := by
  induction hF with
  | finish =>
    exact ⟨fun k ψ => k ψ, ProtocolCont.finish, fun _ _ _ _ _ _ => rfl⟩
  | alice K F' _ ih =>
    choose G hG hGeq using ih
    refine ⟨fun k ψ => ∑' r, G r k (onAlice (liftRightInst K) r ψ),
      ProtocolCont.alice (liftRightInst K) G hG, ?_⟩
    intro k hk0 ψ φ hψ hφ
    refine tsum_congr fun r => ?_
    rw [onAlice_liftRight_tensor]
    exact hGeq r k hk0 ψ (onAlice K r φ) hψ (onAlice_normSqE_ne_top K r φ hφ)
  | bob K F' _ ih =>
    choose G hG hGeq using ih
    refine ⟨fun k ψ => ∑' r, G r k (onBob (liftRightInst K) r ψ),
      ProtocolCont.bob (liftRightInst K) G hG, ?_⟩
    intro k hk0 ψ φ hψ hφ
    refine tsum_congr fun r => ?_
    rw [onBob_liftRight_tensor]
    exact hGeq r k hk0 ψ (onBob K r φ) hψ (onBob_normSqE_ne_top K r φ hφ)
  | @transmit n' F' _ ih =>
    obtain ⟨G, hG, hGeq⟩ := ih
    let Gstep := fun k ψ =>
      aliceEquivCont t pairAssocEquiv
        (fun ψ₁ => ∑' z : ℕ × ℕ, bobEquivCont t pairAssocEquiv.symm (G k)
          (throughChannel t z.1 z.2 ψ₁)) ψ
    have hP : ProtocolCont t (n' + 1) Gstep := by
      have hbg : ProtocolCont t (0 + n') (fun k => bobEquivCont t pairAssocEquiv.symm (G k)) :=
        (protocolCont_bobEquiv t pairAssocEquiv.symm).comp hG
      rw [zero_add] at hbg
      have hbody := ProtocolCont.transmit (fun k ψ => bobEquivCont t pairAssocEquiv.symm (G k) ψ) hbg
      have h1 := (protocolCont_aliceEquiv t pairAssocEquiv).comp hbody
      rwa [zero_add] at h1
    refine ⟨Gstep, hP, ?_⟩
    intro k hk0 ψ φ hψ hφ
    have hG0 : G k (fun _ _ => 0) = 0 := hG.zero hk0
    have hbob0 : bobEquivCont t pairAssocEquiv.symm (G k) (fun _ _ => 0) = 0 :=
      (protocolCont_bobEquiv t pairAssocEquiv.symm).zero hG0
    have hsum0 : (∑' z : ℕ × ℕ, bobEquivCont t pairAssocEquiv.symm (G k)
        (throughChannel t z.1 z.2 (fun _ _ => 0))) = 0 := by
      have hz : ∀ z : ℕ × ℕ, throughChannel t z.1 z.2 (fun _ _ => 0) = fun _ _ => 0 := by
        intro z; ext a b; unfold throughChannel; simp
      simp [hz, hbob0]
    dsimp only [Gstep]
    rw [aliceEquivCont_apply hsum0]
    refine tsum_congr fun z => ?_
    rw [bobEquivCont_apply hG0]
    have hch : (fun a b => throughChannel t z.1 z.2
        (fun x y => tensorAmp ψ φ (pairAssocEquiv.symm x) y) a (pairAssocEquiv.symm.symm b)) =
        tensorAmp ψ (throughChannel t z.1 z.2 φ) := by
      have h := channel_liftRight_tensor t z.1 z.2 ψ φ
      ext a b
      have hab := congrFun (congrFun h a) b
      rw [onBob_instOfEquiv] at hab
      rw [← hab]
      congr 1; funext x y; exact (onAlice_instOfEquiv pairAssocEquiv _ x y).symm
    rw [hch]
    exact hGeq k hk0 ψ (throughChannel t z.1 z.2 φ) hψ
      (throughChannel_normSqE_ne_top ht0 z.1 z.2 hφ)

/-! ### 11. Bell basis on m qubits -/

abbrev P1 := Bool × Bool
abbrev Vec (m : ℕ) := Fin m → P1

def p1OfFin4 (e : Fin 4) : P1 := (e.val.testBit 1, e.val.testBit 0)

def bellAmp1 (p : P1) (qA qB : Bool) : ℂ :=
  if qB = xor qA p.1 then (if qA && p.2 then -1 else 1) / (Real.sqrt 2 : ℂ) else 0

def bellAmpM (m : ℕ) (e : Vec m) (qA qB : Fin (2 ^ m)) : ℂ :=
  ∏ j : Fin m, bellAmp1 (e j) (qA.val.testBit j.val) (qB.val.testBit j.val)

def bellSliceM (m : ℕ) (ψ : Amplitude) (e : Vec m) : Amplitude :=
  fun rA rB => ∑ qA : Fin (2 ^ m), ∑ qB : Fin (2 ^ m),
    star (bellAmpM m e qA qB) * ψ (rA * 2 ^ m + qA.val) (rB * 2 ^ m + qB.val)

def bellTest (m : ℕ) (w : Vec m → ℝ) (ψ : Amplitude) : ℝ :=
  ∑ e : Vec m, w e * normSq (bellSliceM m ψ e)

lemma bellAmp1_ortho (p₁ p₂ : P1) :
    ∑ qA : Bool, ∑ qB : Bool, star (bellAmp1 p₁ qA qB) * bellAmp1 p₂ qA qB =
      if p₁ = p₂ then 1 else 0 := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rcases p₁ with ⟨x₁, z₁⟩; rcases p₂ with ⟨x₂, z₂⟩
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    simp [bellAmp1, Fintype.sum_bool] <;> field_simp <;>
    try (rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)

lemma bellAmp1_complete (qA₁ qB₁ qA₂ qB₂ : Bool) :
    ∑ p : P1, bellAmp1 p qA₁ qB₁ * star (bellAmp1 p qA₂ qB₂) =
      if qA₁ = qA₂ ∧ qB₁ = qB₂ then 1 else 0 := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  cases qA₁ <;> cases qB₁ <;> cases qA₂ <;> cases qB₂ <;>
    simp [bellAmp1, Fintype.sum_prod_type, Fintype.sum_bool] <;> field_simp <;>
    try (rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)

lemma fin_eq_of_testBit {m : ℕ} {a b : Fin (2 ^ m)}
    (h : ∀ j : Fin m, a.val.testBit j.val = b.val.testBit j.val) : a = b := by
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < m
  · exact h ⟨j, hj⟩
  · rw [Nat.testBit_lt_two_pow (a.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (b.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]

lemma bitsSum_lt : ∀ (m : ℕ) (f : Fin m → Bool),
    (∑ j : Fin m, if f j then 2 ^ j.val else 0) < 2 ^ m := by
  intro m; induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro f
    rw [Fin.sum_univ_castSucc, pow_succ]
    have h1 := ih (fun j => f j.castSucc)
    change (∑ j : Fin m, if f j.castSucc then 2 ^ j.val else 0) +
      (if f (Fin.last m) then 2 ^ m else 0) < 2 ^ m * 2
    cases f (Fin.last m) <;> simp <;> omega

lemma bitsSum_testBit : ∀ (m : ℕ) (f : Fin m → Bool) (j : Fin m),
    (∑ i : Fin m, if f i then 2 ^ i.val else 0).testBit j.val = f j := by
  intro m; induction m with
  | zero => intro _ j; exact j.elim0
  | succ m ih =>
    intro f j
    rw [Fin.sum_univ_castSucc]
    set s := ∑ i : Fin m, if f i.castSucc then 2 ^ i.val else 0
    have hs : s < 2 ^ m := bitsSum_lt m (fun i => f i.castSucc)
    change (s + if f (Fin.last m) then 2 ^ m else 0).testBit j.val = f j
    by_cases hj : j.val < m
    · have hj_eq : j = (⟨j.val, hj⟩ : Fin m).castSucc := Fin.ext rfl
      rw [hj_eq]
      cases hlast : f (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact ih _ ⟨j.val, hj⟩
      · simp only [↓reduceIte]
        rw [Fin.val_castSucc, testBit_add_two_pow_of_lt hj]
        exact ih _ ⟨j.val, hj⟩
    · have hjm : j.val = m := by omega
      have hjeq : j = Fin.last m := Fin.ext hjm
      rw [hjeq, Fin.val_last]
      cases hlast : f (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.testBit_lt_two_pow hs
      · simp only [↓reduceIte]
        exact testBit_two_pow_add_of_lt hs

def bitsEquivFinPow (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  Equiv.ofBijective
    (fun f => ⟨∑ j : Fin m, if f j then 2 ^ j.val else 0, bitsSum_lt m f⟩)
    (by
      have hinj : Function.Injective (fun f : Fin m → Bool =>
          (⟨∑ j : Fin m, if f j then 2 ^ j.val else 0, bitsSum_lt m f⟩ : Fin (2 ^ m))) := by
        intro f g h
        funext j
        have := congrArg (fun x : Fin (2 ^ m) => x.val.testBit j.val) h
        simpa [bitsSum_testBit] using this
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩)

lemma bitsEquivFinPow_testBit (m : ℕ) (f : Fin m → Bool) (j : Fin m) :
    (bitsEquivFinPow m f).val.testBit j.val = f j :=
  bitsSum_testBit m f j

lemma bellAmpM_zero (m : ℕ) (qA qB : Fin (2 ^ m)) :
    bellAmpM m (fun _ => (false, false)) qA qB =
      if qA = qB then (1 / (Real.sqrt 2 : ℂ)) ^ m else 0 := by
  unfold bellAmpM bellAmp1
  by_cases h : qA = qB
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ j : Fin m, qA.val.testBit j.val ≠ qB.val.testBit j.val := by
      by_contra hall; push Not at hall; exact h (fin_eq_of_testBit hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.symm])

lemma bellAmpM_ortho (m : ℕ) (e₁ e₂ : Vec m) :
    ∑ qA : Fin (2 ^ m), ∑ qB : Fin (2 ^ m),
      star (bellAmpM m e₁ qA qB) * bellAmpM m e₂ qA qB =
      if e₁ = e₂ then 1 else 0 := by
  let e := bitsEquivFinPow m
  calc ∑ qA : Fin (2 ^ m), ∑ qB : Fin (2 ^ m),
          star (bellAmpM m e₁ qA qB) * bellAmpM m e₂ qA qB
      = ∑ bA : Fin m → Bool, ∑ bB : Fin m → Bool,
          ∏ j : Fin m, (star (bellAmp1 (e₁ j) (bA j) (bB j)) * bellAmp1 (e₂ j) (bA j) (bB j)) := by
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun bA _ => ?_
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun bB _ => ?_
          unfold bellAmpM
          rw [star_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          simp only [e, bitsEquivFinPow_testBit]
    _ = ∏ j : Fin m, ∑ p : Bool × Bool,
          star (bellAmp1 (e₁ j) p.1 p.2) * bellAmp1 (e₂ j) p.1 p.2 := by
          rw [Fintype.prod_sum]
          have hsum := (Fintype.sum_prod_type (fun p : (Fin m → Bool) × (Fin m → Bool) =>
            ∏ j : Fin m, (star (bellAmp1 (e₁ j) (p.1 j) (p.2 j)) *
              bellAmp1 (e₂ j) (p.1 j) (p.2 j)))).symm
          rw [hsum]
          let piProd : (Fin m → Bool) × (Fin m → Bool) ≃ (Fin m → Bool × Bool) :=
            { toFun := fun p j => (p.1 j, p.2 j)
              invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Fintype.sum_equiv piProd _ _ fun _ => rfl
    _ = ∏ j : Fin m, (if e₁ j = e₂ j then (1 : ℂ) else 0) :=
          Finset.prod_congr rfl fun j _ => by rw [Fintype.sum_prod_type, bellAmp1_ortho]
    _ = if e₁ = e₂ then 1 else 0 := by
          by_cases h : e₁ = e₂
          · subst h; simp
          · simp only [h, ↓reduceIte]
            have : ∃ j, e₁ j ≠ e₂ j := by
              by_contra hall; push Not at hall; exact h (funext hall)
            obtain ⟨j, hj⟩ := this
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma bellAmpM_complete (m : ℕ) (qA₁ qB₁ qA₂ qB₂ : Fin (2 ^ m)) :
    ∑ e : Vec m, bellAmpM m e qA₁ qB₁ * star (bellAmpM m e qA₂ qB₂) =
      if qA₁ = qA₂ ∧ qB₁ = qB₂ then 1 else 0 := by
  calc ∑ e : Vec m, bellAmpM m e qA₁ qB₁ * star (bellAmpM m e qA₂ qB₂)
      = ∏ j : Fin m, ∑ p : P1,
          bellAmp1 p (qA₁.val.testBit j.val) (qB₁.val.testBit j.val) *
            star (bellAmp1 p (qA₂.val.testBit j.val) (qB₂.val.testBit j.val)) := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          unfold bellAmpM; rw [star_prod, ← Finset.prod_mul_distrib]
    _ = ∏ j : Fin m, (if qA₁.val.testBit j.val = qA₂.val.testBit j.val ∧
          qB₁.val.testBit j.val = qB₂.val.testBit j.val then (1 : ℂ) else 0) :=
          Finset.prod_congr rfl fun j _ => bellAmp1_complete _ _ _ _
    _ = if qA₁ = qA₂ ∧ qB₁ = qB₂ then 1 else 0 := by
          by_cases h : qA₁ = qA₂ ∧ qB₁ = qB₂
          · rcases h with ⟨rfl, rfl⟩; simp
          · simp only [h, ↓reduceIte]
            have hex : ∃ j : Fin m, ¬ (qA₁.val.testBit j.val = qA₂.val.testBit j.val ∧
                qB₁.val.testBit j.val = qB₂.val.testBit j.val) := by
              by_contra hall; push Not at hall
              exact h ⟨fin_eq_of_testBit fun j => (hall j).1,
                       fin_eq_of_testBit fun j => (hall j).2⟩
            obtain ⟨j, hj⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma bellSliceM_sum_pointwise (m : ℕ) (ψ : Amplitude) (rA rB : ℕ) :
    ∑ e : Vec m, ‖bellSliceM m ψ e rA rB‖ ^ 2 =
      ∑ qA : Fin (2 ^ m), ∑ qB : Fin (2 ^ m), ‖ψ (rA * 2 ^ m + qA.val) (rB * 2 ^ m + qB.val)‖ ^ 2 := by
  have hre : ∀ c : ℂ, (‖c‖ ^ 2 : ℝ) = (star c * c).re := fun c => by
    have hc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by simpa using Complex.conj_mul' c
    rw [hc, Complex.ofReal_re]
  have hcomplex : ∑ e : Vec m, star (bellSliceM m ψ e rA rB) * bellSliceM m ψ e rA rB =
      ∑ qA : Fin (2 ^ m), ∑ qB : Fin (2 ^ m),
        star (ψ (rA * 2 ^ m + qA.val) (rB * 2 ^ m + qB.val)) *
          ψ (rA * 2 ^ m + qA.val) (rB * 2 ^ m + qB.val) := by
    unfold bellSliceM
    simp_rw [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qA₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qB₁ _ => ?_
    calc ∑ e : Vec m, ∑ qA₂ : Fin (2 ^ m), ∑ qB₂ : Fin (2 ^ m), _
        = ∑ qA₂ : Fin (2 ^ m), ∑ e : Vec m, ∑ qB₂ : Fin (2 ^ m), _ := Finset.sum_comm
      _ = ∑ qA₂ : Fin (2 ^ m), ∑ qB₂ : Fin (2 ^ m), ∑ e : Vec m, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          have hfac : ∀ qA₂ qB₂ : Fin (2 ^ m),
              (∑ e : Vec m,
                (star (ψ (rA * 2 ^ m + qA₁.val) (rB * 2 ^ m + qB₁.val)) * bellAmpM m e qA₁ qB₁) *
                (star (bellAmpM m e qA₂ qB₂) * ψ (rA * 2 ^ m + qA₂.val) (rB * 2 ^ m + qB₂.val))) =
              (∑ e : Vec m, bellAmpM m e qA₁ qB₁ * star (bellAmpM m e qA₂ qB₂)) *
                (star (ψ (rA * 2 ^ m + qA₁.val) (rB * 2 ^ m + qB₁.val)) *
                  ψ (rA * 2 ^ m + qA₂.val) (rB * 2 ^ m + qB₂.val)) := by
            intro qA₂ qB₂; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [hfac, bellAmpM_complete]
          rw [Finset.sum_eq_single qA₁]
          · rw [Finset.sum_eq_single qB₁]
            · simp
            · intro qB₂ _ h; simp [h.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro qA₂ _ h; exact Finset.sum_eq_zero fun qB₂ _ => by simp [h.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
  have hre_eq := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, ← hre] at hre_eq
  exact hre_eq

def qrEquiv (m : ℕ) : (ℕ × ℕ) × (Fin (2 ^ m) × Fin (2 ^ m)) ≃ ℕ × ℕ where
  toFun p := (p.1.1 * 2 ^ m + p.2.1.val, p.1.2 * 2 ^ m + p.2.2.val)
  invFun z := ((z.1 / 2 ^ m, z.2 / 2 ^ m),
    (⟨z.1 % 2 ^ m, Nat.mod_lt _ (by positivity)⟩, ⟨z.2 % 2 ^ m, Nat.mod_lt _ (by positivity)⟩))
  left_inv p := by
    have hpos : 0 < 2 ^ m := by positivity
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · dsimp only; rw [mul_comm p.1.1 (2 ^ m), Nat.mul_add_div hpos, Nat.div_eq_of_lt p.2.1.isLt, add_zero]
    · dsimp only; rw [mul_comm p.1.2 (2 ^ m), Nat.mul_add_div hpos, Nat.div_eq_of_lt p.2.2.isLt, add_zero]
    · dsimp only; rw [mul_comm p.1.1 (2 ^ m), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt p.2.1.isLt]
    · dsimp only; rw [mul_comm p.1.2 (2 ^ m), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt p.2.2.isLt]
  right_inv z := by
    refine Prod.ext ?_ ?_ <;> (dsimp only; rw [mul_comm, Nat.div_add_mod])

lemma bellSliceM_sum_normSqE (m : ℕ) (ψ : Amplitude) :
    ∑ e : Vec m, normSqE (bellSliceM m ψ e) = normSqE ψ := by
  calc ∑ e : Vec m, normSqE (bellSliceM m ψ e)
      = ∑' z : ℕ × ℕ, ∑ e : Vec m, ‖bellSliceM m ψ e z.1 z.2‖ₑ ^ 2 := by
          unfold normSqE
          exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ = ∑' z : ℕ × ℕ, ∑ qA : Fin (2 ^ m), ∑ qB : Fin (2 ^ m),
          ‖ψ (z.1 * 2 ^ m + qA.val) (z.2 * 2 ^ m + qB.val)‖ₑ ^ 2 := by
          refine tsum_congr fun z => ?_
          simp_rw [enorm_sq_eq_ofReal]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
            bellSliceM_sum_pointwise m ψ z.1 z.2,
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact Finset.sum_congr rfl fun _ _ =>
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)
    _ = ∑' p : (ℕ × ℕ) × (Fin (2 ^ m) × Fin (2 ^ m)),
          ‖ψ (p.1.1 * 2 ^ m + p.2.1.val) (p.1.2 * 2 ^ m + p.2.2.val)‖ₑ ^ 2 := by
          rw [ENNReal.tsum_prod' (f := fun p : (ℕ × ℕ) × (Fin (2 ^ m) × Fin (2 ^ m)) =>
            ‖ψ (p.1.1 * 2 ^ m + p.2.1.val) (p.1.2 * 2 ^ m + p.2.2.val)‖ₑ ^ 2)]
          refine tsum_congr fun _ => ?_
          rw [tsum_fintype, Fintype.sum_prod_type]
    _ = normSqE ψ := (qrEquiv m).tsum_eq (fun z : ℕ × ℕ => ‖ψ z.1 z.2‖ₑ ^ 2)

lemma bellSliceM_normSqE_le (m : ℕ) (ψ : Amplitude) (e : Vec m) :
    normSqE (bellSliceM m ψ e) ≤ normSqE ψ := by
  rw [← bellSliceM_sum_normSqE m ψ]
  exact Finset.single_le_sum (f := fun e' => normSqE (bellSliceM m ψ e'))
    (fun _ _ => bot_le) (Finset.mem_univ e)

lemma bellSliceM_normSqE_ne_top (m : ℕ) {ψ : Amplitude} (hψ : normSqE ψ ≠ ⊤) (e : Vec m) :
    normSqE (bellSliceM m ψ e) ≠ ⊤ :=
  ((bellSliceM_normSqE_le m ψ e).trans_lt hψ.lt_top).ne

lemma bellSliceM_sum_normSq (m : ℕ) {ψ : Amplitude} (hψ : normSqE ψ ≠ ⊤) :
    ∑ e : Vec m, normSq (bellSliceM m ψ e) = normSq ψ := by
  have heq : ENNReal.ofReal (∑ e : Vec m, normSq (bellSliceM m ψ e)) = ENNReal.ofReal (normSq ψ) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => normSq_nonneg _)]
    calc ∑ e : Vec m, ENNReal.ofReal (normSq (bellSliceM m ψ e))
        = ∑ e : Vec m, normSqE (bellSliceM m ψ e) :=
            Finset.sum_congr rfl fun e _ => (normSqE_eq_ofReal _ (bellSliceM_normSqE_ne_top m hψ e)).symm
      _ = normSqE ψ := bellSliceM_sum_normSqE m ψ
      _ = ENNReal.ofReal (normSq ψ) := normSqE_eq_ofReal ψ hψ
  exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun _ _ => normSq_nonneg _)
    (normSq_nonneg ψ)).mp heq

lemma bellSliceM_zero_normSq (m : ℕ) (ψ : Amplitude) (hψ : normSqE ψ ≠ ⊤) :
    normSq (bellSliceM m ψ (fun _ => (false, false))) = bellOverlap (2 ^ m) ψ := by
  have hslice : ∀ rA rB, bellSliceM m ψ (fun _ => (false, false)) rA rB =
      (1 / (Real.sqrt 2 : ℂ)) ^ m * ∑ q : Fin (2 ^ m), ψ (rA * 2 ^ m + q.val) (rB * 2 ^ m + q.val) := by
    intro rA rB; unfold bellSliceM; simp_rw [bellAmpM_zero]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun qA _ => ?_
    rw [Finset.sum_eq_single qA]
    · simp
    · intro qB _ hq; simp [hq.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hnorm_c : ‖(1 / (Real.sqrt 2 : ℂ)) ^ m‖ ^ 2 = 1 / ((2 ^ m : ℕ) : ℝ) := by
    rw [norm_pow, one_div, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, inv_pow, ← pow_mul, mul_comm m 2,
      pow_mul, Real.sq_sqrt (by norm_num)]
    simp [one_div]
  rw [normSq_eq_tsum _ (bellSliceM_normSqE_ne_top m hψ _)]
  unfold bellOverlap
  refine tsum_congr fun z => ?_
  rw [hslice z.1 z.2, norm_mul, mul_pow, hnorm_c,
    Fin.sum_univ_eq_sum_range (fun i => ψ (z.1 * 2 ^ m + i) (z.2 * 2 ^ m + i))]; ring

lemma bellSliceM_reconstruct (m : ℕ) (ψ : Amplitude) (rA rB : ℕ) (qA qB : Fin (2 ^ m)) :
    ∑ e : Vec m, bellAmpM m e qA qB * bellSliceM m ψ e rA rB =
      ψ (rA * 2 ^ m + qA.val) (rB * 2 ^ m + qB.val) := by
  unfold bellSliceM
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have h1 : ∑ qA' : Fin (2 ^ m), ∑ e : Vec m, ∑ qB' : Fin (2 ^ m),
      bellAmpM m e qA qB * star (bellAmpM m e qA' qB') * ψ (rA * 2 ^ m + qA'.val) (rB * 2 ^ m + qB'.val) =
      ∑ qA' : Fin (2 ^ m), ∑ qB' : Fin (2 ^ m),
        (∑ e : Vec m, bellAmpM m e qA qB * star (bellAmpM m e qA' qB')) *
          ψ (rA * 2 ^ m + qA'.val) (rB * 2 ^ m + qB'.val) := by
    refine Finset.sum_congr rfl fun qA' _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun qB' _ => (Finset.sum_mul _ _ _).symm
  rw [h1]; simp_rw [bellAmpM_complete]
  rw [Finset.sum_eq_single qA]
  · rw [Finset.sum_eq_single qB]
    · simp
    · intro qB' _ h; simp [h.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro qA' _ h; exact Finset.sum_eq_zero fun qB' _ => by simp [h.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma bellSliceM_zero_amp (m : ℕ) (e : Vec m) :
    bellSliceM m (fun _ _ => 0) e = fun _ _ => 0 := by
  ext rA rB; simp [bellSliceM]

lemma bellTest_nonneg (m : ℕ) {w : Vec m → ℝ} (hw : ∀ e, 0 ≤ w e) (ψ : Amplitude) :
    0 ≤ bellTest m w ψ :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (normSq_nonneg _)

lemma bellTest_le_normSq (m : ℕ) {w : Vec m → ℝ} (hw1 : ∀ e, w e ≤ 1)
    {ψ : Amplitude} (hψ : normSqE ψ ≠ ⊤) :
    bellTest m w ψ ≤ normSq ψ := by
  calc bellTest m w ψ
      ≤ ∑ e : Vec m, 1 * normSq (bellSliceM m ψ e) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hw1 e) (normSq_nonneg _)
    _ = ∑ e : Vec m, normSq (bellSliceM m ψ e) := by simp
    _ = normSq ψ := bellSliceM_sum_normSq m hψ

lemma bellTest_zero_amp (m : ℕ) (w : Vec m → ℝ) :
    bellTest m w (fun _ _ => 0) = 0 := by
  simp [bellTest, bellSliceM_zero_amp, normSq, normSqE_zero]

lemma bellTest_smul (m : ℕ) (w : Vec m → ℝ) (c : ℂ) (ψ : Amplitude) :
    bellTest m w (fun a b => c * ψ a b) = ‖c‖ ^ 2 * bellTest m w ψ := by
  unfold bellTest; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hs : bellSliceM m (fun a b => c * ψ a b) e = fun rA rB => c * bellSliceM m ψ e rA rB := by
    ext rA rB; unfold bellSliceM; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hs, normSq_smul]; ring

/-! ### 12. Combining m qubits + 1 new qubit and the m-copy theorem -/

def combineQREquiv (m : ℕ) : ℕ ≃ ℕ where
  toFun n :=
    let x := Nat.unpair n
    let r1 := x.1 / 2 ^ m
    let q1 := x.1 % 2 ^ m
    let r2 := x.2 / 2
    let q2 := x.2 % 2
    Nat.pair r1 r2 * 2 ^ (m + 1) + (q1 + q2 * 2 ^ m)
  invFun n :=
    let r := n / 2 ^ (m + 1)
    let q := n % 2 ^ (m + 1)
    let r1 := (Nat.unpair r).1
    let r2 := (Nat.unpair r).2
    let q1 := q % 2 ^ m
    let q2 := q / 2 ^ m
    Nat.pair (r1 * 2 ^ m + q1) (r2 * 2 + q2)
  left_inv n := by
    have hm : 0 < 2 ^ m := by positivity
    have hq1 : (Nat.unpair n).1 % 2 ^ m < 2 ^ m := Nat.mod_lt _ hm
    have hq2 : (Nat.unpair n).2 % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hqlt : (Nat.unpair n).1 % 2 ^ m + (Nat.unpair n).2 % 2 * 2 ^ m < 2 ^ (m + 1) := by
      rw [pow_succ]; nlinarith
    have hm1 : 0 < 2 ^ (m + 1) := by positivity
    dsimp only
    rw [mul_comm (Nat.pair _ _) (2 ^ (m + 1)), Nat.mul_add_div hm1, Nat.div_eq_of_lt hqlt, add_zero,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hqlt,
      Nat.unpair_pair,
      Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hq1, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq1]
    have h1 : (Nat.unpair n).1 / 2 ^ m * 2 ^ m + (Nat.unpair n).1 % 2 ^ m = (Nat.unpair n).1 := by
      rw [mul_comm, Nat.div_add_mod]
    have h2 : (Nat.unpair n).2 / 2 * 2 + (Nat.unpair n).2 % 2 = (Nat.unpair n).2 := by
      rw [mul_comm, Nat.div_add_mod]
    rw [h1, h2, Nat.pair_unpair]
  right_inv n := by
    have hm : 0 < 2 ^ m := by positivity
    have hm1 : 0 < 2 ^ (m + 1) := by positivity
    have hq1 : (n % 2 ^ (m + 1)) % 2 ^ m < 2 ^ m := Nat.mod_lt _ hm
    have hq2 : (n % 2 ^ (m + 1)) / 2 ^ m < 2 := by
      have hml : n % 2 ^ (m + 1) < 2 ^ m * 2 := by
        have hlt := Nat.mod_lt n hm1; rwa [pow_succ] at hlt
      exact (Nat.div_lt_iff_lt_mul hm).mpr (by linarith)
    dsimp only
    rw [Nat.unpair_pair,
      mul_comm _ (2 ^ m), Nat.mul_add_div hm, Nat.div_eq_of_lt hq1, add_zero,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hq1,
      mul_comm _ 2, Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt hq2, add_zero,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hq2, Nat.pair_unpair]
    have hq : n % 2 ^ (m + 1) % 2 ^ m + n % 2 ^ (m + 1) / 2 ^ m * 2 ^ m = n % 2 ^ (m + 1) := by
      have hdm := Nat.div_add_mod (n % 2 ^ (m + 1)) (2 ^ m)
      rw [mul_comm (2 ^ m)] at hdm; omega
    rw [hq, mul_comm, Nat.div_add_mod]

lemma bellSliceM_combine_tensor (m : ℕ) (ψ φ : Amplitude) (e : Vec (m + 1)) :
    bellSliceM (m + 1) (fun a b => tensorAmp ψ φ ((combineQREquiv m).symm a) ((combineQREquiv m).symm b)) e =
      tensorAmp (bellSliceM m ψ (fun j => e j.castSucc))
                (bellSliceM 1 φ (fun _ => e (Fin.last m))) := by
  ext rA rB
  have hm : 0 < 2 ^ m := by positivity
  have hm1 : 0 < 2 ^ (m + 1) := by positivity
  let splitQ : Fin (2 ^ m) × Fin 2 ≃ Fin (2 ^ (m + 1)) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * 2 ^ m, by
        have := p.1.isLt; have := p.2.isLt; rw [pow_succ]; nlinarith⟩
      invFun := fun q => (⟨q.val % 2 ^ m, Nat.mod_lt _ hm⟩,
        ⟨q.val / 2 ^ m, (Nat.div_lt_iff_lt_mul hm).mpr (by
          have hql : q.val < 2 ^ (m + 1) := q.isLt
          calc q.val < 2 ^ (m + 1) := hql
            _ = 2 * 2 ^ m := pow_succ' 2 m)⟩)
      left_inv := fun p => by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
        · rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt p.1.isLt, zero_add]
      right_inv := fun q => by
        apply Fin.ext; dsimp only; have := Nat.div_add_mod q.val (2 ^ m); linarith }
  have hbit_lt : ∀ (p : Fin (2 ^ m) × Fin 2) (j : Fin m),
      (splitQ p).val.testBit j.val = p.1.val.testBit j.val := by
    intro p j
    change (p.1.val + p.2.val * 2 ^ m).testBit j.val = p.1.val.testBit j.val
    rcases p.2 with ⟨b, hb⟩
    interval_cases b
    · simp
    · simpa using testBit_add_two_pow_of_lt j.isLt p.1.val
  have hbit_last : ∀ (p : Fin (2 ^ m) × Fin 2),
      (splitQ p).val.testBit m = p.2.val.testBit 0 := by
    intro p
    change (p.1.val + p.2.val * 2 ^ m).testBit m = p.2.val.testBit 0
    rcases p.2 with ⟨b, hb⟩
    interval_cases b
    · simp [Nat.testBit_lt_two_pow p.1.isLt]
    · simp only [one_mul]; exact testBit_two_pow_add_of_lt p.1.isLt
  have hamp : ∀ (pA pB : Fin (2 ^ m) × Fin 2),
      bellAmpM (m + 1) e (splitQ pA) (splitQ pB) =
        bellAmpM m (fun j => e j.castSucc) pA.1 pB.1 *
        bellAmpM 1 (fun _ => e (Fin.last m)) pA.2 pB.2 := by
    intro pA pB
    unfold bellAmpM
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_one]
    simp only [Fin.coe_castSucc, Fin.val_last, hbit_lt, hbit_last, Fin.val_zero]
  have harg : ∀ (r : ℕ) (p : Fin (2 ^ m) × Fin 2),
      (combineQREquiv m).symm (r * 2 ^ (m + 1) + (splitQ p).val) =
        Nat.pair ((Nat.unpair r).1 * 2 ^ m + p.1.val) ((Nat.unpair r).2 * 2 + p.2.val) := by
    intro r p
    have hlt := (splitQ p).isLt
    change Nat.pair ((Nat.unpair ((r * 2 ^ (m + 1) + (splitQ p).val) / 2 ^ (m + 1))).1 * 2 ^ m +
        ((r * 2 ^ (m + 1) + (splitQ p).val) % 2 ^ (m + 1)) % 2 ^ m)
      ((Nat.unpair ((r * 2 ^ (m + 1) + (splitQ p).val) / 2 ^ (m + 1))).2 * 2 +
        ((r * 2 ^ (m + 1) + (splitQ p).val) % 2 ^ (m + 1)) / 2 ^ m) = _
    rw [mul_comm r (2 ^ (m + 1)), Nat.mul_add_div hm1, Nat.div_eq_of_lt hlt, add_zero,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
    change Nat.pair ((Nat.unpair r).1 * 2 ^ m + (p.1.val + p.2.val * 2 ^ m) % 2 ^ m)
        ((Nat.unpair r).2 * 2 + (p.1.val + p.2.val * 2 ^ m) / 2 ^ m) = _
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt,
      Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt p.1.isLt, zero_add]
  unfold bellSliceM tensorAmp
  rw [← splitQ.sum_comp]
  simp_rw [← splitQ.sum_comp, hamp, harg, Nat.unpair_pair, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, pow_one]
  calc ∑ qA1 : Fin (2 ^ m), ∑ qA2 : Fin 2, ∑ qB1 : Fin (2 ^ m), ∑ qB2 : Fin 2, _
      = ∑ qA1 : Fin (2 ^ m), ∑ qB1 : Fin (2 ^ m), ∑ qA2 : Fin 2, ∑ qB2 : Fin 2, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ qA1 : Fin (2 ^ m), ∑ qB1 : Fin (2 ^ m), ∑ qA2 : Fin 2, ∑ qB2 : Fin 2,
          (star (bellAmpM m (fun j => e j.castSucc) qA1 qB1) *
            ψ ((Nat.unpair rA).1 * 2 ^ m + qA1.val) ((Nat.unpair rB).1 * 2 ^ m + qB1.val)) *
          (star (bellAmpM 1 (fun _ => e (Fin.last m)) qA2 qB2) *
            φ ((Nat.unpair rA).2 * 2 + qA2.val) ((Nat.unpair rB).2 * 2 + qB2.val)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rfl

lemma bellDist_m_copies {t : ℝ} (ht0 : 0 < t) {n : ℕ}
    {F1 : (Amplitude → ℝ) → Amplitude → ℝ} (hF1 : ProtocolCont t n F1) :
    let p : P1 → ℝ := fun e => F1 (fun φ => normSq (bellSliceM 1 φ (fun _ => e))) initial
    (∀ e, 0 ≤ p e) ∧
    (∑ e : P1, p e = 1) ∧
    (∀ m : ℕ, ∃ Fm, ProtocolCont t (m * n) Fm ∧
      ∀ (w : Vec m → ℝ), (∀ e, 0 ≤ w e) → (∀ e, w e ≤ 1) →
        Fm (bellTest m w) initial = ∑ e : Vec m, w e * ∏ j : Fin m, p (e j)) := by
  let p : P1 → ℝ := fun e => F1 (fun φ => normSq (bellSliceM 1 φ (fun _ => e))) initial
  have hp_nn : ∀ e, 0 ≤ p e := fun e => hF1.nonneg (fun _ => normSq_nonneg _) initial
  have hp_sum : ∑ e : P1, p e = 1 := by
    have hlin := hF1.linear_finset ht0 Finset.univ (fun _ : P1 => (1 : ℝ)) (fun _ _ => by norm_num)
      (fun e φ => normSq (bellSliceM 1 φ (fun _ => e)))
      (fun _ _ _ => normSq_nonneg _)
      (fun e _ φ hφ => ENNReal.toReal_mono hφ (bellSliceM_normSqE_le 1 φ (fun _ => e)))
      initial normSqE_initial_ne_top
    have heq_f : ∀ φ, normSqE φ ≠ ⊤ →
        (∑ e : P1, (1 : ℝ) * normSq (bellSliceM 1 φ (fun _ => e))) = normSq φ := by
      intro φ hφ
      simp_rw [one_mul]
      rw [← bellSliceM_sum_normSq 1 hφ]
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) P1).symm _ _ fun _ => rfl
    rw [hF1.congr_on_valid ht0 heq_f initial normSqE_initial_ne_top,
      hF1.normSq_eq ht0 initial normSqE_initial_ne_top, normSq_initial] at hlin
    simpa [one_mul] using hlin.symm
  refine ⟨hp_nn, hp_sum, fun m => ?_⟩
  induction m with
  | zero =>
    refine ⟨fun k ψ => k ψ, by simpa using ProtocolCont.finish, fun w _ _ => ?_⟩
    unfold bellTest
    have hU : ∀ e : Vec 0, e = (fun j : Fin 0 => j.elim0) := fun e => funext fun j => j.elim0
    have hsum := bellSliceM_sum_normSq 0 normSqE_initial_ne_top
    rw [normSq_initial] at hsum
    have hs1 : ∑ e : Vec 0, normSq (bellSliceM 0 initial e) =
        normSq (bellSliceM 0 initial (fun j : Fin 0 => j.elim0)) := by
      rw [Finset.sum_eq_single (fun j : Fin 0 => j.elim0)]
      · intro e _ h; exact (h (hU e)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hval1 : normSq (bellSliceM 0 initial (fun j : Fin 0 => j.elim0)) = 1 := hs1.symm.trans hsum
    dsimp only
    rw [Finset.sum_eq_single (fun j : Fin 0 => j.elim0)]
    · rw [hval1, mul_one]
      symm
      rw [Finset.sum_eq_single (fun j : Fin 0 => j.elim0)]
      · rw [Fin.prod_univ_zero, mul_one]
      · intro e _ h; exact (h (hU e)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro e _ h; exact (h (hU e)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ m ih =>
    obtain ⟨Fm, hFm, hFm_eq⟩ := ih
    obtain ⟨G1, hG1, hG1_eq⟩ := protocolCont_liftRight ht0 hF1
    let comb : (Amplitude → ℝ) → Amplitude → ℝ := fun k ψ =>
      aliceEquivCont t (combineQREquiv m) (bobEquivCont t (combineQREquiv m) k) ψ
    have hcomb : ProtocolCont t 0 comb :=
      (protocolCont_aliceEquiv t _).comp (protocolCont_bobEquiv t _)
    let step : (Amplitude → ℝ) → Amplitude → ℝ :=
      fun k => tensorInitCont t (G1 (comb k))
    have hstep : ProtocolCont t n step := by
      have := (protocolCont_tensorInit t).comp (hG1.comp hcomb)
      simpa using this
    refine ⟨fun k => Fm (step k), ?_, ?_⟩
    · have := hFm.comp hstep
      rwa [show m * n + n = (m + 1) * n by ring] at this
    · intro w hw0 hw1
      let w' : Vec m → ℝ := fun e' => ∑ e0 : P1, w (Fin.snoc e' e0) * p e0
      have hw'0 : ∀ e', 0 ≤ w' e' := fun e' =>
        Finset.sum_nonneg fun e0 _ => mul_nonneg (hw0 _) (hp_nn e0)
      have hw'1 : ∀ e', w' e' ≤ 1 := fun e' => by
        calc w' e' ≤ ∑ e0 : P1, 1 * p e0 :=
              Finset.sum_le_sum fun e0 _ => mul_le_mul_of_nonneg_right (hw1 _) (hp_nn e0)
          _ = 1 := by simp [hp_sum]
      have hstep_eq : ∀ ψ, normSqE ψ ≠ ⊤ →
          step (bellTest (m + 1) w) ψ = bellTest m w' ψ := by
        intro ψ hψ
        have hbt0 : bellTest (m + 1) w (fun _ _ => 0) = 0 := bellTest_zero_amp _ _
        have hcomb0 : comb (bellTest (m + 1) w) (fun _ _ => 0) = 0 := hcomb.zero hbt0
        have hG0 : G1 (comb (bellTest (m + 1) w)) (fun _ _ => 0) = 0 := hG1.zero hcomb0
        dsimp only [step]
        rw [tensorInitCont_apply hG0,
          hG1_eq _ hcomb0 ψ initial hψ normSqE_initial_ne_top]
        have hinner_eq : ∀ φ, normSqE φ ≠ ⊤ →
            comb (bellTest (m + 1) w) (tensorAmp ψ φ) =
            ∑ e' : Vec m, ∑ e0 : P1,
              (w (Fin.snoc e' e0) * normSq (bellSliceM m ψ e')) *
              normSq (bellSliceM 1 φ (fun _ => e0)) := by
          intro φ hφ
          dsimp only [comb]
          rw [aliceEquivCont_apply ((protocolCont_bobEquiv t _).zero hbt0),
            bobEquivCont_apply hbt0]
          unfold bellTest
          let snocEquiv : Vec m × P1 ≃ Vec (m + 1) :=
            { toFun := fun p => Fin.snoc p.1 p.2
              invFun := fun e => (fun j => e j.castSucc, e (Fin.last m))
              left_inv := fun ⟨e', e0⟩ =>
                Prod.ext (funext fun j => by simp [Fin.snoc_castSucc]) (by simp)
              right_inv := fun e => by
                funext j
                refine Fin.lastCases ?_ ?_ j
                · simp [Fin.snoc_last]
                · intro i; simp [Fin.snoc_castSucc] }
          rw [← snocEquiv.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun e0 _ => ?_
          change w (Fin.snoc e' e0) *
              normSq (bellSliceM (m + 1)
                (fun a b => tensorAmp ψ φ ((combineQREquiv m).symm a) ((combineQREquiv m).symm b))
                (Fin.snoc e' e0)) = _
          rw [bellSliceM_combine_tensor m ψ φ (Fin.snoc e' e0)]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, normSq_tensor]
          ring
        have hinner_eq' : ∀ φ, normSqE φ ≠ ⊤ →
            comb (bellTest (m + 1) w) (tensorAmp ψ φ) =
            ∑ pair : Vec m × P1,
              (w (Fin.snoc pair.1 pair.2) * normSq (bellSliceM m ψ pair.1)) *
              normSq (bellSliceM 1 φ (fun _ => pair.2)) := by
          intro φ hφ
          rw [hinner_eq φ hφ, Fintype.sum_prod_type]
        rw [hF1.congr_on_valid ht0 hinner_eq' initial normSqE_initial_ne_top,
          hF1.linear_finset ht0 Finset.univ
            (fun pair : Vec m × P1 => w (Fin.snoc pair.1 pair.2) * normSq (bellSliceM m ψ pair.1))
            (fun pair _ => mul_nonneg (hw0 _) (normSq_nonneg _))
            (fun pair φ => normSq (bellSliceM 1 φ (fun _ => pair.2)))
            (fun _ _ _ => normSq_nonneg _)
            (fun pair _ φ hφ => ENNReal.toReal_mono hφ (bellSliceM_normSqE_le 1 φ _))
            initial normSqE_initial_ne_top,
          Fintype.sum_prod_type]
        unfold bellTest
        refine Finset.sum_congr rfl fun e' _ => ?_
        dsimp only [w']; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e0 _ => by dsimp only [p]; ring
      dsimp only
      rw [hFm.congr_on_valid ht0 hstep_eq initial normSqE_initial_ne_top,
        hFm_eq w' hw'0 hw'1]
      let snocEquiv : Vec m × P1 ≃ Vec (m + 1) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun e => (fun j => e j.castSucc, e (Fin.last m))
          left_inv := fun ⟨e', e0⟩ => by ext j <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
          right_inv := fun e => by
            funext j; refine Fin.lastCases (by simp [Fin.snoc_last]) (fun i => by simp [Fin.snoc_castSucc]) j }
      rw [← snocEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e' _ => ?_
      dsimp only [w']; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e0 _ => ?_
      simp only [snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      ring
end
end Part1

section Part2a
open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise
open Filter Finset
open scoped ENNReal BigOperators
noncomputable section

/-! ### 13. Pauli group, symplectic form, character, and Parseval -/

def xorP1 (a b : P1) : P1 := (xor a.1 b.1, xor a.2 b.2)

def xorVec {m : ℕ} (a b : Vec m) : Vec m := fun j => xorP1 (a j) (b j)

@[simp] lemma xorP1_self (a : P1) : xorP1 a a = (false, false) := by
  rcases a with ⟨x, z⟩; cases x <;> cases z <;> rfl

@[simp] lemma xorP1_zero_left (a : P1) : xorP1 (false, false) a = a := by
  rcases a with ⟨x, z⟩; cases x <;> cases z <;> rfl

@[simp] lemma xorP1_zero_right (a : P1) : xorP1 a (false, false) = a := by
  rcases a with ⟨x, z⟩; cases x <;> cases z <;> rfl

lemma xorP1_comm (a b : P1) : xorP1 a b = xorP1 b a := by
  rcases a with ⟨x1, z1⟩; rcases b with ⟨x2, z2⟩; cases x1 <;> cases z1 <;> cases x2 <;> cases z2 <;> rfl

lemma xorP1_assoc (a b c : P1) : xorP1 (xorP1 a b) c = xorP1 a (xorP1 b c) := by
  rcases a with ⟨x1, z1⟩; rcases b with ⟨x2, z2⟩; rcases c with ⟨x3, z3⟩
  cases x1 <;> cases z1 <;> cases x2 <;> cases z2 <;> cases x3 <;> cases z3 <;> rfl

lemma xorVec_self {m : ℕ} (a : Vec m) : xorVec a a = fun _ => (false, false) := by
  funext j; exact xorP1_self (a j)

lemma xorVec_eq_zero_iff {m : ℕ} (a b : Vec m) :
    xorVec a b = (fun _ => (false, false)) ↔ a = b := by
  constructor
  · intro h; funext j
    have hj := congrFun h j
    unfold xorVec at hj
    rcases ha : a j with ⟨x1, z1⟩; rcases hb : b j with ⟨x2, z2⟩
    rw [ha, hb] at hj
    cases x1 <;> cases z1 <;> cases x2 <;> cases z2 <;> simp [xorP1] at hj ⊢
  · rintro rfl; exact xorVec_self a

lemma xorVec_comm {m : ℕ} (a b : Vec m) : xorVec a b = xorVec b a := by
  funext j; exact xorP1_comm _ _

lemma xorVec_assoc {m : ℕ} (a b c : Vec m) : xorVec (xorVec a b) c = xorVec a (xorVec b c) := by
  funext j; exact xorP1_assoc _ _ _

lemma xorVec_cancel_left {m : ℕ} (a b : Vec m) : xorVec a (xorVec a b) = b := by
  rw [← xorVec_assoc, xorVec_self]; funext j; exact xorP1_zero_left _

def symp1Z (u e : P1) : ZMod 2 :=
  (u.1.toNat : ZMod 2) * (e.2.toNat : ZMod 2) + (u.2.toNat : ZMod 2) * (e.1.toNat : ZMod 2)

def sympZ {m : ℕ} (u e : Vec m) : ZMod 2 :=
  ∑ j : Fin m, symp1Z (u j) (e j)

def chi1 (u e : P1) : ℂ := (-1 : ℂ) ^ (symp1Z u e).val

def chi {m : ℕ} (u e : Vec m) : ℂ := (-1 : ℂ) ^ (sympZ u e).val

lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hv0 : ZMod.val (0 : ZMod 2) = 0 := by decide
  have hv1 : ZMod.val (1 : ZMod 2) = 1 := by decide
  have hv2 : ZMod.val (1 + 1 : ZMod 2) = 0 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [hv0, hv1, hv2]

lemma chi_eq_prod {m : ℕ} (u e : Vec m) : chi u e = ∏ j : Fin m, chi1 (u j) (e j) := by
  unfold chi chi1 sympZ
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, neg_one_pow_zmod2_add, Finset.prod_cons, ih]

lemma chi1_eq_ite (u e : P1) : chi1 u e = if xor (u.1 && e.2) (u.2 && e.1) then -1 else 1 := by
  rcases u with ⟨u1, u2⟩; rcases e with ⟨e1, e2⟩
  cases u1 <;> cases u2 <;> cases e1 <;> cases e2 <;>
    simp [chi1, symp1Z, show ZMod.val (0 : ZMod 2) = 0 by decide,
      show ZMod.val (1 : ZMod 2) = 1 by decide,
      show ZMod.val (1 + 1 : ZMod 2) = 0 by decide]

lemma symp1Z_xor_right (u e1 e2 : P1) :
    symp1Z u (xorP1 e1 e2) = symp1Z u e1 + symp1Z u e2 := by
  rcases u with ⟨u1, u2⟩; rcases e1 with ⟨x1, z1⟩; rcases e2 with ⟨x2, z2⟩
  cases u1 <;> cases u2 <;> cases x1 <;> cases z1 <;> cases x2 <;> cases z2 <;> decide

lemma sympZ_xor_right {m : ℕ} (u e1 e2 : Vec m) :
    sympZ u (xorVec e1 e2) = sympZ u e1 + sympZ u e2 := by
  unfold sympZ xorVec; simp_rw [symp1Z_xor_right, Finset.sum_add_distrib]

lemma sympZ_comm {m : ℕ} (u e : Vec m) : sympZ u e = sympZ e u := by
  unfold sympZ symp1Z
  refine Finset.sum_congr rfl fun j _ => by ring

lemma sympZ_self {m : ℕ} (u : Vec m) : sympZ u u = 0 := by
  unfold sympZ
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases u j with ⟨x, z⟩; cases x <;> cases z <;> decide

lemma chi_star {m : ℕ} (u e : Vec m) : star (chi u e) = chi u e := by
  unfold chi
  have h : ∀ k : ℕ, star ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := fun k => by
    simp [map_pow]
  exact h _

lemma chi_mul_right {m : ℕ} (u e1 e2 : Vec m) :
    chi u e1 * chi u e2 = chi u (xorVec e1 e2) := by
  unfold chi; rw [sympZ_xor_right, neg_one_pow_zmod2_add]

lemma sum_chi1 (e : P1) : ∑ u : P1, chi1 u e = if e = (false, false) then 4 else 0 := by
  simp_rw [chi1_eq_ite]
  rcases e with ⟨x, z⟩
  cases x <;> cases z <;> simp [Fintype.sum_prod_type] <;> norm_num

lemma sum_chi {m : ℕ} (e : Vec m) :
    ∑ u : Vec m, chi u e = if e = (fun _ => (false, false)) then ((4 ^ m : ℕ) : ℂ) else 0 := by
  calc ∑ u : Vec m, chi u e
      = ∏ j : Fin m, ∑ u1 : P1, chi1 u1 (e j) := by
          rw [Fintype.prod_sum]
          exact Finset.sum_congr rfl fun u _ => chi_eq_prod u e
    _ = ∏ j : Fin m, (if e j = (false, false) then (4 : ℂ) else 0) :=
          Finset.prod_congr rfl fun j _ => sum_chi1 (e j)
    _ = if e = (fun _ => (false, false)) then ((4 ^ m : ℕ) : ℂ) else 0 := by
          by_cases h : e = (fun _ => (false, false))
          · subst h; simp
          · simp only [h, ↓reduceIte]
            have hex : ∃ j, e j ≠ (false, false) := by
              by_contra hall; push Not at hall; exact h (funext hall)
            obtain ⟨j, hj⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma parseval_chi {m : ℕ} (v : Vec m → ℂ) :
    ∑ u : Vec m, ‖∑ e : Vec m, chi u e * v e‖ ^ 2 = ((4 ^ m : ℕ) : ℝ) * ∑ e : Vec m, ‖v e‖ ^ 2 := by
  have hre : ∀ c : ℂ, (‖c‖ ^ 2 : ℝ) = (star c * c).re := fun c => by
    have hc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by simpa using Complex.conj_mul' c
    rw [hc, Complex.ofReal_re]
  have hc : ∑ u : Vec m, star (∑ e : Vec m, chi u e * v e) * (∑ e : Vec m, chi u e * v e) =
      ((4 ^ m : ℕ) : ℂ) * ∑ e : Vec m, star (v e) * v e := by
    have hexp : ∀ u : Vec m,
        star (∑ e : Vec m, chi u e * v e) * (∑ e : Vec m, chi u e * v e) =
        ∑ e1 : Vec m, ∑ e2 : Vec m, chi u (xorVec e1 e2) * (star (v e1) * v e2) := by
      intro u
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e2 _ => ?_
      rw [star_mul, chi_star, ← chi_mul_right]; ring
    calc ∑ u : Vec m, star (∑ e : Vec m, chi u e * v e) * (∑ e : Vec m, chi u e * v e)
        = ∑ u : Vec m, ∑ e1 : Vec m, ∑ e2 : Vec m, chi u (xorVec e1 e2) * (star (v e1) * v e2) :=
            Finset.sum_congr rfl fun u _ => hexp u
      _ = ∑ e1 : Vec m, ∑ u : Vec m, ∑ e2 : Vec m, chi u (xorVec e1 e2) * (star (v e1) * v e2) :=
            Finset.sum_comm
      _ = ∑ e1 : Vec m, ∑ e2 : Vec m, (∑ u : Vec m, chi u (xorVec e1 e2)) * (star (v e1) * v e2) :=
            Finset.sum_congr rfl fun e1 _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun e2 _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ e1 : Vec m, ((4 ^ m : ℕ) : ℂ) * (star (v e1) * v e1) := by
            refine Finset.sum_congr rfl fun e1 _ => ?_
            rw [Finset.sum_eq_single e1]
            · rw [xorVec_self, sum_chi, if_pos rfl]
            · intro e2 _ h
              have hne : xorVec e1 e2 ≠ fun _ => (false, false) :=
                fun heq => h ((xorVec_eq_zero_iff e1 e2).mp heq).symm
              rw [sum_chi, if_neg hne, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hre_eq := congrArg Complex.re hc
  have hL : (∑ u : Vec m, star (∑ e : Vec m, chi u e * v e) * (∑ e : Vec m, chi u e * v e)).re =
      ∑ u : Vec m, ‖∑ e : Vec m, chi u e * v e‖ ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [← hre]
  have hR : (((4 ^ m : ℕ) : ℂ) * ∑ e : Vec m, star (v e) * v e).re =
      ((4 ^ m : ℕ) : ℝ) * ∑ e : Vec m, ‖v e‖ ^ 2 := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1; exact Finset.sum_congr rfl fun e _ => by rw [← hre]
  rw [hL, hR] at hre_eq; exact hre_eq

lemma parseval_chi_normSq {m : ℕ} (φ : Vec m → Amplitude)
    (hφ : ∀ e, normSqE (φ e) ≠ ⊤) :
    ∑ u : Vec m, normSq (fun rA rB => ∑ e : Vec m, chi u e * φ e rA rB) =
      ((4 ^ m : ℕ) : ℝ) * ∑ e : Vec m, normSq (φ e) := by
  have hne : ∀ u : Vec m, normSqE (fun rA rB => ∑ e : Vec m, chi u e * φ e rA rB) ≠ ⊤ := by
    intro u
    have hle : normSqE (fun rA rB => ∑ e : Vec m, chi u e * φ e rA rB) ≤
        ((4 ^ m : ℕ) : ℝ≥0∞) * ∑ e : Vec m, normSqE (φ e) := by
      have hsum_eq : ((4 ^ m : ℕ) : ℝ≥0∞) * ∑ e : Vec m, normSqE (φ e) =
          ∑' z : ℕ × ℕ, ((4 ^ m : ℕ) : ℝ≥0∞) * ∑ e : Vec m, ‖φ e z.1 z.2‖ₑ ^ 2 := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
      rw [hsum_eq]; unfold normSqE
      refine ENNReal.tsum_le_tsum fun z => ?_
      dsimp only
      simp_rw [enorm_sq_eq_ofReal]
      have hcard : ((4 ^ m : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((4 ^ m : ℕ) : ℝ) := by simp
      rw [hcard, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hchi1 : ∀ e, ‖chi u e‖ = 1 := fun e => by unfold chi; simp [norm_pow]
      calc ‖∑ e : Vec m, chi u e * φ e z.1 z.2‖ ^ 2
          ≤ (∑ e : Vec m, ‖chi u e * φ e z.1 z.2‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ e : Vec m, (1 : ℝ) * ‖φ e z.1 z.2‖) ^ 2 := by
              congr 1; exact Finset.sum_congr rfl fun e _ => by rw [norm_mul, hchi1, one_mul]
        _ ≤ (∑ _e : Vec m, (1 : ℝ) ^ 2) * ∑ e : Vec m, ‖φ e z.1 z.2‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = ((4 ^ m : ℕ) : ℝ) * ∑ e : Vec m, ‖φ e z.1 z.2‖ ^ 2 := by
              simp [Fintype.card_prod]
    have hfin : ((4 ^ m : ℕ) : ℝ≥0∞) * ∑ e : Vec m, normSqE (φ e) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.sum_ne_top.mpr fun e _ => hφ e)
    exact (hle.trans_lt hfin.lt_top).ne
  have heqE : ∑ u : Vec m, normSqE (fun rA rB => ∑ e : Vec m, chi u e * φ e rA rB) =
      ((4 ^ m : ℕ) : ℝ≥0∞) * ∑ e : Vec m, normSqE (φ e) := by
    calc ∑ u : Vec m, normSqE (fun rA rB => ∑ e : Vec m, chi u e * φ e rA rB)
        = ∑' z : ℕ × ℕ, ∑ u : Vec m, ‖∑ e : Vec m, chi u e * φ e z.1 z.2‖ₑ ^ 2 :=
            (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
      _ = ∑' z : ℕ × ℕ, ((4 ^ m : ℕ) : ℝ≥0∞) * ∑ e : Vec m, ‖φ e z.1 z.2‖ₑ ^ 2 := by
            refine tsum_congr fun z => ?_
            simp_rw [enorm_sq_eq_ofReal]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
              parseval_chi (fun e => φ e z.1 z.2),
              ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
            simp
      _ = ((4 ^ m : ℕ) : ℝ≥0∞) * ∑ e : Vec m, normSqE (φ e) := by
            rw [ENNReal.tsum_mul_left]
            congr 1; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  have hto := congrArg ENNReal.toReal heqE
  have hL : (∑ u : Vec m, normSqE (fun rA rB => ∑ e : Vec m, chi u e * φ e rA rB)).toReal =
      ∑ u : Vec m, normSq (fun rA rB => ∑ e : Vec m, chi u e * φ e rA rB) :=
    ENNReal.toReal_sum fun u _ => hne u
  have hR : (((4 ^ m : ℕ) : ℝ≥0∞) * ∑ e : Vec m, normSqE (φ e)).toReal =
      ((4 ^ m : ℕ) : ℝ) * ∑ e : Vec m, normSq (φ e) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum fun e _ => hφ e]; rfl
  rw [hL, hR] at hto; exact hto

/-! ### 14. Pauli operators & twirl instrument -/

def pauliEntry1 (p : P1) (qOut qIn : Bool) : ℂ :=
  if qOut = xor qIn p.1 then (if qIn && p.2 then -1 else 1) else 0

lemma pauliEntry1_bell (u e : P1) (qA qB : Bool) :
    ∑ qA' : Bool, ∑ qB' : Bool,
      pauliEntry1 u qA qA' * pauliEntry1 u qB qB' * bellAmp1 e qA' qB' =
    chi1 u e * bellAmp1 e qA qB := by
  rw [chi1_eq_ite]
  rcases u with ⟨ux, uz⟩; rcases e with ⟨ex, ez⟩
  cases ux <;> cases uz <;> cases ex <;> cases ez <;> cases qA <;> cases qB <;>
    simp [pauliEntry1, bellAmp1] <;> ring

lemma pauliEntry1_unitary (p : P1) (i j : Bool) :
    ∑ q : Bool, star (pauliEntry1 p q i) * pauliEntry1 p q j = if i = j then 1 else 0 := by
  rcases p with ⟨x, z⟩; cases x <;> cases z <;> cases i <;> cases j <;>
    simp [pauliEntry1, Fintype.sum_bool]

def pauliEntryM (m : ℕ) (u : Vec m) (qOut qIn : Fin (2 ^ m)) : ℂ :=
  ∏ j : Fin m, pauliEntry1 (u j) (qOut.val.testBit j.val) (qIn.val.testBit j.val)

lemma pauliEntryM_unitary (m : ℕ) (u : Vec m) (i j : Fin (2 ^ m)) :
    ∑ q : Fin (2 ^ m), star (pauliEntryM m u q i) * pauliEntryM m u q j =
      if i = j then 1 else 0 := by
  let e := bitsEquivFinPow m
  calc ∑ q : Fin (2 ^ m), star (pauliEntryM m u q i) * pauliEntryM m u q j
      = ∑ b : Fin m → Bool, ∏ k : Fin m,
          (star (pauliEntry1 (u k) (b k) (i.val.testBit k.val)) *
           pauliEntry1 (u k) (b k) (j.val.testBit k.val)) := by
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun b _ => ?_
          unfold pauliEntryM; rw [star_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => by
            dsimp only [e]; rw [bitsEquivFinPow_testBit]
    _ = ∏ k : Fin m, ∑ b : Bool,
          star (pauliEntry1 (u k) b (i.val.testBit k.val)) *
          pauliEntry1 (u k) b (j.val.testBit k.val) :=
          (Fintype.prod_sum (fun (k : Fin m) (b : Bool) =>
            star (pauliEntry1 (u k) b (i.val.testBit k.val)) *
            pauliEntry1 (u k) b (j.val.testBit k.val))).symm
    _ = ∏ k : Fin m, (if i.val.testBit k.val = j.val.testBit k.val then (1 : ℂ) else 0) :=
          Finset.prod_congr rfl fun k _ => pauliEntry1_unitary _ _ _
    _ = if i = j then 1 else 0 := by
          by_cases h : i = j
          · subst h; simp
          · simp only [h, ↓reduceIte]
            have hex : ∃ k : Fin m, i.val.testBit k.val ≠ j.val.testBit k.val := by
              by_contra hall; push Not at hall; exact h (fin_eq_of_testBit hall)
            obtain ⟨k, hk⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma pauliEntryM_bell (m : ℕ) (u e : Vec m) (qA qB : Fin (2 ^ m)) :
    ∑ qA' : Fin (2 ^ m), ∑ qB' : Fin (2 ^ m),
      pauliEntryM m u qA qA' * pauliEntryM m u qB qB' * bellAmpM m e qA' qB' =
    chi u e * bellAmpM m e qA qB := by
  let eq := bitsEquivFinPow m
  calc ∑ qA' : Fin (2 ^ m), ∑ qB' : Fin (2 ^ m),
          pauliEntryM m u qA qA' * pauliEntryM m u qB qB' * bellAmpM m e qA' qB'
      = ∑ bA : Fin m → Bool, ∑ bB : Fin m → Bool,
          ∏ j : Fin m, (pauliEntry1 (u j) (qA.val.testBit j.val) (bA j) *
            pauliEntry1 (u j) (qB.val.testBit j.val) (bB j) *
            bellAmp1 (e j) (bA j) (bB j)) := by
          rw [← eq.sum_comp]
          refine Finset.sum_congr rfl fun bA _ => ?_
          rw [← eq.sum_comp]
          refine Finset.sum_congr rfl fun bB _ => ?_
          unfold pauliEntryM bellAmpM
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => by simp [eq, bitsEquivFinPow_testBit]
    _ = ∏ j : Fin m, ∑ p : Bool × Bool,
          pauliEntry1 (u j) (qA.val.testBit j.val) p.1 *
          pauliEntry1 (u j) (qB.val.testBit j.val) p.2 *
          bellAmp1 (e j) p.1 p.2 := by
          rw [Fintype.prod_sum]
          have hsum := (Fintype.sum_prod_type (fun p : (Fin m → Bool) × (Fin m → Bool) =>
            ∏ j : Fin m, (pauliEntry1 (u j) (qA.val.testBit j.val) (p.1 j) *
              pauliEntry1 (u j) (qB.val.testBit j.val) (p.2 j) *
              bellAmp1 (e j) (p.1 j) (p.2 j)))).symm
          rw [hsum]
          let piProd : (Fin m → Bool) × (Fin m → Bool) ≃ (Fin m → Bool × Bool) :=
            { toFun := fun p j => (p.1 j, p.2 j)
              invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Fintype.sum_equiv piProd _ _ fun _ => rfl
    _ = ∏ j : Fin m, (chi1 (u j) (e j) * bellAmp1 (e j) (qA.val.testBit j.val) (qB.val.testBit j.val)) :=
          Finset.prod_congr rfl fun j _ => by rw [Fintype.sum_prod_type, pauliEntry1_bell]
    _ = chi u e * bellAmpM m e qA qB := by
          rw [Finset.prod_mul_distrib, chi_eq_prod]; rfl

/-! ### 15. General finite-qubit unitary instrument -/

def qubitUnitaryInst (m : ℕ) (U : Fin (2 ^ m) → Fin (2 ^ m) → ℂ)
    (hU : ∀ i j : Fin (2 ^ m), ∑ q : Fin (2 ^ m), star (U q i) * U q j = if i = j then 1 else 0) :
    Instrument where
  entry r a i :=
    if r = 0 ∧ a / 2 ^ m = i / 2 ^ m then
      U ⟨a % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ ⟨i % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
    else 0
  complete i j := by
    have hm : 0 < 2 ^ m := by positivity
    by_cases hdiv : i / 2 ^ m = j / 2 ^ m
    · let emb : Fin (2 ^ m) → ℕ × ℕ := fun q => (0, (i / 2 ^ m) * 2 ^ m + q.val)
      have hemb : Function.Injective emb := by
        intro q1 q2 h
        have hsnd : (i / 2 ^ m) * 2 ^ m + q1.val = (i / 2 ^ m) * 2 ^ m + q2.val := congrArg Prod.snd h
        exact Fin.ext (Nat.add_left_cancel hsnd)
      have hfin : HasSum (fun q : Fin (2 ^ m) =>
          star (U q ⟨i % 2 ^ m, Nat.mod_lt _ hm⟩) * U q ⟨j % 2 ^ m, Nat.mod_lt _ hm⟩)
          (if i = j then 1 else 0) := by
        have hij : (⟨i % 2 ^ m, Nat.mod_lt _ hm⟩ : Fin (2 ^ m)) = ⟨j % 2 ^ m, Nat.mod_lt _ hm⟩ ↔ i = j := by
          constructor
          · intro h
            have hmod : i % 2 ^ m = j % 2 ^ m := congrArg Fin.val h
            have hi := Nat.div_add_mod i (2 ^ m); have hj := Nat.div_add_mod j (2 ^ m)
            rw [hdiv, hmod] at hi; omega
          · intro h; subst h; rfl
        have hsum := hU ⟨i % 2 ^ m, Nat.mod_lt _ hm⟩ ⟨j % 2 ^ m, Nat.mod_lt _ hm⟩
        simp only [hij] at hsum
        exact hsum ▸ hasSum_fintype _
      refine (Function.Injective.hasSum_iff hemb ?_).mp ?_
      · intro z hz
        by_cases h0 : z.1 = 0 ∧ z.2 / 2 ^ m = i / 2 ^ m
        · exfalso; apply hz ⟨⟨z.2 % 2 ^ m, Nat.mod_lt _ hm⟩, ?_⟩
          refine Prod.ext h0.1.symm ?_
          dsimp only [emb]; rw [← h0.2, mul_comm, Nat.div_add_mod]
        · rw [if_neg h0, star_zero, zero_mul]
      · refine hfin.congr_fun fun q => ?_
        dsimp only [Function.comp_def, emb]
        have hd1 : ((i / 2 ^ m) * 2 ^ m + q.val) / 2 ^ m = i / 2 ^ m := by
          rw [mul_comm (i / 2 ^ m), Nat.mul_add_div hm, Nat.div_eq_of_lt q.isLt, add_zero]
        have hm1 : ((i / 2 ^ m) * 2 ^ m + q.val) % 2 ^ m = q.val := by
          rw [mul_comm (i / 2 ^ m), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt q.isLt]
        have hif1 : (0 = 0 ∧ ((i / 2 ^ m) * 2 ^ m + q.val) / 2 ^ m = i / 2 ^ m) := ⟨rfl, hd1⟩
        have hif2 : (0 = 0 ∧ ((i / 2 ^ m) * 2 ^ m + q.val) / 2 ^ m = j / 2 ^ m) := ⟨rfl, hd1.trans hdiv⟩
        rw [if_pos hif1, if_pos hif2]
        have hqeq : (⟨((i / 2 ^ m) * 2 ^ m + q.val) % 2 ^ m, Nat.mod_lt _ hm⟩ : Fin (2 ^ m)) = q :=
          Fin.ext hm1
        rw [hqeq]
    · have hij : i ≠ j := fun h => hdiv (by rw [h])
      simp only [hij, ↓reduceIte]
      have hz : ∀ z : ℕ × ℕ,
          (0 : ℂ) = star (if z.1 = 0 ∧ z.2 / 2 ^ m = i / 2 ^ m then
            U ⟨z.2 % 2 ^ m, Nat.mod_lt _ hm⟩ ⟨i % 2 ^ m, Nat.mod_lt _ hm⟩ else 0) *
          (if z.1 = 0 ∧ z.2 / 2 ^ m = j / 2 ^ m then
            U ⟨z.2 % 2 ^ m, Nat.mod_lt _ hm⟩ ⟨j % 2 ^ m, Nat.mod_lt _ hm⟩ else 0) := by
        intro z
        by_cases h1 : z.1 = 0 ∧ z.2 / 2 ^ m = i / 2 ^ m
        · have h2 : ¬ (z.1 = 0 ∧ z.2 / 2 ^ m = j / 2 ^ m) := fun ⟨_, hd⟩ => hdiv (h1.2.symm.trans hd)
          rw [if_pos h1, if_neg h2, mul_zero]
        · rw [if_neg h1, star_zero, zero_mul]
      exact (hasSum_zero (α := ℂ) (β := ℕ × ℕ)).congr_fun (fun z => (hz z).symm)

lemma onAlice_qubitUnitaryInst (m : ℕ) (U : Fin (2 ^ m) → Fin (2 ^ m) → ℂ) (hU)
    (ψ : Amplitude) (rA rB : ℕ) (qA : Fin (2 ^ m)) :
    onAlice (qubitUnitaryInst m U hU) 0 ψ (rA * 2 ^ m + qA.val) rB =
      ∑ qA' : Fin (2 ^ m), U qA qA' * ψ (rA * 2 ^ m + qA'.val) rB := by
  have hm : 0 < 2 ^ m := by positivity
  unfold onAlice qubitUnitaryInst
  dsimp only
  let emb : Fin (2 ^ m) → ℕ := fun q => rA * 2 ^ m + q.val
  have hemb : Function.Injective emb := fun q1 q2 h => Fin.ext (by dsimp [emb] at h; omega)
  rw [← Function.Injective.tsum_eq hemb]
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl fun qA' _ => ?_
    have hd1 : (rA * 2 ^ m + qA.val) / 2 ^ m = rA := by
      rw [mul_comm rA, Nat.mul_add_div hm, Nat.div_eq_of_lt qA.isLt, add_zero]
    have hd2 : (rA * 2 ^ m + qA'.val) / 2 ^ m = rA := by
      rw [mul_comm rA, Nat.mul_add_div hm, Nat.div_eq_of_lt qA'.isLt, add_zero]
    have hm1 : (rA * 2 ^ m + qA.val) % 2 ^ m = qA.val := by
      rw [mul_comm rA, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt qA.isLt]
    have hm2 : (rA * 2 ^ m + qA'.val) % 2 ^ m = qA'.val := by
      rw [mul_comm rA, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt qA'.isLt]
    dsimp only [emb]
    rw [if_pos ⟨rfl, hd1.trans hd2.symm⟩]
    congr 2 <;> exact Fin.ext (by first | exact hm1 | exact hm2)
  · intro i hi
    by_cases hd : (rA * 2 ^ m + qA.val) / 2 ^ m = i / 2 ^ m
    · refine ⟨⟨i % 2 ^ m, Nat.mod_lt _ hm⟩, ?_⟩
      dsimp only [emb]
      rw [mul_comm rA, Nat.mul_add_div hm, Nat.div_eq_of_lt qA.isLt, add_zero] at hd
      rw [hd, mul_comm, Nat.div_add_mod]
    · exfalso; apply hi
      have hne : ¬ (0 = 0 ∧ (rA * 2 ^ m + qA.val) / 2 ^ m = i / 2 ^ m) := fun h => hd h.2
      change (if 0 = 0 ∧ (rA * 2 ^ m + qA.val) / 2 ^ m = i / 2 ^ m then _ else 0) * _ = 0
      rw [if_neg hne, zero_mul]

lemma onAlice_qubitUnitaryInst_ne_zero (m : ℕ) (U : Fin (2 ^ m) → Fin (2 ^ m) → ℂ) (hU)
    (r : ℕ) (hr : r ≠ 0) (ψ : Amplitude) :
    onAlice (qubitUnitaryInst m U hU) r ψ = fun _ _ => 0 := by
  ext a b; unfold onAlice qubitUnitaryInst; simp [hr]

lemma onBob_qubitUnitaryInst (m : ℕ) (U : Fin (2 ^ m) → Fin (2 ^ m) → ℂ) (hU)
    (ψ : Amplitude) (rA rB : ℕ) (qB : Fin (2 ^ m)) :
    onBob (qubitUnitaryInst m U hU) 0 ψ rA (rB * 2 ^ m + qB.val) =
      ∑ qB' : Fin (2 ^ m), U qB qB' * ψ rA (rB * 2 ^ m + qB'.val) :=
  onAlice_qubitUnitaryInst m U hU (fun x y => ψ y x) rB rA qB

lemma onBob_qubitUnitaryInst_ne_zero (m : ℕ) (U : Fin (2 ^ m) → Fin (2 ^ m) → ℂ) (hU)
    (r : ℕ) (hr : r ≠ 0) (ψ : Amplitude) :
    onBob (qubitUnitaryInst m U hU) r ψ = fun _ _ => 0 := by
  ext a b; unfold onBob qubitUnitaryInst; simp [hr]

lemma bellSliceM_bilateral_unitary (m : ℕ) (UA UB : Fin (2 ^ m) → Fin (2 ^ m) → ℂ) (hUA hUB)
    (act : Vec m → Vec m) (ph : Vec m → ℂ)
    (hact : ∀ e qA qB, ∑ qA' : Fin (2 ^ m), ∑ qB' : Fin (2 ^ m),
      UA qA qA' * UB qB qB' * bellAmpM m e qA' qB' = ph e * bellAmpM m (act e) qA qB)
    (hbij : Function.Bijective act)
    (ψ : Amplitude) (e' : Vec m) :
    let ψ1 := onBob (qubitUnitaryInst m UB hUB) 0 (onAlice (qubitUnitaryInst m UA hUA) 0 ψ)
    bellSliceM m ψ1 e' =
      fun rA rB => ph (Equiv.ofBijective act hbij |>.symm e') *
        bellSliceM m ψ (Equiv.ofBijective act hbij |>.symm e') rA rB := by
  intro ψ1
  let eEquiv := Equiv.ofBijective act hbij
  have hψ1 : ∀ rA rB (qA qB : Fin (2 ^ m)),
      ψ1 (rA * 2 ^ m + qA.val) (rB * 2 ^ m + qB.val) =
      ∑ e : Vec m, ph e * bellAmpM m (act e) qA qB * bellSliceM m ψ e rA rB := by
    intro rA rB qA qB
    change onBob (qubitUnitaryInst m UB hUB) 0 (onAlice (qubitUnitaryInst m UA hUA) 0 ψ)
      (rA * 2 ^ m + qA.val) (rB * 2 ^ m + qB.val) = _
    rw [onBob_qubitUnitaryInst]
    simp_rw [onAlice_qubitUnitaryInst, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrec : ∀ qA' qB', ψ (rA * 2 ^ m + qA'.val) (rB * 2 ^ m + qB'.val) =
        ∑ e : Vec m, bellAmpM m e qA' qB' * bellSliceM m ψ e rA rB :=
      fun qA' qB' => (bellSliceM_reconstruct m ψ rA rB qA' qB').symm
    simp_rw [hrec, Finset.mul_sum]
    calc ∑ qA' : Fin (2 ^ m), ∑ qB' : Fin (2 ^ m), ∑ e : Vec m, _
        = ∑ qA' : Fin (2 ^ m), ∑ e : Vec m, ∑ qB' : Fin (2 ^ m), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e : Vec m, ∑ qA' : Fin (2 ^ m), ∑ qB' : Fin (2 ^ m), _ := Finset.sum_comm
      _ = ∑ e : Vec m, (∑ qA' : Fin (2 ^ m), ∑ qB' : Fin (2 ^ m),
            UA qA qA' * UB qB qB' * bellAmpM m e qA' qB') * bellSliceM m ψ e rA rB := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun qA' _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun qB' _ => by ring
      _ = _ := Finset.sum_congr rfl fun e _ => by rw [hact]
  ext rA rB
  unfold bellSliceM
  simp_rw [hψ1, Finset.mul_sum]
  calc ∑ qA : Fin (2 ^ m), ∑ qB : Fin (2 ^ m), ∑ e : Vec m, _
      = ∑ qA : Fin (2 ^ m), ∑ e : Vec m, ∑ qB : Fin (2 ^ m), _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ e : Vec m, ∑ qA : Fin (2 ^ m), ∑ qB : Fin (2 ^ m), _ := Finset.sum_comm
    _ = ∑ e : Vec m, (∑ qA : Fin (2 ^ m), ∑ qB : Fin (2 ^ m),
          star (bellAmpM m e' qA qB) * bellAmpM m (act e) qA qB) *
          (ph e * bellSliceM m ψ e rA rB) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun qA _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun qB _ => by ring
    _ = ∑ e : Vec m, (if e' = act e then (1 : ℂ) else 0) * (ph e * bellSliceM m ψ e rA rB) :=
          Finset.sum_congr rfl fun e _ => by rw [bellAmpM_ortho]
    _ = _ := by
          rw [Finset.sum_eq_single (eEquiv.symm e')]
          · have : act (eEquiv.symm e') = e' := eEquiv.apply_symm_apply e'
            rw [if_pos this.symm, one_mul]
            dsimp only [eEquiv]
            simp_rw [bellSliceM, Finset.mul_sum]
          · intro e _ he
            have hne : e' ≠ act e := fun h => by
              apply he
              have h1 : eEquiv e = e' := h.symm
              exact (eEquiv.symm_apply_eq.mpr h1.symm).symm
            rw [if_neg hne, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
end
end Part2a

section Part2b
open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise
open Filter Finset
open scoped ENNReal BigOperators Classical
noncomputable section

/-! ### 16. Elementary Clifford gates (H, S, CNOT) on m qubits -/

inductive ElemGate (m : ℕ) where
  | had (j : Fin m)
  | phase (j : Fin m)
  | cnot (i j : Fin m) (hne : i ≠ j)

def gateAct1 {m : ℕ} (g : ElemGate m) (e : Vec m) : Vec m :=
  match g with
  | .had j => Function.update e j ((e j).2, (e j).1)
  | .phase j => Function.update e j ((e j).1, xor (e j).2 (e j).1)
  | .cnot i j _ =>
      let e1 := Function.update e i ((e i).1, xor (e i).2 (e j).2)
      Function.update e1 j (xor (e j).1 (e i).1, (e j).2)

def gatePhase1 {m : ℕ} (g : ElemGate m) (e : Vec m) : ℂ :=
  match g with
  | .had j => if (e j).1 && (e j).2 then -1 else 1
  | .phase j => if (e j).1 then -Complex.I else 1
  | .cnot _ _ _ => 1

lemma gatePhase1_norm {m : ℕ} (g : ElemGate m) (e : Vec m) : ‖gatePhase1 g e‖ = 1 := by
  cases g with
  | had j => dsimp only [gatePhase1]; split_ifs <;> simp
  | phase j => dsimp only [gatePhase1]; split_ifs <;> simp
  | cnot _ _ _ => simp [gatePhase1]

lemma gateAct1_invol_or_bij {m : ℕ} (g : ElemGate m) : Function.Bijective (gateAct1 g) := by
  cases g with
  | had j =>
    refine Function.Involutive.bijective fun e => ?_
    funext k; by_cases hk : k = j
    · subst hk; simp [gateAct1]
    · simp [gateAct1, hk]
  | phase j =>
    refine Function.Involutive.bijective fun e => ?_
    funext k; by_cases hk : k = j
    · subst hk; rcases h : e k with ⟨x, z⟩; cases x <;> cases z <;> simp [gateAct1, h]
    · simp [gateAct1, hk]
  | cnot i j hne =>
    refine Function.Involutive.bijective fun e => ?_
    funext k
    by_cases hkj : k = j
    · subst hkj
      rcases hi : e i with ⟨xi, zi⟩; rcases hj : e k with ⟨xj, zj⟩
      cases xi <;> cases zi <;> cases xj <;> cases zj <;>
        simp [gateAct1, hne, hne.symm, hi, hj]
    · by_cases hki : k = i
      · subst hki
        rcases hi : e k with ⟨xi, zi⟩; rcases hj : e j with ⟨xj, zj⟩
        cases xi <;> cases zi <;> cases xj <;> cases zj <;>
          simp [gateAct1, hne, hne.symm, hi, hj]
      · simp [gateAct1, hki, hkj]

lemma gateAct1_xor {m : ℕ} (g : ElemGate m) (e1 e2 : Vec m) :
    gateAct1 g (xorVec e1 e2) = xorVec (gateAct1 g e1) (gateAct1 g e2) := by
  funext k
  cases g with
  | had j =>
    by_cases hk : k = j
    · subst hk; simp [gateAct1, xorVec, xorP1]
    · simp [gateAct1, xorVec, hk]
  | phase j =>
    by_cases hk : k = j
    · subst hk
      rcases h1 : e1 k with ⟨x1, z1⟩; rcases h2 : e2 k with ⟨x2, z2⟩
      cases x1 <;> cases z1 <;> cases x2 <;> cases z2 <;> simp [gateAct1, xorVec, xorP1, h1, h2]
    · simp [gateAct1, xorVec, hk]
  | cnot i j hne =>
    by_cases hkj : k = j
    · subst hkj
      rcases h1i : e1 i with ⟨x1i, z1i⟩; rcases h2i : e2 i with ⟨x2i, z2i⟩
      rcases h1j : e1 k with ⟨x1j, z1j⟩; rcases h2j : e2 k with ⟨x2j, z2j⟩
      cases x1i <;> cases z1i <;> cases x2i <;> cases z2i <;>
        cases x1j <;> cases z1j <;> cases x2j <;> cases z2j <;>
        simp [gateAct1, xorVec, xorP1, hne, hne.symm, h1i, h2i, h1j, h2j]
    · by_cases hki : k = i
      · subst hki
        rcases h1i : e1 k with ⟨x1i, z1i⟩; rcases h2i : e2 k with ⟨x2i, z2i⟩
        rcases h1j : e1 j with ⟨x1j, z1j⟩; rcases h2j : e2 j with ⟨x2j, z2j⟩
        cases x1i <;> cases z1i <;> cases x2i <;> cases z2i <;>
          cases x1j <;> cases z1j <;> cases x2j <;> cases z2j <;>
          simp [gateAct1, xorVec, xorP1, hne, hne.symm, h1i, h2i, h1j, h2j]
      · simp [gateAct1, xorVec, hki, hkj]

lemma gateAct1_zero {m : ℕ} (g : ElemGate m) :
    gateAct1 g (fun _ => (false, false)) = fun _ => (false, false) := by
  funext k; cases g with
  | had j => by_cases hk : k = j <;> simp [gateAct1, hk]
  | phase j => by_cases hk : k = j <;> simp [gateAct1, hk]
  | cnot i j hne =>
    by_cases hkj : k = j
    · subst hkj; simp [gateAct1]
    · by_cases hki : k = i
      · subst hki; simp [gateAct1, hne]
      · simp [gateAct1, hki, hkj]

private lemma symp1Z_had_aux : ∀ (u e : P1), symp1Z (u.2, u.1) (e.2, e.1) = symp1Z u e := by
  decide

private lemma symp1Z_phase_aux : ∀ (u e : P1), symp1Z (u.1, xor u.2 u.1) (e.1, xor e.2 e.1) = symp1Z u e := by
  decide

private lemma symp1Z_cnot_aux : ∀ (ui uj ei ej : P1),
    symp1Z (ui.1, xor ui.2 uj.2) (ei.1, xor ei.2 ej.2) +
    symp1Z (xor uj.1 ui.1, uj.2) (xor ej.1 ei.1, ej.2) =
    symp1Z ui ei + symp1Z uj ej := by
  decide

lemma gateAct1_symp {m : ℕ} (g : ElemGate m) (u e : Vec m) :
    sympZ (gateAct1 g u) (gateAct1 g e) = sympZ u e := by
  cases g with
  | had j =>
    unfold sympZ
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = j
    · subst hk; simp [gateAct1, symp1Z_had_aux]
    · simp [gateAct1, hk]
  | phase j =>
    unfold sympZ
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = j
    · subst hk; simp [gateAct1, symp1Z_phase_aux]
    · simp [gateAct1, hk]
  | cnot i j hne =>
    unfold sympZ
    have hsplit : ∀ f : Fin m → ZMod 2,
        ∑ k : Fin m, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
      intro f
      have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
      have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
      have h2 := (Finset.add_sum_erase (Finset.univ.erase i) f hmem).symm
      rw [h1, h2]; ring
    rw [hsplit, hsplit]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, symp1Z (gateAct1 (.cnot i j hne) u k) (gateAct1 (.cnot i j hne) e k) =
        ∑ k ∈ (Finset.univ.erase i).erase j, symp1Z (u k) (e k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [gateAct1, hki, hkj]
    rw [hrest]; congr 1
    simp [gateAct1, hne, hne.symm, symp1Z_cnot_aux]

/-! ### 17. Unitary matrices for H, S, CNOT and bilateral Bell action -/

def h1 (a b : Bool) : ℂ := (if a && b then -1 else 1) / (Real.sqrt 2 : ℂ)

def s1 (a b : Bool) : ℂ := if a = b then (if a then Complex.I else 1) else 0

def s1Star (a b : Bool) : ℂ := if a = b then (if a then -Complex.I else 1) else 0

lemma h1_unitary (i j : Bool) : ∑ q : Bool, star (h1 q i) * h1 q j = if i = j then 1 else 0 := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  cases i <;> cases j <;> simp [h1, Fintype.sum_bool] <;> field_simp <;>
    try (rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num)

lemma h1_bell (e : P1) (qA qB : Bool) :
    ∑ qA' : Bool, ∑ qB' : Bool, h1 qA qA' * h1 qB qB' * bellAmp1 e qA' qB' =
      (if e.1 && e.2 then -1 else 1) * bellAmp1 (e.2, e.1) qA qB := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rcases e with ⟨x, z⟩
  cases x <;> cases z <;> cases qA <;> cases qB <;>
    simp [h1, bellAmp1, Fintype.sum_bool]
  all_goals field_simp
  all_goals try rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  all_goals try ring
  all_goals try norm_num

lemma s1_unitary (i j : Bool) : ∑ q : Bool, star (s1 q i) * s1 q j = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [s1, Fintype.sum_bool]

lemma s1Star_unitary (i j : Bool) :
    ∑ q : Bool, star (s1Star q i) * s1Star q j = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [s1Star, Fintype.sum_bool]

lemma s1_bell (e : P1) (qA qB : Bool) :
    ∑ qA' : Bool, ∑ qB' : Bool, s1 qA qA' * s1Star qB qB' * bellAmp1 e qA' qB' =
      (if e.1 then -Complex.I else 1) * bellAmp1 (e.1, xor e.2 e.1) qA qB := by
  rcases e with ⟨x, z⟩
  cases x <;> cases z <;> cases qA <;> cases qB <;>
    simp [s1, s1Star, bellAmp1, Fintype.sum_bool] <;> ring

def flipBitNat (j : ℕ) (cond : Bool) (n : ℕ) : ℕ :=
  if cond then Nat.xor n (2 ^ j) else n

def singleQubitU (m : ℕ) (j : Fin m) (u : Bool → Bool → ℂ) (qOut qIn : Fin (2 ^ m)) : ℂ :=
  if ∀ k : Fin m, k ≠ j → qOut.val.testBit k.val = qIn.val.testBit k.val then
    u (qOut.val.testBit j.val) (qIn.val.testBit j.val)
  else 0

lemma singleQubitU_unitary (m : ℕ) (j : Fin m) (u : Bool → Bool → ℂ)
    (hu : ∀ i j' : Bool, ∑ q : Bool, star (u q i) * u q j' = if i = j' then 1 else 0)
    (a b : Fin (2 ^ m)) :
    ∑ q : Fin (2 ^ m), star (singleQubitU m j u q a) * singleQubitU m j u q b =
      if a = b then 1 else 0 := by
  by_cases hother : ∀ k : Fin m, k ≠ j → a.val.testBit k.val = b.val.testBit k.val
  · let eq := bitsEquivFinPow m
    let emb : Bool → Fin (2 ^ m) := fun bit => eq (Function.update (fun k => a.val.testBit k.val) j bit)
    have hsum_eq : ∑ q : Fin (2 ^ m), star (singleQubitU m j u q a) * singleQubitU m j u q b =
        ∑ bit : Bool, star (u bit (a.val.testBit j.val)) * u bit (b.val.testBit j.val) := by
      have hinj : Function.Injective emb := fun b1 b2 h => by
        have := congrArg (fun x : Fin (2 ^ m) => x.val.testBit j.val) h
        simpa [emb, eq, bitsEquivFinPow_testBit] using this
      calc ∑ q : Fin (2 ^ m), star (singleQubitU m j u q a) * singleQubitU m j u q b
          = ∑ q ∈ Finset.univ.image emb, star (singleQubitU m j u q a) * singleQubitU m j u q b := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
              have hne : ¬ (∀ k : Fin m, k ≠ j → q.val.testBit k.val = a.val.testBit k.val) := by
                intro hall; apply hq
                refine Finset.mem_image.mpr ⟨q.val.testBit j.val, Finset.mem_univ _, ?_⟩
                apply fin_eq_of_testBit; intro k
                simp only [emb, eq, bitsEquivFinPow_testBit]
                by_cases hk : k = j
                · subst hk; simp
                · simp [hk, (hall k hk).symm]
              simp [singleQubitU, hne]
        _ = ∑ bit : Bool, star (singleQubitU m j u (emb bit) a) * singleQubitU m j u (emb bit) b :=
              Finset.sum_image fun x _ y _ h => hinj h
        _ = _ := by
              refine Finset.sum_congr rfl fun bit _ => ?_
              have hokA : ∀ k : Fin m, k ≠ j → (emb bit).val.testBit k.val = a.val.testBit k.val :=
                fun k hk => by simp [emb, eq, bitsEquivFinPow_testBit, hk]
              have hokB : ∀ k : Fin m, k ≠ j → (emb bit).val.testBit k.val = b.val.testBit k.val :=
                fun k hk => by simp [emb, eq, bitsEquivFinPow_testBit, hk, hother k hk]
              have hbitJ : (emb bit).val.testBit j.val = bit := by
                simp [emb, eq, bitsEquivFinPow_testBit]
              simp only [singleQubitU, if_pos hokA, if_pos hokB, hbitJ]
    rw [hsum_eq, hu]
    by_cases hbit : a.val.testBit j.val = b.val.testBit j.val
    · have hab : a = b := fin_eq_of_testBit fun k => by
        by_cases hk : k = j
        · subst hk; exact hbit
        · exact hother k hk
      simp [hbit, hab]
    · have hab : a ≠ b := fun h => hbit (by rw [h])
      simp [hbit, hab]
  · have hab : a ≠ b := fun h => hother (fun k _ => by rw [h])
    simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h1 : ∀ k : Fin m, k ≠ j → q.val.testBit k.val = a.val.testBit k.val
    · have h2 : ¬ (∀ k : Fin m, k ≠ j → q.val.testBit k.val = b.val.testBit k.val) :=
        fun h2 => hother fun k hk => (h1 k hk).symm.trans (h2 k hk)
      simp [singleQubitU, h1, h2]
    · simp [singleQubitU, h1]

lemma singleQubitU_bell (m : ℕ) (j : Fin m) (uA uB : Bool → Bool → ℂ)
    (act1 : P1 → P1) (ph1 : P1 → ℂ)
    (h1 : ∀ p qA qB, ∑ qA' : Bool, ∑ qB' : Bool,
      uA qA qA' * uB qB qB' * bellAmp1 p qA' qB' = ph1 p * bellAmp1 (act1 p) qA qB)
    (e : Vec m) (qA qB : Fin (2 ^ m)) :
    ∑ qA' : Fin (2 ^ m), ∑ qB' : Fin (2 ^ m),
      singleQubitU m j uA qA qA' * singleQubitU m j uB qB qB' * bellAmpM m e qA' qB' =
    ph1 (e j) * bellAmpM m (Function.update e j (act1 (e j))) qA qB := by
  let eq := bitsEquivFinPow m
  let emb : Bool → Fin (2 ^ m) := fun bit => eq (Function.update (fun k => qA.val.testBit k.val) j bit)
  let embB : Bool → Fin (2 ^ m) := fun bit => eq (Function.update (fun k => qB.val.testBit k.val) j bit)
  have hbitA : ∀ (b : Bool) (k : Fin m),
      (emb b).val.testBit k.val = if k = j then b else qA.val.testBit k.val := by
    intro b k; simp only [emb, eq, bitsEquivFinPow_testBit]
    by_cases hk : k = j <;> simp [hk]
  have hbitB : ∀ (b : Bool) (k : Fin m),
      (embB b).val.testBit k.val = if k = j then b else qB.val.testBit k.val := by
    intro b k; simp only [embB, eq, bitsEquivFinPow_testBit]
    by_cases hk : k = j <;> simp [hk]
  have hinjA : Function.Injective emb := fun b1 b2 h => by
    have := congrArg (fun x : Fin (2 ^ m) => x.val.testBit j.val) h
    simpa [hbitA] using this
  have hinjB : Function.Injective embB := fun b1 b2 h => by
    have := congrArg (fun x : Fin (2 ^ m) => x.val.testBit j.val) h
    simpa [hbitB] using this
  have hredA : ∑ qA' : Fin (2 ^ m), ∑ qB' : Fin (2 ^ m),
      singleQubitU m j uA qA qA' * singleQubitU m j uB qB qB' * bellAmpM m e qA' qB' =
      ∑ bA : Bool, ∑ bB : Bool,
        uA (qA.val.testBit j.val) bA * uB (qB.val.testBit j.val) bB * bellAmpM m e (emb bA) (embB bB) := by
    calc ∑ qA' : Fin (2 ^ m), ∑ qB' : Fin (2 ^ m), _
        = ∑ qA' ∈ Finset.univ.image emb, ∑ qB' : Fin (2 ^ m), _ := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun qA' _ hqA' => ?_
            refine Finset.sum_eq_zero fun qB' _ => ?_
            have hne : ¬ (∀ k : Fin m, k ≠ j → qA.val.testBit k.val = qA'.val.testBit k.val) := by
              intro hall; apply hqA'
              refine Finset.mem_image.mpr ⟨qA'.val.testBit j.val, Finset.mem_univ _, ?_⟩
              apply fin_eq_of_testBit; intro k; rw [hbitA]
              by_cases hk : k = j <;> simp [hk, hall]
            simp [singleQubitU, hne]
      _ = ∑ bA : Bool, ∑ qB' : Fin (2 ^ m),
            singleQubitU m j uA qA (emb bA) * singleQubitU m j uB qB qB' * bellAmpM m e (emb bA) qB' :=
            Finset.sum_image fun x _ y _ h => hinjA h
      _ = ∑ bA : Bool, ∑ qB' ∈ Finset.univ.image embB, _ := by
            refine Finset.sum_congr rfl fun bA _ => ?_
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun qB' _ hqB' => ?_
            have hne : ¬ (∀ k : Fin m, k ≠ j → qB.val.testBit k.val = qB'.val.testBit k.val) := by
              intro hall; apply hqB'
              refine Finset.mem_image.mpr ⟨qB'.val.testBit j.val, Finset.mem_univ _, ?_⟩
              apply fin_eq_of_testBit; intro k; rw [hbitB]
              by_cases hk : k = j <;> simp [hk, hall]
            simp [singleQubitU, hne]
      _ = _ := by
            refine Finset.sum_congr rfl fun bA _ => ?_
            rw [Finset.sum_image fun x _ y _ h => hinjB h]
            refine Finset.sum_congr rfl fun bB _ => ?_
            have hokA : ∀ k : Fin m, k ≠ j → qA.val.testBit k.val = (emb bA).val.testBit k.val :=
              fun k hk => by rw [hbitA]; simp [hk]
            have hokB : ∀ k : Fin m, k ≠ j → qB.val.testBit k.val = (embB bB).val.testBit k.val :=
              fun k hk => by rw [hbitB]; simp [hk]
            simp only [singleQubitU, if_pos hokA, if_pos hokB]
            simp [hbitA, hbitB]
  rw [hredA]
  set rest := ∏ k ∈ Finset.univ.erase j, bellAmp1 (e k) (qA.val.testBit k.val) (qB.val.testBit k.val)
  have hfac : ∀ bA bB : Bool, bellAmpM m e (emb bA) (embB bB) = bellAmp1 (e j) bA bB * rest := by
    intro bA bB; unfold bellAmpM
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp [hbitA, hbitB]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [hbitA, hbitB, hkj]
  simp_rw [hfac, ← mul_assoc]
  calc ∑ bA : Bool, ∑ bB : Bool, uA (qA.val.testBit j.val) bA * uB (qB.val.testBit j.val) bB *
          bellAmp1 (e j) bA bB * rest
      = (∑ bA : Bool, ∑ bB : Bool, uA (qA.val.testBit j.val) bA * uB (qB.val.testBit j.val) bB *
          bellAmp1 (e j) bA bB) * rest := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    _ = ph1 (e j) * (bellAmp1 (act1 (e j)) (qA.val.testBit j.val) (qB.val.testBit j.val) * rest) := by
          rw [h1]; ring
    _ = ph1 (e j) * bellAmpM m (Function.update e j (act1 (e j))) qA qB := by
          congr 1; unfold bellAmpM
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun k hk => by
            simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]

def cnotPerm {m : ℕ} (i j : Fin m) (hne : i ≠ j) : Fin (2 ^ m) ≃ Fin (2 ^ m) :=
  let f : Fin (2 ^ m) → Fin (2 ^ m) := fun q =>
    bitsEquivFinPow m (Function.update (fun k => q.val.testBit k.val) j
      (xor (q.val.testBit j.val) (q.val.testBit i.val)))
  Equiv.ofBijective f (Function.Involutive.bijective fun q => by
    apply fin_eq_of_testBit; intro k
    simp only [f, bitsEquivFinPow_testBit]
    by_cases hkj : k = j
    · subst hkj
      simp only [Function.update_self, Function.update_of_ne hne]
      cases q.val.testBit k.val <;> cases q.val.testBit i.val <;> rfl
    · simp [hkj])

def cnotU {m : ℕ} (i j : Fin m) (hne : i ≠ j) (qOut qIn : Fin (2 ^ m)) : ℂ :=
  if qOut = cnotPerm i j hne qIn then 1 else 0

lemma cnotU_unitary {m : ℕ} (i j : Fin m) (hne : i ≠ j) (a b : Fin (2 ^ m)) :
    ∑ q : Fin (2 ^ m), star (cnotU i j hne q a) * cnotU i j hne q b = if a = b then 1 else 0 := by
  rw [Finset.sum_eq_single (cnotPerm i j hne a)]
  · simp only [cnotU, ↓reduceIte, map_one, one_mul]
    by_cases h : a = b
    · subst h; simp
    · simp [h, (cnotPerm i j hne).injective.ne h]
  · intro q _ hq; simp [cnotU, hq]
  · intro h; exact (h (Finset.mem_univ _)).elim

private def bellNum (p : P1) (qa qb : Bool) : ℤ :=
  if qb = xor qa p.1 then (if qa && p.2 then -1 else 1) else 0

private lemma bellAmp1_eq_num (p : P1) (qa qb : Bool) :
    bellAmp1 p qa qb = (bellNum p qa qb : ℂ) / (Real.sqrt 2 : ℂ) := by
  unfold bellAmp1 bellNum; split_ifs <;> simp

private lemma bellNum_cnot_aux : ∀ (pi pj : P1) (ai bi aj bj : Bool),
    bellNum pi ai bi * bellNum pj (xor aj ai) (xor bj bi) =
    bellNum (pi.1, xor pi.2 pj.2) ai bi * bellNum (xor pj.1 pi.1, pj.2) aj bj := by
  decide

lemma cnotU_bell {m : ℕ} (i j : Fin m) (hne : i ≠ j) (e : Vec m) (qA qB : Fin (2 ^ m)) :
    ∑ qA' : Fin (2 ^ m), ∑ qB' : Fin (2 ^ m),
      cnotU i j hne qA qA' * cnotU i j hne qB qB' * bellAmpM m e qA' qB' =
    1 * bellAmpM m (gateAct1 (.cnot i j hne) e) qA qB := by
  let p := cnotPerm i j hne
  have hinv : ∀ q, p (p q) = q := fun q => by
    apply fin_eq_of_testBit; intro k
    simp only [p, cnotPerm, Equiv.ofBijective_apply, bitsEquivFinPow_testBit]
    by_cases hkj : k = j
    · subst hkj
      simp only [Function.update_self, Function.update_of_ne hne]
      cases q.val.testBit k.val <;> cases q.val.testBit i.val <;> rfl
    · simp [hkj]
  rw [Finset.sum_eq_single (p qA)]
  · rw [Finset.sum_eq_single (p qB)]
    · have hA : cnotU i j hne qA (p qA) = 1 := by
        simp only [cnotU]; exact if_pos (by change qA = p (p qA); exact (hinv qA).symm)
      have hB : cnotU i j hne qB (p qB) = 1 := by
        simp only [cnotU]; exact if_pos (by change qB = p (p qB); exact (hinv qB).symm)
      rw [hA, hB, one_mul, one_mul, one_mul]
      have hbit : ∀ q (k : Fin m), (p q).val.testBit k.val =
          if k = j then xor (q.val.testBit j.val) (q.val.testBit i.val) else q.val.testBit k.val := by
        intro q k
        simp only [p, cnotPerm, Equiv.ofBijective_apply, bitsEquivFinPow_testBit]
        by_cases hk : k = j <;> simp [hk]
      unfold bellAmpM
      have hsplit : ∀ f : Fin m → ℂ, ∏ k : Fin m, f k =
          f i * f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k := by
        intro f
        rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
        have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) f hmem, mul_assoc]
      rw [hsplit, hsplit]
      congr 1
      · simp only [hbit, hne, ↓reduceIte, gateAct1, Function.update_self,
          Function.update_of_ne hne]
        simp only [bellAmp1_eq_num]
        rw [div_mul_div_comm, div_mul_div_comm]
        congr 1
        exact_mod_cast bellNum_cnot_aux (e i) (e j)
          (qA.val.testBit i.val) (qB.val.testBit i.val)
          (qA.val.testBit j.val) (qB.val.testBit j.val)
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hbit, hkj, hki, gateAct1]
    · intro qB' _ hqB'
      have : cnotU i j hne qB qB' = 0 := by
        simp only [cnotU]; exact if_neg (fun h => hqB' (by change qB = p qB' at h; rw [h, hinv]))
      rw [this, mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro qA' _ hqA'
    refine Finset.sum_eq_zero fun qB' _ => ?_
    have : cnotU i j hne qA qA' = 0 := by
      simp only [cnotU]; exact if_neg (fun h => hqA' (by change qA = p qA' at h; rw [h, hinv]))
    rw [this, zero_mul, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

def gateSeqCont {m : ℕ} (t : ℝ) (seq : List (ElemGate m)) : (Amplitude → ℝ) → Amplitude → ℝ :=
  match seq with
  | [] => fun k ψ => k ψ
  | g :: gs =>
      let pair : (Fin (2 ^ m) → Fin (2 ^ m) → ℂ) × (Fin (2 ^ m) → Fin (2 ^ m) → ℂ) :=
        match g with
        | .had j => (singleQubitU m j h1, singleQubitU m j h1)
        | .phase j => (singleQubitU m j s1, singleQubitU m j s1Star)
        | .cnot i j hne => (cnotU i j hne, cnotU i j hne)
      fun k ψ =>
        match g with
        | .had j =>
            let hU := singleQubitU_unitary m j h1 h1_unitary
            ∑' r1, ∑' r2, gateSeqCont t gs k
              (onBob (qubitUnitaryInst m (singleQubitU m j h1) hU) r2
                (onAlice (qubitUnitaryInst m (singleQubitU m j h1) hU) r1 ψ))
        | .phase j =>
            let hUA := singleQubitU_unitary m j s1 s1_unitary
            let hUB := singleQubitU_unitary m j s1Star s1Star_unitary
            ∑' r1, ∑' r2, gateSeqCont t gs k
              (onBob (qubitUnitaryInst m (singleQubitU m j s1Star) hUB) r2
                (onAlice (qubitUnitaryInst m (singleQubitU m j s1) hUA) r1 ψ))
        | .cnot i j hne =>
            let hU := cnotU_unitary i j hne
            ∑' r1, ∑' r2, gateSeqCont t gs k
              (onBob (qubitUnitaryInst m (cnotU i j hne) hU) r2
                (onAlice (qubitUnitaryInst m (cnotU i j hne) hU) r1 ψ))

def seqAct {m : ℕ} (seq : List (ElemGate m)) (e : Vec m) : Vec m :=
  match seq with
  | [] => e
  | g :: gs => seqAct gs (gateAct1 g e)

def seqPhase {m : ℕ} (seq : List (ElemGate m)) (e : Vec m) : ℂ :=
  match seq with
  | [] => 1
  | g :: gs => gatePhase1 g e * seqPhase gs (gateAct1 g e)

lemma seqAct_bij {m : ℕ} (seq : List (ElemGate m)) : Function.Bijective (seqAct seq) := by
  induction seq with
  | nil => exact Function.bijective_id
  | cons g gs ih => exact ih.comp (gateAct1_invol_or_bij g)

lemma seqAct_xor {m : ℕ} (seq : List (ElemGate m)) (e1 e2 : Vec m) :
    seqAct seq (xorVec e1 e2) = xorVec (seqAct seq e1) (seqAct seq e2) := by
  induction seq generalizing e1 e2 with
  | nil => rfl
  | cons g gs ih => simp [seqAct, gateAct1_xor, ih]

lemma seqAct_zero {m : ℕ} (seq : List (ElemGate m)) :
    seqAct seq (fun _ => (false, false)) = fun _ => (false, false) := by
  induction seq with
  | nil => rfl
  | cons g gs ih => simp [seqAct, gateAct1_zero, ih]

lemma seqAct_symp {m : ℕ} (seq : List (ElemGate m)) (u e : Vec m) :
    sympZ (seqAct seq u) (seqAct seq e) = sympZ u e := by
  induction seq generalizing u e with
  | nil => rfl
  | cons g gs ih => simp [seqAct, ih, gateAct1_symp]

lemma seqAct_append {m : ℕ} (s1 s2 : List (ElemGate m)) (e : Vec m) :
    seqAct (s1 ++ s2) e = seqAct s2 (seqAct s1 e) := by
  induction s1 generalizing e with
  | nil => rfl
  | cons g gs ih => simp [seqAct, ih]

lemma seqPhase_norm {m : ℕ} (seq : List (ElemGate m)) (e : Vec m) : ‖seqPhase seq e‖ = 1 := by
  induction seq generalizing e with
  | nil => simp [seqPhase]
  | cons g gs ih => simp [seqPhase, norm_mul, gatePhase1_norm, ih]

lemma protocolCont_gateSeq {m : ℕ} (t : ℝ) (seq : List (ElemGate m)) :
    ProtocolCont t 0 (gateSeqCont t seq) := by
  induction seq with
  | nil => exact ProtocolCont.finish
  | cons g gs ih =>
    cases g with
    | had j =>
      exact ProtocolCont.alice _ _ fun _ => ProtocolCont.bob _ _ fun _ => ih
    | phase j =>
      exact ProtocolCont.alice _ _ fun _ => ProtocolCont.bob _ _ fun _ => ih
    | cnot i j hne =>
      exact ProtocolCont.alice _ _ fun _ => ProtocolCont.bob _ _ fun _ => ih

lemma gateSeqCont_apply {m : ℕ} (t : ℝ) (seq : List (ElemGate m))
    {k : Amplitude → ℝ} (hk0 : k (fun _ _ => 0) = 0) (ψ : Amplitude) :
    ∃ ψ' : Amplitude,
      gateSeqCont t seq k ψ = k ψ' ∧
      (∀ e : Vec m, bellSliceM m ψ' (seqAct seq e) =
        fun rA rB => seqPhase seq e * bellSliceM m ψ e rA rB) ∧
      normSqE ψ' = normSqE ψ := by
  induction seq generalizing ψ with
  | nil => exact ⟨ψ, rfl, fun e => by ext rA rB; simp [seqAct, seqPhase], rfl⟩
  | cons g gs ih =>
    have hstep : ∃ (UA UB : Fin (2 ^ m) → Fin (2 ^ m) → ℂ) (hUA : _) (hUB : _),
        (gateSeqCont t (g :: gs) k ψ =
          ∑' r1, ∑' r2, gateSeqCont t gs k
            (onBob (qubitUnitaryInst m UB hUB) r2 (onAlice (qubitUnitaryInst m UA hUA) r1 ψ))) ∧
        (∀ e qA qB, ∑ qA' : Fin (2 ^ m), ∑ qB' : Fin (2 ^ m),
          UA qA qA' * UB qB qB' * bellAmpM m e qA' qB' =
          gatePhase1 g e * bellAmpM m (gateAct1 g e) qA qB) := by
      cases g with
      | had j =>
        exact ⟨singleQubitU m j h1, singleQubitU m j h1,
          singleQubitU_unitary m j h1 h1_unitary, singleQubitU_unitary m j h1 h1_unitary,
          rfl, fun e qA qB => singleQubitU_bell m j h1 h1 _ _ h1_bell e qA qB⟩
      | phase j =>
        exact ⟨singleQubitU m j s1, singleQubitU m j s1Star,
          singleQubitU_unitary m j s1 s1_unitary, singleQubitU_unitary m j s1Star s1Star_unitary,
          rfl, fun e qA qB => singleQubitU_bell m j s1 s1Star _ _ s1_bell e qA qB⟩
      | cnot i j hne =>
        exact ⟨cnotU i j hne, cnotU i j hne,
          cnotU_unitary i j hne, cnotU_unitary i j hne,
          rfl, fun e qA qB => cnotU_bell i j hne e qA qB⟩
    obtain ⟨UA, UB, hUA, hUB, hdef, hact⟩ := hstep
    let ψ1 := onBob (qubitUnitaryInst m UB hUB) 0 (onAlice (qubitUnitaryInst m UA hUA) 0 ψ)
    have hgs0 : gateSeqCont t gs k (fun _ _ => 0) = 0 := (protocolCont_gateSeq t gs).zero hk0
    have heq_sum : gateSeqCont t (g :: gs) k ψ = gateSeqCont t gs k ψ1 := by
      rw [hdef, tsum_eq_single 0]
      · rw [tsum_eq_single 0]
        intro r2 hr2
        rw [onBob_qubitUnitaryInst_ne_zero m UB hUB r2 hr2, hgs0]
      · intro r1 hr1
        have : ∀ r2, onBob (qubitUnitaryInst m UB hUB) r2
            (onAlice (qubitUnitaryInst m UA hUA) r1 ψ) = fun _ _ => 0 := by
          intro r2; rw [onAlice_qubitUnitaryInst_ne_zero m UA hUA r1 hr1]
          ext a b; simp [onBob]
        simp [this, hgs0]
    obtain ⟨ψ', hψ'_eq, hψ'_slice, hψ'_norm⟩ := ih ψ1
    refine ⟨ψ', heq_sum.trans hψ'_eq, ?_, ?_⟩
    · intro e
      have hbij := gateAct1_invol_or_bij g
      let eq1 := Equiv.ofBijective (gateAct1 g) hbij
      have h1 := bellSliceM_bilateral_unitary m UA UB hUA hUB (gateAct1 g) (gatePhase1 g) hact hbij ψ (gateAct1 g e)
      have hsymm : eq1.symm (gateAct1 g e) = e := eq1.symm_apply_apply e
      change bellSliceM m ψ' (seqAct gs (gateAct1 g e)) = _
      rw [hψ'_slice (gateAct1 g e)]
      ext rA rB
      have hb := congrFun (congrFun h1 rA) rB
      change bellSliceM m ψ1 (gateAct1 g e) rA rB =
        gatePhase1 g (eq1.symm (gateAct1 g e)) * bellSliceM m ψ (eq1.symm (gateAct1 g e)) rA rB at hb
      rw [hsymm] at hb
      rw [hb]; simp [seqPhase]; ring
    · rw [hψ'_norm]
      have h1 : ∑ e : Vec m, normSqE (bellSliceM m ψ1 (gateAct1 g e)) =
          ∑ e : Vec m, normSqE (bellSliceM m ψ e) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        have hbij := gateAct1_invol_or_bij g
        let eq1 := Equiv.ofBijective (gateAct1 g) hbij
        have hb := bellSliceM_bilateral_unitary m UA UB hUA hUB (gateAct1 g) (gatePhase1 g) hact hbij ψ (gateAct1 g e)
        have hsymm : eq1.symm (gateAct1 g e) = e := eq1.symm_apply_apply e
        have heq_a : bellSliceM m ψ1 (gateAct1 g e) = fun rA rB => gatePhase1 g e * bellSliceM m ψ e rA rB := by
          ext rA rB; have := congrFun (congrFun hb rA) rB
          change _ = gatePhase1 g (eq1.symm (gateAct1 g e)) * _ at this
          rw [hsymm] at this; exact this
        rw [heq_a, normSqE_smul, ← ofReal_norm, gatePhase1_norm]; simp
      have h2 : ∑ e : Vec m, normSqE (bellSliceM m ψ1 (gateAct1 g e)) = normSqE ψ1 := by
        change ∑ e : Vec m, normSqE (bellSliceM m ψ1 (Equiv.ofBijective (gateAct1 g) (gateAct1_invol_or_bij g) e)) = _
        rw [(Equiv.ofBijective (gateAct1 g) (gateAct1_invol_or_bij g)).sum_comp
          (fun e => normSqE (bellSliceM m ψ1 e))]
        exact bellSliceM_sum_normSqE m ψ1
      rw [← h2, h1, bellSliceM_sum_normSqE m ψ]

/-! ### 18. Clifford transitivity & probabilistic existence of a good Clifford -/

lemma exists_seq_map_to_z {m r : ℕ} (hr : r < m) (v : Vec m)
    (hsup : ∃ j : Fin m, j.val ≤ r ∧ v j ≠ (false, false))
    (hout : ∀ j : Fin m, r < j.val → v j = (false, false)) :
    ∃ seq : List (ElemGate m),
      (∀ g ∈ seq, match g with
        | .had j => j.val ≤ r
        | .phase j => j.val ≤ r
        | .cnot i j _ => i.val ≤ r ∧ j.val ≤ r) ∧
      seqAct seq v = Function.update (fun _ => (false, false)) ⟨r, hr⟩ (false, true) := by
  -- Step 1: on every j ≤ r with v j ≠ 0, map v j to (true, false) using I, H, or S.
  have hprep : ∃ s1 : List (ElemGate m),
      (∀ g ∈ s1, match g with
        | .had j => j.val ≤ r | .phase j => j.val ≤ r | .cnot i j _ => i.val ≤ r ∧ j.val ≤ r) ∧
      (∀ j : Fin m, j.val ≤ r → seqAct s1 v j = if v j = (false, false) then (false, false) else (true, false)) ∧
      (∀ j : Fin m, r < j.val → seqAct s1 v j = (false, false)) := by
    have hfin : ∀ S : Finset (Fin m), (∀ j ∈ S, j.val ≤ r) →
        ∃ s1 : List (ElemGate m),
          (∀ g ∈ s1, match g with
            | .had j => j.val ≤ r | .phase j => j.val ≤ r | .cnot i j _ => i.val ≤ r ∧ j.val ≤ r) ∧
          (∀ j ∈ S, seqAct s1 v j = if v j = (false, false) then (false, false) else (true, false)) ∧
          (∀ j : Fin m, j ∉ S → seqAct s1 v j = v j) := by
      intro S hS
      induction S using Finset.induction with
      | empty => exact ⟨[], by simp, by simp, fun _ _ => rfl⟩
      | @insert a S ha ih =>
        obtain ⟨s1, hs1_b, hs1_in, hs1_out⟩ := ih fun j hj => hS j (Finset.mem_insert_of_mem hj)
        have har : a.val ≤ r := hS a (Finset.mem_insert_self a S)
        have hga : ∃ g : List (ElemGate m),
            (∀ x ∈ g, match x with
              | .had j => j.val ≤ r | .phase j => j.val ≤ r | .cnot i j _ => i.val ≤ r ∧ j.val ≤ r) ∧
            seqAct g (seqAct s1 v) a = (if v a = (false, false) then (false, false) else (true, false)) ∧
            (∀ j : Fin m, j ≠ a → seqAct g (seqAct s1 v) j = seqAct s1 v j) := by
          rw [← hs1_out a ha] at *
          rcases hva : v a with ⟨x, z⟩
          cases x <;> cases z
          · exact ⟨[], by simp, by simp [seqAct, hs1_out a ha, hva], fun _ _ => rfl⟩
          · exact ⟨[.had a], by simpa, by simp [seqAct, gateAct1, hs1_out a ha, hva],
              fun j hj => by simp [seqAct, gateAct1, hj]⟩
          · exact ⟨[], by simp, by simp [seqAct, hs1_out a ha, hva], fun _ _ => rfl⟩
          · exact ⟨[.phase a], by simpa, by simp [seqAct, gateAct1, hs1_out a ha, hva],
              fun j hj => by simp [seqAct, gateAct1, hj]⟩
        obtain ⟨g, hg_b, hg_a, hg_o⟩ := hga
        refine ⟨s1 ++ g, fun x hx => ?_, fun j hj => ?_, fun j hj => ?_⟩
        · rcases List.mem_append.mp hx with h | h
          · exact hs1_b x h
          · exact hg_b x h
        · rw [seqAct_append]
          rcases Finset.mem_insert.mp hj with rfl | hmem
          · exact hg_a
          · rw [hg_o j (fun h => ha (h ▸ hmem))]; exact hs1_in j hmem
        · rw [seqAct_append]
          have hja : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self a S)
          have hjS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
          rw [hg_o j hja, hs1_out j hjS]
    let S := Finset.univ.filter (fun j : Fin m => j.val ≤ r)
    obtain ⟨s1, hs1_b, hs1_in, hs1_out⟩ := hfin S (fun j hj => (Finset.mem_filter.mp hj).2)
    refine ⟨s1, hs1_b, fun j hj => hs1_in j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩),
      fun j hj => by rw [hs1_out j (by simp [S, hj.not_ge]), hout j hj]⟩
  obtain ⟨s1, hs1_b, hs1_in, hs1_out⟩ := hprep
  set v1 := seqAct s1 v
  obtain ⟨j0, hj0r, hj0ne⟩ := hsup
  have hv1_j0 : v1 j0 = (true, false) := by rw [hs1_in j0 hj0r]; simp [hj0ne]
  have hv1_z : ∀ j : Fin m, (v1 j).2 = false := by
    intro j
    by_cases hj : j.val ≤ r
    · rw [hs1_in j hj]; split_ifs <;> rfl
    · rw [hs1_out j (by omega)]
  -- Step 2: swap j0 with r_fin if j0 ≠ r_fin (3 CNOTs!)
  let rf : Fin m := ⟨r, hr⟩
  have hswap : ∃ s2 : List (ElemGate m),
      (∀ g ∈ s2, match g with
        | .had j => j.val ≤ r | .phase j => j.val ≤ r | .cnot i j _ => i.val ≤ r ∧ j.val ≤ r) ∧
      seqAct s2 v1 rf = (true, false) ∧
      (∀ j : Fin m, (seqAct s2 v1 j).2 = false) ∧
      (∀ j : Fin m, r < j.val → seqAct s2 v1 j = (false, false)) := by
    by_cases heq : j0 = rf
    · subst heq; exact ⟨[], by simp, hv1_j0, hv1_z, hs1_out⟩
    · let s2 : List (ElemGate m) := [.cnot j0 rf heq, .cnot rf j0 (Ne.symm heq), .cnot j0 rf heq]
      refine ⟨s2, ?_, ?_, ?_, ?_⟩
      · intro g hg; simp [s2] at hg
        rcases hg with rfl | rfl | rfl
        · exact ⟨hj0r, le_rfl⟩
        · exact ⟨le_rfl, hj0r⟩
        · exact ⟨hj0r, le_rfl⟩
      · simp [s2, seqAct, gateAct1, heq, Ne.symm heq, hv1_j0, hv1_z rf]
      · intro j
        by_cases hjr : j = rf
        · subst hjr; simp [s2, seqAct, gateAct1, heq, Ne.symm heq, hv1_j0, hv1_z rf]
        · by_cases hjj : j = j0
          · subst hjj; simp [s2, seqAct, gateAct1, heq, Ne.symm heq, hv1_j0, hv1_z rf]
          · simp [s2, seqAct, gateAct1, hjr, hjj, hv1_z j]
      · intro j hj
        have hjr : j ≠ rf := fun h => by subst h; simp [rf] at hj
        have hjj : j ≠ j0 := fun h => by subst h; omega
        simp [s2, seqAct, gateAct1, hjr, hjj, hs1_out j hj]
  obtain ⟨s2, hs2_b, hs2_rf, hs2_z, hs2_out⟩ := hswap
  set v2 := seqAct s2 v1
  -- Step 3: clear every j < r with (v2 j).1 = true using CNOT rf j!
  have hclear : ∀ S : Finset (Fin m), (∀ j ∈ S, j.val < r) →
      ∃ s3 : List (ElemGate m),
        (∀ g ∈ s3, match g with
          | .had j => j.val ≤ r | .phase j => j.val ≤ r | .cnot i j _ => i.val ≤ r ∧ j.val ≤ r) ∧
        seqAct s3 v2 rf = (true, false) ∧
        (∀ j ∈ S, seqAct s3 v2 j = (false, false)) ∧
        (∀ j : Fin m, j ∉ S → seqAct s3 v2 j = v2 j) := by
    intro S hS
    induction S using Finset.induction with
    | empty => exact ⟨[], by simp, hs2_rf, by simp, fun _ _ => rfl⟩
    | @insert a S ha ih =>
      obtain ⟨s3, hs3_b, hs3_rf, hs3_in, hs3_out⟩ := ih fun j hj => hS j (Finset.mem_insert_of_mem hj)
      have har : a.val < r := hS a (Finset.mem_insert_self a S)
      have hne : rf ≠ a := fun h => by have := congrArg Fin.val h; simp [rf] at this; omega
      have hva_z : (seqAct s3 v2 a).2 = false := by rw [hs3_out a ha]; exact hs2_z a
      by_cases hva_x : (seqAct s3 v2 a).1 = true
      · have hva : seqAct s3 v2 a = (true, false) := Prod.ext hva_x hva_z
        refine ⟨s3 ++ [.cnot rf a hne], ?_, ?_, ?_, ?_⟩
        · intro g hg; rcases List.mem_append.mp hg with h | h
          · exact hs3_b g h
          · simp at h; subst h; exact ⟨le_rfl, har.le⟩
        · rw [seqAct_append]; simp [seqAct, gateAct1, hne, hs3_rf, hva]
        · intro j hj; rw [seqAct_append]
          rcases Finset.mem_insert.mp hj with rfl | hmem
          · simp [seqAct, gateAct1, hne, hs3_rf, hva]
          · have hja : j ≠ a := fun h => ha (h ▸ hmem)
            have hjrf : j ≠ rf := fun h => by
              have := hS j (Finset.mem_insert_of_mem hmem)
              subst h; simp [rf] at this
            simp [seqAct, gateAct1, hja, hjrf, hs3_in j hmem]
        · intro j hj; rw [seqAct_append]
          have hja : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self a S)
          have hjS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
          by_cases hjrf : j = rf
          · subst hjrf
            exact (by simp [seqAct, gateAct1, hne, hs3_rf, hva] :
              seqAct [.cnot rf a hne] (seqAct s3 v2) rf = (true, false)).trans
              (hs3_rf.symm.trans (hs3_out rf hjS))
          · simp [seqAct, gateAct1, hja, hjrf, hs3_out j hjS]
      · have hva : seqAct s3 v2 a = (false, false) := Prod.ext (Bool.eq_false_iff.mpr hva_x) hva_z
        refine ⟨s3, hs3_b, hs3_rf, ?_, ?_⟩
        · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hmem
          · exact hva
          · exact hs3_in j hmem
        · intro j hj; exact hs3_out j (fun h => hj (Finset.mem_insert_of_mem h))
  let Slt := Finset.univ.filter (fun j : Fin m => j.val < r)
  obtain ⟨s3, hs3_b, hs3_rf, hs3_in, hs3_out⟩ := hclear Slt (fun j hj => (Finset.mem_filter.mp hj).2)
  refine ⟨s1 ++ s2 ++ s3 ++ [.had rf], ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with ((h | h) | h) | rfl
    · exact hs1_b g h
    · exact hs2_b g h
    · exact hs3_b g h
    · exact le_rfl
  · rw [seqAct_append, seqAct_append, seqAct_append]
    funext j
    by_cases hjrf : j = rf
    · subst hjrf
      change seqAct [.had rf] (seqAct s3 v2) rf = Function.update (fun _ => (false, false)) rf (false, true) rf
      rw [Function.update_self]
      simp [seqAct, gateAct1, hs3_rf]
    · simp only [seqAct, gateAct1]
      rw [Function.update_of_ne hjrf, Function.update_of_ne hjrf]
      by_cases hlt : j.val < r
      · exact hs3_in j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      · have hgt : r < j.val := by have : j.val ≠ r := fun h => hjrf (Fin.ext h); omega
        rw [hs3_out j (by simp [Slt, hlt]), hs2_out j hgt]

lemma card_symp_zero_non_self {m : ℕ} (d : Vec m) (hd : d ≠ fun _ => (false, false)) :
    2 * (Finset.univ.filter (fun v : Vec m =>
      v ≠ (fun _ => (false, false)) ∧ v ≠ d ∧ sympZ v d = 0)).card ≤
    (Finset.univ.filter (fun v : Vec m => v ≠ (fun _ => (false, false)))).card := by
  let S0 := Finset.univ.filter (fun v : Vec m => sympZ v d = 0)
  let S1 := Finset.univ.filter (fun v : Vec m => sympZ v d = 1)
  have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; exact (by decide : (0 : ZMod 2) ≠ 1) h1
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext v; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact iff_of_true (h2 (sympZ v d)) trivial
  have hex : ∃ w : Vec m, sympZ w d = 1 := by
    have : ∃ j : Fin m, d j ≠ (false, false) := by
      by_contra hall; push Not at hall; exact hd (funext hall)
    obtain ⟨j, hj⟩ := this
    refine ⟨Function.update (fun _ => (false, false)) j
      (if (d j).2 then (true, false) else (false, true)), ?_⟩
    unfold sympZ
    rw [Finset.sum_eq_single j]
    · simp only [Function.update_self]
      rcases hd' : d j with ⟨x, z⟩; rw [hd'] at hj
      cases x <;> cases z <;> simp [symp1Z] at hj ⊢
    · intro k _ hk; simp [Function.update_of_ne hk, symp1Z]
    · intro h; exact (h (Finset.mem_univ _)).elim
  obtain ⟨w, hw⟩ := hex
  have hcard_eq : S0.card = S1.card := by
    refine Finset.card_bij (fun v _ => xorVec v w) ?_ ?_ ?_
    · intro v hv; simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [sympZ_comm, sympZ_xor_right, sympZ_comm d v, sympZ_comm d w, hv, hw]; decide
    · intro v1 _ v2 _ h
      have := congrArg (fun x => xorVec x w) h
      have hz : ∀ x : Vec m, xorVec (xorVec x w) w = x := fun x => by
        funext j; simp [xorVec, xorP1_assoc, xorP1_self, xorP1_zero_right]
      simpa [hz] using this
    · intro v hv; refine ⟨xorVec v w, ?_, ?_⟩
      · simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [sympZ_comm, sympZ_xor_right, sympZ_comm d v, sympZ_comm d w, hv, hw]; decide
      · funext j; simp [xorVec, xorP1_assoc, xorP1_self, xorP1_zero_right]
  have htot : S0.card + S1.card = Fintype.card (Vec m) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsub : (Finset.univ.filter (fun v : Vec m =>
      v ≠ (fun _ => (false, false)) ∧ v ≠ d ∧ sympZ v d = 0)).card + 2 ≤ S0.card := by
    have h0mem : (fun _ : Fin m => (false, false)) ∈ S0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sympZ, symp1Z]⟩
    have hdmem : d ∈ S0 := by simp [S0, sympZ_self]
    have hsub' : Finset.univ.filter (fun v : Vec m =>
        v ≠ (fun _ => (false, false)) ∧ v ≠ d ∧ sympZ v d = 0) ⊆
        (S0.erase (fun _ => (false, false))).erase d := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S0] at hv ⊢
      exact ⟨hv.2.1, hv.1, hv.2.2⟩
    have hc1 := Finset.card_le_card hsub'
    have hc2 : ((S0.erase (fun _ => (false, false))).erase d).card = S0.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hd, hdmem⟩),
          Finset.card_erase_of_mem h0mem]; omega
    have hge2 : 2 ≤ S0.card := by
      have : ({(fun _ : Fin m => (false, false)), d} : Finset (Vec m)) ⊆ S0 := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      calc 2 = ({(fun _ : Fin m => (false, false)), d} : Finset (Vec m)).card :=
            (Finset.card_pair hd.symm).symm
        _ ≤ S0.card := Finset.card_le_card this
    omega
  have hall : (Finset.univ.filter (fun v : Vec m => v ≠ (fun _ => (false, false)))).card + 1 =
      Fintype.card (Vec m) := by
    have : Finset.univ.filter (fun v : Vec m => v ≠ (fun _ => (false, false))) =
        Finset.univ.erase (fun _ => (false, false)) := by ext v; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have : 0 < Fintype.card (Vec m) := Fintype.card_pos
    omega
  omega

def isBadDiff {m : ℕ} (k : ℕ) (d' : Vec m) : Prop :=
  (∀ j : Fin m, k ≤ j.val → (d' j).1 = false) ∧
  (∃ j : Fin m, j.val < k ∧ d' j ≠ (false, false))

lemma exists_good_clifford {m : ℕ} (s : ℕ) (hs : s ≤ m)
    (W : Vec m → ℝ) (hW_nn : ∀ d, 0 ≤ W d) :
    ∃ seq : List (ElemGate m),
      (2 ^ s : ℝ) * (∑ d : Vec m, if isBadDiff (m - s) (seqAct seq d) then W d else 0) ≤
        ∑ d : Vec m, if d ≠ (fun _ => (false, false)) then W d else 0 := by
  induction s with
  | zero =>
    refine ⟨[], ?_⟩
    simp only [pow_zero, one_mul, Nat.sub_zero, seqAct]
    refine Finset.sum_le_sum fun d _ => ?_
    by_cases hb : isBadDiff m d
    · have hne : d ≠ fun _ => (false, false) := by
        rcases hb with ⟨_, ⟨j, _, hj⟩⟩
        intro h; exact hj (congrFun h j)
      simp [hb, hne]
    · by_cases hne : d ≠ fun _ => (false, false) <;> simp [hb, hne, hW_nn d]
  | succ s ih =>
    have hs' : s ≤ m := by omega
    obtain ⟨seq, hseq⟩ := ih hs'
    let r : ℕ := m - (s + 1)
    have hr : r < m := by omega
    let rf : Fin m := ⟨r, hr⟩
    -- Nonzero vectors supported on coordinates ≤ r
    let V : Finset (Vec m) := Finset.univ.filter fun v =>
      v ≠ (fun _ => (false, false)) ∧ (∀ j : Fin m, r < j.val → v j = (false, false))
    have hV_nonempty : V.Nonempty := by
      refine ⟨Function.update (fun _ => (false, false)) rf (false, true), ?_⟩
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => by have := congrFun h rf; simp at this, fun j hj => ?_⟩
      have : j ≠ rf := fun h => by subst h; simp [rf] at hj
      simp [this]
    -- For each v ∈ V, pick seq_v supported on ≤ r mapping v ↦ e_{z, rf}
    have hpick : ∀ v ∈ V, ∃ sv : List (ElemGate m),
        (∀ g ∈ sv, match g with
          | .had j => j.val ≤ r | .phase j => j.val ≤ r | .cnot i j _ => i.val ≤ r ∧ j.val ≤ r) ∧
        seqAct sv v = Function.update (fun _ => (false, false)) rf (false, true) := by
      intro v hv
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hsup : ∃ j : Fin m, j.val ≤ r ∧ v j ≠ (false, false) := by
        by_contra hall; push Not at hall; apply hv.1; funext j
        by_cases hj : j.val ≤ r
        · exact hall j hj
        · exact hv.2 j (by omega)
      exact exists_seq_map_to_z hr v hsup hv.2
    choose sv hsv_b hsv_eq using fun v : {x // x ∈ V} => hpick v.1 v.2
    -- Show average over v ∈ V shrinks bad weight by ≥ 2!
    let badVal : {x // x ∈ V} → ℝ := fun v =>
      ∑ d : Vec m, if isBadDiff r (seqAct (seq ++ sv v) d) then W d else 0
    have hstep_avg : 2 * (∑ v : {x // x ∈ V}, badVal v) ≤
        (V.card : ℝ) * (∑ d : Vec m, if isBadDiff (m - s) (seqAct seq d) then W d else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      dsimp only [badVal]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ d : Vec m,
          ∑ v : {x // x ∈ V}, 2 * (if isBadDiff r (seqAct (seq ++ sv v) d) then W d else 0) ≤
          (V.card : ℝ) * (if isBadDiff (m - s) (seqAct seq d) then W d else 0) := by
        intro d
        set d' := seqAct seq d
        have hpres : ∀ (v : {x // x ∈ V}) (j : Fin m), r < j.val → seqAct (sv v) d' j = d' j := by
          intro v j hj
          have : ∀ (ls : List (ElemGate m)) (u : Vec m),
              (∀ g ∈ ls, match g with
                | .had a => a.val ≤ r | .phase a => a.val ≤ r | .cnot i a _ => i.val ≤ r ∧ a.val ≤ r) →
              seqAct ls u j = u j := by
            intro ls; induction ls with
            | nil => intros; rfl
            | cons g gs ihg =>
              intro u hb
              rw [seqAct, ihg _ (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
              have hg := hb g List.mem_cons_self
              cases g with
              | had a => simp [gateAct1, show j ≠ a by intro h; subst h; omega]
              | phase a => simp [gateAct1, show j ≠ a by intro h; subst h; omega]
              | cnot i a _ =>
                simp [gateAct1, show j ≠ i by intro h; subst h; omega,
                  show j ≠ a by intro h; subst h; omega]
          exact this (sv v) d' (hsv_b v)
        by_cases hbad_prev : isBadDiff (m - s) d'
        · -- Restrict d' to coordinates ≤ r: nonzero!
          let d0 : Vec (r + 1) := fun j => d' ⟨j.val, by omega⟩
          have hd0_ne : d0 ≠ fun _ => (false, false) := by
            rcases hbad_prev with ⟨_, ⟨j, hj, hjne⟩⟩
            intro h; apply hjne
            have hjr : j.val < r + 1 := by omega
            have := congrFun h ⟨j.val, hjr⟩
            exact this
          -- Count v ∈ V with isBadDiff r (seqAct (sv v) d')
          let goodV := V.filter fun v =>
            let v0 : Vec (r + 1) := fun j => v ⟨j.val, by omega⟩
            v0 ≠ (fun _ => (false, false)) ∧ v0 ≠ d0 ∧ sympZ v0 d0 = 0
          have hsub : ∀ v : {x // x ∈ V}, isBadDiff r (seqAct (sv v) d') → v.1 ∈ goodV := by
            intro v hbv
            have hv := (Finset.mem_filter.mp v.2).2
            let v0 : Vec (r + 1) := fun j => v.1 ⟨j.val, by omega⟩
            simp only [goodV, Finset.mem_filter]
            refine ⟨v.2, ?_, ?_, ?_⟩
            · intro h0; apply hv.1; funext j
              by_cases hj : j.val ≤ r
              · exact congrFun h0 ⟨j.val, by omega⟩
              · exact hv.2 j (by omega)
            · intro hvd
              rcases hbv with ⟨_, ⟨j, hj, hjne⟩⟩
              -- d' agrees with v.1 on ≤ r, so seqAct (sv v) d' = e_{z, rf}, zero on < r!
              have hagree : ∀ a : Fin m, a.val ≤ r → d' a = v.1 a := fun a ha =>
                (congrFun hvd ⟨a.val, by omega⟩).symm
              have hdiff_r : ∀ a : Fin m, (xorVec d' v.1) a = if r < a.val then d' a else (false, false) := by
                intro a; by_cases ha : r < a.val
                · simp [ha, xorVec, hv.2 a ha, xorP1_zero_right]
                · simp [ha, xorVec, hagree a (by omega)]
              have hsupp_out : ∀ a : Fin m, a.val ≤ r → seqAct (sv v) (xorVec d' v.1) a = (false, false) := by
                have : ∀ (ls : List (ElemGate m)) (u : Vec m),
                    (∀ g ∈ ls, match g with
                      | .had x => x.val ≤ r | .phase x => x.val ≤ r | .cnot i x _ => i.val ≤ r ∧ x.val ≤ r) →
                    (∀ a : Fin m, a.val ≤ r → u a = (false, false)) →
                    ∀ a : Fin m, a.val ≤ r → seqAct ls u a = (false, false) := by
                  intro ls; induction ls with
                  | nil => intro u _ hu; exact hu
                  | cons g gs ihg =>
                    intro u hb hu; rw [seqAct]; apply ihg _ (fun x hx => hb x (List.mem_cons_of_mem _ hx))
                    have hg := hb g List.mem_cons_self
                    intro a ha; cases g with
                    | had x =>
                      by_cases hax : a = x
                      · subst hax; simp [gateAct1, hu a ha]
                      · simp [gateAct1, hax, hu a ha]
                    | phase x =>
                      by_cases hax : a = x
                      · subst hax; simp [gateAct1, hu a ha]
                      · simp [gateAct1, hax, hu a ha]
                    | cnot i x _ =>
                      by_cases hax : a = x
                      · subst hax; simp [gateAct1, hu a ha, hu i hg.1]
                      · by_cases hai : a = i
                        · subst hai; simp [gateAct1, hax, hu a ha, hu x hg.2]
                        · simp [gateAct1, hax, hai, hu a ha]
                exact this (sv v) _ (hsv_b v) (fun a ha => by rw [hdiff_r a]; simp [ha.not_gt])
              have hzero := hsupp_out j hj.le
              rw [seqAct_xor, hsv_eq v] at hzero
              have hne_j : j ≠ rf := fun h => by have := congrArg Fin.val h; simp [rf] at this; omega
              simp [xorVec, Function.update_of_ne hne_j, xorP1_zero_right] at hzero
              exact hjne hzero
            · -- sympZ v0 d0 = sympZ v.1 d' = sympZ (e_{z, rf}) (seqAct (sv v) d') = (seqAct (sv v) d' rf).1 = false!
              have h1 : sympZ v0 d0 = sympZ v.1 d' := by
                unfold sympZ
                have hsplit : ∑ j : Fin m, symp1Z (v.1 j) (d' j) =
                    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ r), symp1Z (v.1 j) (d' j) := by
                  symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
                  simp [hv.2 j hj, symp1Z]
                rw [hsplit]
                refine Finset.sum_bij (fun (j : Fin (r + 1)) _ => (⟨j.val, by omega⟩ : Fin m))
                  (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, show j.val ≤ r by omega⟩)
                  (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun j hj => ⟨⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                  (fun _ _ => rfl)
              rw [h1, ← seqAct_symp (sv v) v.1 d', hsv_eq v]
              unfold sympZ
              rw [Finset.sum_eq_single rf]
              · simp [Function.update_self, symp1Z, hbv.1 rf le_rfl]
              · intro k _ hk; simp [Function.update_of_ne hk, symp1Z]
              · intro h; exact (h (Finset.mem_univ _)).elim
          -- Bijection V ≃ {v0 : Vec (r+1) // v0 ≠ 0}
          let restrict : Vec m → Vec (r + 1) := fun v j => v ⟨j.val, by omega⟩
          have hcard_V : V.card = (Finset.univ.filter (fun v0 : Vec (r + 1) => v0 ≠ fun _ => (false, false))).card := by
            refine Finset.card_bij (fun v _ => restrict v) ?_ ?_ ?_
            · intro v hv
              have hv' := (Finset.mem_filter.mp hv).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro h0; apply hv'.1; funext j
              by_cases hj : j.val ≤ r
              · exact congrFun h0 ⟨j.val, by omega⟩
              · exact hv'.2 j (by omega)
            · intro v1 hv1 v2 hv2 heq
              funext j
              by_cases hj : j.val ≤ r
              · exact congrFun heq ⟨j.val, by omega⟩
              · rw [(Finset.mem_filter.mp hv1).2.2 j (by omega),
                    (Finset.mem_filter.mp hv2).2.2 j (by omega)]
            · intro v0 hv0
              refine ⟨fun j => if h : j.val < r + 1 then v0 ⟨j.val, h⟩ else (false, false), ?_, ?_⟩
              · simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hv0 ⊢
                refine ⟨fun h => hv0 (funext fun j => by simpa [j.isLt] using congrFun h ⟨j.val, by omega⟩),
                  fun j hj => by simp [show ¬ j.val < r + 1 by omega]⟩
              · funext j; dsimp only [restrict]; rw [dif_pos j.isLt]
          have hcard_good : goodV.card ≤ (Finset.univ.filter (fun v0 : Vec (r + 1) =>
              v0 ≠ (fun _ => (false, false)) ∧ v0 ≠ d0 ∧ sympZ v0 d0 = 0)).card := by
            refine Finset.card_le_card_of_injOn restrict ?_ ?_
            · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
            · intro v1 hv1 v2 hv2 heq
              funext j
              by_cases hj : j.val ≤ r
              · exact congrFun heq ⟨j.val, by omega⟩
              · rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1).2.2 j (by omega),
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hv2).1).2.2 j (by omega)]
          have h2card : 2 * goodV.card ≤ V.card := by
            rw [hcard_V]
            exact (Nat.mul_le_mul_left 2 hcard_good).trans (card_symp_zero_non_self d0 hd0_ne)
          simp only [hbad_prev, ↓reduceIte]
          calc ∑ v : {x // x ∈ V}, 2 * (if isBadDiff r (seqAct (seq ++ sv v) d) then W d else 0)
              ≤ ∑ v : {x // x ∈ V}, 2 * (if v.1 ∈ goodV then W d else 0) := by
                  refine Finset.sum_le_sum fun v _ => ?_
                  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                  rw [seqAct_append]
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exact (h2 (hsub v h1)).elim
                  · exact hW_nn d
                  · exact le_rfl
            _ = (2 * (goodV.card : ℝ)) * W d := by
                  rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
                    Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
                  congr 2
                  have : (Finset.univ.filter (fun v : {x // x ∈ V} => v.1 ∈ goodV)).card = goodV.card := by
                    refine Finset.card_bij (fun v _ => v.1)
                      (fun v hv => (Finset.mem_filter.mp hv).2)
                      (fun _ _ _ _ h => Subtype.ext h)
                      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
                  exact_mod_cast this
            _ ≤ (V.card : ℝ) * W d := mul_le_mul_of_nonneg_right (by exact_mod_cast h2card) (hW_nn d)
        · -- If ¬ isBadDiff (m - s) d', then ¬ isBadDiff r (seqAct (sv v) d') for ALL v!
          have hnot : ∀ v : {x // x ∈ V}, ¬ isBadDiff r (seqAct (seq ++ sv v) d) := by
            intro v hbv
            rw [seqAct_append] at hbv
            apply hbad_prev
            refine ⟨fun j hj => by rw [← hpres v j (by omega)]; exact hbv.1 j (by omega), ?_⟩
            by_contra hall; push Not at hall
            have hzero_le : ∀ a : Fin m, a.val ≤ r → d' a = (false, false) := fun a ha => hall a (by omega)
            have hzero_out : ∀ a : Fin m, a.val ≤ r → seqAct (sv v) d' a = (false, false) := by
              have : ∀ (ls : List (ElemGate m)) (u : Vec m),
                  (∀ g ∈ ls, match g with
                    | .had x => x.val ≤ r | .phase x => x.val ≤ r | .cnot i x _ => i.val ≤ r ∧ x.val ≤ r) →
                  (∀ a : Fin m, a.val ≤ r → u a = (false, false)) →
                  ∀ a : Fin m, a.val ≤ r → seqAct ls u a = (false, false) := by
                intro ls; induction ls with
                | nil => intro u _ hu; exact hu
                | cons g gs ihg =>
                  intro u hb hu; rw [seqAct]; apply ihg _ (fun x hx => hb x (List.mem_cons_of_mem _ hx))
                  have hg := hb g List.mem_cons_self
                  intro a ha; cases g with
                  | had x =>
                    by_cases hax : a = x
                    · subst hax; simp [gateAct1, hu a ha]
                    · simp [gateAct1, hax, hu a ha]
                  | phase x =>
                    by_cases hax : a = x
                    · subst hax; simp [gateAct1, hu a ha]
                    · simp [gateAct1, hax, hu a ha]
                  | cnot i x _ =>
                    by_cases hax : a = x
                    · subst hax; simp [gateAct1, hu a ha, hu i hg.1]
                    · by_cases hai : a = i
                      · subst hai; simp [gateAct1, hax, hu a ha, hu x hg.2]
                      · simp [gateAct1, hax, hai, hu a ha]
              exact this (sv v) d' (hsv_b v) hzero_le
            rcases hbv with ⟨_, ⟨j, hj, hjne⟩⟩
            exact hjne (hzero_out j hj.le)
          simp [hbad_prev, hnot]
      exact (Finset.sum_le_sum fun d _ => hterm d).trans_eq (by rw [← Finset.mul_sum])
    -- Pick v minimizing badVal!
    obtain ⟨v0, hv0⟩ := hV_nonempty
    obtain ⟨vmin, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset {x // x ∈ V}) badVal
      ⟨⟨v0, hv0⟩, Finset.mem_univ _⟩
    have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v0, hv0⟩)
    have hmin_le : (V.card : ℝ) * badVal vmin ≤ ∑ v : {x // x ∈ V}, badVal v := by
      calc (V.card : ℝ) * badVal vmin
          = ∑ _v : {x // x ∈ V}, badVal vmin := by simp
        _ ≤ ∑ v : {x // x ∈ V}, badVal v := Finset.sum_le_sum fun v _ => hmin v (Finset.mem_univ _)
    have h2bad : 2 * badVal vmin ≤ ∑ d : Vec m, if isBadDiff (m - s) (seqAct seq d) then W d else 0 := by
      nlinarith
    refine ⟨seq ++ sv vmin, ?_⟩
    rw [pow_succ']
    calc (2 * 2 ^ s : ℝ) * badVal vmin
        = (2 ^ s : ℝ) * (2 * badVal vmin) := by ring
      _ ≤ (2 ^ s : ℝ) * (∑ d : Vec m, if isBadDiff (m - s) (seqAct seq d) then W d else 0) :=
          mul_le_mul_of_nonneg_left h2bad (by positivity)
      _ ≤ _ := hseq
end
end Part2b

section Part3
open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise
open Filter Finset
open scoped ENNReal BigOperators Classical
noncomputable section

/-! ### 19. Pauli twirl, Z-measurement of top s qubits, Pauli correction -/

private def twirlEntry (m r a i : ℕ) : ℂ :=
  if h : r < 4 ^ m ∧ a / 2 ^ m = i / 2 ^ m then
    let u := (Fintype.equivFin (Vec m)).symm ⟨r, by simpa [Fintype.card_prod] using h.1⟩
    (1 / ((2 : ℂ) ^ m)) * pauliEntryM m u
      ⟨a % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ ⟨i % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
  else 0

def twirlInst (m : ℕ) : Instrument where
  entry := twirlEntry m
  complete i j := by
    have hm : 0 < 2 ^ m := by positivity
    have hcard : Fintype.card (Vec m) = 4 ^ m := by simp [Fintype.card_prod]
    by_cases hdiv : i / 2 ^ m = j / 2 ^ m
    · let emb : Fin (4 ^ m) × Fin (2 ^ m) → ℕ × ℕ :=
        fun p => (p.1.val, (i / 2 ^ m) * 2 ^ m + p.2.val)
      have hemb : Function.Injective emb := by
        intro p1 p2 h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext (Fin.ext h1) (Fin.ext (by dsimp [emb] at h2; omega))
      refine (Function.Injective.hasSum_iff hemb ?_).mp ?_
      · intro z hz
        by_cases hcond : z.1 < 4 ^ m ∧ z.2 / 2 ^ m = i / 2 ^ m
        · exfalso; apply hz ⟨(⟨z.1, hcond.1⟩, ⟨z.2 % 2 ^ m, Nat.mod_lt _ hm⟩), ?_⟩
          refine Prod.ext rfl ?_
          dsimp only [emb]; rw [← hcond.2, mul_comm, Nat.div_add_mod]
        · simp [twirlEntry, hcond]
      · suffices ∑ p : Fin (4 ^ m) × Fin (2 ^ m),
            star (twirlEntry m (emb p).1 (emb p).2 i) *
              twirlEntry m (emb p).1 (emb p).2 j = if i = j then 1 else 0 by
          rw [← this]; exact hasSum_fintype _
        rw [Fintype.sum_prod_type]
        have hinner : ∀ r : Fin (4 ^ m),
            ∑ q : Fin (2 ^ m),
              star (twirlEntry m (emb (r, q)).1 (emb (r, q)).2 i) *
                twirlEntry m (emb (r, q)).1 (emb (r, q)).2 j =
            (1 / ((4 : ℂ) ^ m)) * (if i = j then 1 else 0) := by
          intro r
          have hok : r.val < 4 ^ m := r.isLt
          have hsum_q : ∑ q : Fin (2 ^ m),
              star (pauliEntryM m ((Fintype.equivFin (Vec m)).symm ⟨r.val, by simp [hcard]⟩)
                q ⟨i % 2 ^ m, Nat.mod_lt _ hm⟩) *
              pauliEntryM m ((Fintype.equivFin (Vec m)).symm ⟨r.val, by simp [hcard]⟩)
                q ⟨j % 2 ^ m, Nat.mod_lt _ hm⟩ = if i = j then 1 else 0 := by
            rw [pauliEntryM_unitary]
            have hij : (⟨i % 2 ^ m, Nat.mod_lt _ hm⟩ : Fin (2 ^ m)) = ⟨j % 2 ^ m, Nat.mod_lt _ hm⟩ ↔ i = j := by
              constructor
              · intro h
                have hv : i % 2 ^ m = j % 2 ^ m := congrArg Fin.val h
                have h1 := Nat.div_add_mod i (2 ^ m)
                have h2 := Nat.div_add_mod j (2 ^ m)
                rw [hdiv, hv] at h1; omega
              · intro h; subst h; rfl
            simp [hij]
          have hscale : star (1 / ((2 : ℂ) ^ m)) * (1 / ((2 : ℂ) ^ m)) = 1 / ((4 : ℂ) ^ m) := by
            have h2 : (2 : ℂ) ^ m * (2 : ℂ) ^ m = (4 : ℂ) ^ m := by
              rw [← mul_pow]; norm_num
            simp [map_pow, one_div, ← mul_inv, h2]
          calc ∑ q : Fin (2 ^ m), _
              = ∑ q : Fin (2 ^ m), (star (1 / ((2 : ℂ) ^ m)) * (1 / ((2 : ℂ) ^ m))) *
                  (star (pauliEntryM m ((Fintype.equivFin (Vec m)).symm ⟨r.val, by simp [hcard]⟩)
                    q ⟨i % 2 ^ m, Nat.mod_lt _ hm⟩) *
                   pauliEntryM m ((Fintype.equivFin (Vec m)).symm ⟨r.val, by simp [hcard]⟩)
                    q ⟨j % 2 ^ m, Nat.mod_lt _ hm⟩) := by
                  refine Finset.sum_congr rfl fun q _ => ?_
                  dsimp only [twirlEntry, emb]
                  have hd1 : ((i / 2 ^ m) * 2 ^ m + q.val) / 2 ^ m = i / 2 ^ m := by
                    rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt q.isLt, add_zero]
                  have hm1 : ((i / 2 ^ m) * 2 ^ m + q.val) % 2 ^ m = q.val := by
                    rw [mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt q.isLt]
                  rw [dif_pos ⟨hok, hd1⟩, dif_pos ⟨hok, hd1.trans hdiv⟩]
                  have hq1 : (⟨((i / 2 ^ m) * 2 ^ m + q.val) % 2 ^ m, Nat.mod_lt _ hm⟩ : Fin (2 ^ m)) = q :=
                    Fin.ext hm1
                  rw [hq1, star_mul]
                  ring
            _ = (1 / ((4 : ℂ) ^ m)) * (if i = j then 1 else 0) := by
                  rw [← Finset.mul_sum, hscale, hsum_q]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h4 : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        field_simp; push_cast; rfl
    · have hij : i ≠ j := fun h => hdiv (by rw [h])
      simp only [hij, ↓reduceIte]
      have hz : (fun z : ℕ × ℕ => star (twirlEntry m z.1 z.2 i) * twirlEntry m z.1 z.2 j) = 0 := by
        funext z
        by_cases h1 : z.1 < 4 ^ m ∧ z.2 / 2 ^ m = i / 2 ^ m
        · have h2 : ¬ (z.1 < 4 ^ m ∧ z.2 / 2 ^ m = j / 2 ^ m) :=
            fun ⟨_, hd⟩ => hdiv (h1.2.symm.trans hd)
          simp only [twirlEntry, dif_pos h1, dif_neg h2, mul_zero, Pi.zero_apply]
        · simp only [twirlEntry, dif_neg h1, star_zero, zero_mul, Pi.zero_apply]
      exact hasSum_zero.congr_fun fun z => congrFun hz z

lemma onAlice_twirl_bob_pauli {m : ℕ} (r : ℕ) (hr : r < 4 ^ m) (ψ : Amplitude) :
    let u := (Fintype.equivFin (Vec m)).symm ⟨r, by simpa [Fintype.card_prod] using hr⟩
    let ψu := onBob (qubitUnitaryInst m (pauliEntryM m u) (pauliEntryM_unitary m u)) 0
      (onAlice (twirlInst m) r ψ)
    ∀ e : Vec m, bellSliceM m ψu e = fun rA rB => ((1 / ((2 : ℂ) ^ m)) * chi u e) * bellSliceM m ψ e rA rB := by
  intro u ψu e
  have hcard : Fintype.card (Vec m) = 4 ^ m := by simp [Fintype.card_prod]
  have h1 : ∀ a b, onAlice (twirlInst m) r ψ a b =
      (1 / ((2 : ℂ) ^ m)) * onAlice (qubitUnitaryInst m (pauliEntryM m u) (pauliEntryM_unitary m u)) 0 ψ a b := by
    intro a b
    unfold onAlice twirlInst twirlEntry qubitUnitaryInst
    dsimp only
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    by_cases hd : a / 2 ^ m = i / 2 ^ m
    · simp only [hr, hd, and_self, ↓reduceDIte, ↓reduceIte, u]; ring
    · simp [hd]
  have hψu : ψu = fun a b => (1 / ((2 : ℂ) ^ m)) *
      onBob (qubitUnitaryInst m (pauliEntryM m u) (pauliEntryM_unitary m u)) 0
        (onAlice (qubitUnitaryInst m (pauliEntryM m u) (pauliEntryM_unitary m u)) 0 ψ) a b := by
    dsimp only [ψu]; rw [show onAlice (twirlInst m) r ψ = _ from funext fun a => funext fun b => h1 a b]
    exact onBob_smul _ _ _ _
  have hbil := bellSliceM_bilateral_unitary m (pauliEntryM m u) (pauliEntryM m u)
    (pauliEntryM_unitary m u) (pauliEntryM_unitary m u) id (chi u)
    (fun e' qA qB => pauliEntryM_bell m u e' qA qB) Function.bijective_id ψ e
  rw [hψu]
  ext rA rB
  unfold bellSliceM
  simp_rw [show ∀ qA qB : Fin (2 ^ m),
      star (bellAmpM m e qA qB) * ((1 / ((2 : ℂ) ^ m)) *
        onBob (qubitUnitaryInst m (pauliEntryM m u) (pauliEntryM_unitary m u)) 0
          (onAlice (qubitUnitaryInst m (pauliEntryM m u) (pauliEntryM_unitary m u)) 0 ψ)
          (rA * 2 ^ m + qA.val) (rB * 2 ^ m + qB.val)) =
      (1 / ((2 : ℂ) ^ m)) * (star (bellAmpM m e qA qB) *
        onBob (qubitUnitaryInst m (pauliEntryM m u) (pauliEntryM_unitary m u)) 0
          (onAlice (qubitUnitaryInst m (pauliEntryM m u) (pauliEntryM_unitary m u)) 0 ψ)
          (rA * 2 ^ m + qA.val) (rB * 2 ^ m + qB.val)) from fun _ _ => by ring]
  simp_rw [← Finset.mul_sum]
  have hb := congrFun (congrFun hbil rA) rB
  have hid : (Equiv.ofBijective (id : Vec m → Vec m) Function.bijective_id).symm e = e :=
    (Equiv.ofBijective (id : Vec m → Vec m) Function.bijective_id).symm_apply_eq.mpr rfl
  rw [hid] at hb
  change bellSliceM m _ e rA rB = chi u e * bellSliceM m ψ e rA rB at hb
  unfold bellSliceM at hb
  rw [hb]; ring

def measureTopInst (k s : ℕ) : Instrument where
  entry r a i :=
    if r = (i / 2 ^ k) % 2 ^ s ∧ a = (i / 2 ^ (k + s)) * 2 ^ k + i % 2 ^ k then 1 else 0
  complete i j := by
    let target : ℕ × ℕ := ((i / 2 ^ k) % 2 ^ s, (i / 2 ^ (k + s)) * 2 ^ k + i % 2 ^ k)
    refine (hasSum_ite_eq target (if i = j then (1 : ℂ) else 0)).congr_fun fun z => ?_
    by_cases hz : z = target
    · subst hz
      simp only [target, ↓reduceIte, and_self, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : ¬ ((i / 2 ^ k) % 2 ^ s = (j / 2 ^ k) % 2 ^ s ∧
            (i / 2 ^ (k + s)) * 2 ^ k + i % 2 ^ k = (j / 2 ^ (k + s)) * 2 ^ k + j % 2 ^ k) := by
          intro ⟨h1, h2⟩
          apply hij
          have hk : 0 < 2 ^ k := by positivity
          have hs : 0 < 2 ^ s := by positivity
          have hdiv : i / 2 ^ (k + s) = j / 2 ^ (k + s) := by
            have := congrArg (· / 2 ^ k) h2
            rw [Nat.add_comm ((i / 2 ^ (k + s)) * 2 ^ k), Nat.add_comm ((j / 2 ^ (k + s)) * 2 ^ k),
              Nat.add_mul_div_right _ _ hk, Nat.add_mul_div_right _ _ hk,
              Nat.div_eq_of_lt (Nat.mod_lt i hk), Nat.div_eq_of_lt (Nat.mod_lt j hk),
              zero_add, zero_add] at this
            exact this
          have hmod : i % 2 ^ k = j % 2 ^ k := by rw [hdiv] at h2; omega
          have hi := Nat.div_add_mod i (2 ^ k)
          have hj := Nat.div_add_mod j (2 ^ k)
          have hi2 : (i / 2 ^ k) / 2 ^ s = i / 2 ^ (k + s) := by
            rw [Nat.div_div_eq_div_mul, ← pow_add]
          have hj2 : (j / 2 ^ k) / 2 ^ s = j / 2 ^ (k + s) := by
            rw [Nat.div_div_eq_div_mul, ← pow_add]
          have hdm_i := Nat.div_add_mod (i / 2 ^ k) (2 ^ s)
          have hdm_j := Nat.div_add_mod (j / 2 ^ k) (2 ^ s)
          have hdk : i / 2 ^ k = j / 2 ^ k := by
            rw [hi2] at hdm_i; rw [hj2] at hdm_j; rw [hdiv, h1] at hdm_i; omega
          rw [hdk, hmod] at hi; omega
        simp [hij, hne]
    · simp only [hz, ↓reduceIte]
      have : ¬ (z.1 = (i / 2 ^ k) % 2 ^ s ∧ z.2 = (i / 2 ^ (k + s)) * 2 ^ k + i % 2 ^ k) :=
        fun ⟨h1, h2⟩ => hz (Prod.ext h1 h2)
      simp [this]

lemma onAlice_measureTop {k s : ℕ} (r : ℕ) (hr : r < 2 ^ s) (ψ : Amplitude) (rA b : ℕ) (qL : Fin (2 ^ k)) :
    onAlice (measureTopInst k s) r ψ (rA * 2 ^ k + qL.val) b =
      ψ (rA * 2 ^ (k + s) + r * 2 ^ k + qL.val) b := by
  have hk : 0 < 2 ^ k := by positivity
  have hs : 0 < 2 ^ s := by positivity
  let i0 := rA * 2 ^ (k + s) + r * 2 ^ k + qL.val
  have hi0_mod : i0 % 2 ^ k = qL.val := by
    have : i0 = qL.val + 2 ^ k * (rA * 2 ^ s + r) := by dsimp only [i0]; rw [pow_add]; ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt qL.isLt]
  have hi0_divk : i0 / 2 ^ k = rA * 2 ^ s + r := by
    have : i0 = qL.val + 2 ^ k * (rA * 2 ^ s + r) := by dsimp only [i0]; rw [pow_add]; ring
    rw [this, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt qL.isLt, zero_add]
  have hi0_r : (i0 / 2 ^ k) % 2 ^ s = r := by
    rw [hi0_divk, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  have hi0_divks : i0 / 2 ^ (k + s) = rA := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, hi0_divk, add_comm, Nat.add_mul_div_right _ _ hs,
      Nat.div_eq_of_lt hr, zero_add]
  unfold onAlice measureTopInst
  dsimp only
  rw [tsum_eq_single i0]
  · rw [if_pos ⟨hi0_r.symm, by rw [hi0_divks, hi0_mod]⟩, one_mul]
  · intro i hi
    have hne : ¬ (r = (i / 2 ^ k) % 2 ^ s ∧ rA * 2 ^ k + qL.val = (i / 2 ^ (k + s)) * 2 ^ k + i % 2 ^ k) := by
      intro ⟨h1, h2⟩; apply hi
      have hdiv : i / 2 ^ (k + s) = rA := by
        have := congrArg (· / 2 ^ k) h2
        rw [Nat.add_comm (rA * 2 ^ k), Nat.add_comm ((i / 2 ^ (k + s)) * 2 ^ k),
          Nat.add_mul_div_right _ _ hk, Nat.add_mul_div_right _ _ hk,
          Nat.div_eq_of_lt qL.isLt, Nat.div_eq_of_lt (Nat.mod_lt i hk),
          zero_add, zero_add] at this
        exact this.symm
      have hmod : i % 2 ^ k = qL.val := by rw [hdiv] at h2; omega
      have hdm := Nat.div_add_mod (i / 2 ^ k) (2 ^ s)
      have hdiv2 : (i / 2 ^ k) / 2 ^ s = rA := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]; exact hdiv
      rw [hdiv2, ← h1] at hdm
      have hdm2 := Nat.div_add_mod i (2 ^ k)
      rw [← hdm, hmod] at hdm2
      dsimp only [i0]; rw [pow_add]; linarith
    simp [hne]

lemma onAlice_measureTop_ge {k s : ℕ} (r : ℕ) (hr : 2 ^ s ≤ r) (ψ : Amplitude) :
    onAlice (measureTopInst k s) r ψ = fun _ _ => 0 := by
  ext a b; unfold onAlice measureTopInst
  refine (tsum_congr fun i => ?_).trans tsum_zero
  have : r ≠ (i / 2 ^ k) % 2 ^ s := by
    have := Nat.mod_lt (i / 2 ^ k) (by positivity : 0 < 2 ^ s); omega
  simp [this]

lemma onBob_measureTop {k s : ℕ} (r : ℕ) (hr : r < 2 ^ s) (ψ : Amplitude) (a rB : ℕ) (qL : Fin (2 ^ k)) :
    onBob (measureTopInst k s) r ψ a (rB * 2 ^ k + qL.val) =
      ψ a (rB * 2 ^ (k + s) + r * 2 ^ k + qL.val) :=
  onAlice_measureTop r hr (fun x y => ψ y x) rB a qL

lemma onBob_measureTop_ge {k s : ℕ} (r : ℕ) (hr : 2 ^ s ≤ r) (ψ : Amplitude) :
    onBob (measureTopInst k s) r ψ = fun _ _ => 0 := by
  ext a b; unfold onBob measureTopInst
  refine (tsum_congr fun i => ?_).trans tsum_zero
  have : r ≠ (i / 2 ^ k) % 2 ^ s := by
    have := Nat.mod_lt (i / 2 ^ k) (by positivity : 0 < 2 ^ s); omega
  simp [this]

lemma pauliEntry1_bob_bell (v e : P1) (qA qB : Bool) :
    ∑ qB' : Bool, pauliEntry1 v qB qB' * bellAmp1 e qA qB' =
      (if e.1 && v.2 then -1 else 1) * bellAmp1 (xorP1 e v) qA qB := by
  rcases v with ⟨vx, vz⟩; rcases e with ⟨ex, ez⟩
  cases vx <;> cases vz <;> cases ex <;> cases ez <;> cases qA <;> cases qB <;>
    simp [pauliEntry1, bellAmp1, xorP1] <;> ring

lemma pauliEntryM_bob_bell {k : ℕ} (v e : Vec k) (qA qB : Fin (2 ^ k)) :
    ∑ qB' : Fin (2 ^ k), pauliEntryM k v qB qB' * bellAmpM k e qA qB' =
      (∏ j : Fin k, (if (e j).1 && (v j).2 then (-1 : ℂ) else 1)) * bellAmpM k (xorVec e v) qA qB := by
  let eq := bitsEquivFinPow k
  calc ∑ qB' : Fin (2 ^ k), pauliEntryM k v qB qB' * bellAmpM k e qA qB'
      = ∑ bB : Fin k → Bool, ∏ j : Fin k,
          (pauliEntry1 (v j) (qB.val.testBit j.val) (bB j) * bellAmp1 (e j) (qA.val.testBit j.val) (bB j)) := by
          rw [← eq.sum_comp]
          refine Finset.sum_congr rfl fun bB _ => ?_
          unfold pauliEntryM bellAmpM; rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => by simp [eq, bitsEquivFinPow_testBit]
    _ = ∏ j : Fin k, ∑ bB : Bool,
          pauliEntry1 (v j) (qB.val.testBit j.val) bB * bellAmp1 (e j) (qA.val.testBit j.val) bB :=
          (Fintype.prod_sum (fun (j : Fin k) (bB : Bool) =>
            pauliEntry1 (v j) (qB.val.testBit j.val) bB * bellAmp1 (e j) (qA.val.testBit j.val) bB)).symm
    _ = ∏ j : Fin k, ((if (e j).1 && (v j).2 then (-1 : ℂ) else 1) *
          bellAmp1 (xorP1 (e j) (v j)) (qA.val.testBit j.val) (qB.val.testBit j.val)) :=
          Finset.prod_congr rfl fun j _ => pauliEntry1_bob_bell _ _ _ _
    _ = _ := by rw [Finset.prod_mul_distrib]; rfl

def xorFinBits {s : ℕ} (a b : Fin (2 ^ s)) : Fin (2 ^ s) :=
  bitsEquivFinPow s (fun j => xor (a.val.testBit j.val) (b.val.testBit j.val))

def xTop {k s : ℕ} (e : Vec (k + s)) : Fin (2 ^ s) :=
  bitsEquivFinPow s (fun j => (e ⟨k + j.val, by omega⟩).1)

def vecBot {k s : ℕ} (e : Vec (k + s)) : Vec k :=
  fun j => e ⟨j.val, by omega⟩

lemma bellAmpM_split_top {k s : ℕ} (e : Vec (k + s)) (yA yB : Fin (2 ^ s)) (qAL qBL : Fin (2 ^ k)) :
    let qA : Fin (2 ^ (k + s)) := ⟨qAL.val + yA.val * 2 ^ k, by
      have := qAL.isLt; have := yA.isLt; rw [pow_add]; nlinarith⟩
    let qB : Fin (2 ^ (k + s)) := ⟨qBL.val + yB.val * 2 ^ k, by
      have := qBL.isLt; have := yB.isLt; rw [pow_add]; nlinarith⟩
    bellAmpM (k + s) e qA qB =
      (if xorFinBits yA yB = xTop e then
        (∏ j : Fin s, (if yA.val.testBit j.val && (e ⟨k + j.val, by omega⟩).2 then (-1 : ℂ) else 1)) *
          (1 / (Real.sqrt 2 : ℂ)) ^ s
      else 0) * bellAmpM k (vecBot e) qAL qBL := by
  intro qA qB
  have hbitL : ∀ (y : Fin (2 ^ s)) (q : Fin (2 ^ k)) (j : Fin k),
      (q.val + y.val * 2 ^ k).testBit j.val = q.val.testBit j.val := by
    intro y q j
    have hdvd : 2 ^ j.val ∣ 2 ^ k := Nat.pow_dvd_pow 2 j.isLt.le
    obtain ⟨c, hc⟩ := hdvd
    have hceven : 2 ∣ c := by
      have h1 : 2 ^ (j.val + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 j.isLt
      rw [hc, pow_succ] at h1
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ j.val)).mp h1
    obtain ⟨c', hc'⟩ := hceven
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hdiv : (q.val + y.val * 2 ^ k) / 2 ^ j.val = q.val / 2 ^ j.val + y.val * c := by
      have hterm : y.val * 2 ^ k = (y.val * c) * 2 ^ j.val := by rw [hc]; ring
      rw [hterm, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ j.val)]
    rw [hdiv, hc']
    simp [Nat.and_one_is_mod, show y.val * (2 * c') = 2 * (y.val * c') by ring,
      Nat.add_mul_mod_self_left]
  have hbitR : ∀ (y : Fin (2 ^ s)) (q : Fin (2 ^ k)) (j : Fin s),
      (q.val + y.val * 2 ^ k).testBit (k + j.val) = y.val.testBit j.val := by
    intro y q j
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ k),
      Nat.div_eq_of_lt q.isLt, zero_add]
  unfold bellAmpM
  rw [Fin.prod_univ_add]
  have hbot : ∏ j : Fin k, bellAmp1 (e (Fin.castAdd s j))
      (qA.val.testBit (Fin.castAdd s j).val) (qB.val.testBit (Fin.castAdd s j).val) =
      bellAmpM k (vecBot e) qAL qBL :=
    Finset.prod_congr rfl fun j _ => by
      dsimp only [qA, qB, vecBot]
      rw [Fin.val_castAdd, hbitL, hbitL]; rfl
  have htop : ∏ j : Fin s, bellAmp1 (e (Fin.natAdd k j))
      (qA.val.testBit (Fin.natAdd k j).val) (qB.val.testBit (Fin.natAdd k j).val) =
      if xorFinBits yA yB = xTop e then
        (∏ j : Fin s, (if yA.val.testBit j.val && (e ⟨k + j.val, by omega⟩).2 then (-1 : ℂ) else 1)) *
          (1 / (Real.sqrt 2 : ℂ)) ^ s
      else 0 := by
    have hsimp : ∏ j : Fin s, bellAmp1 (e (Fin.natAdd k j))
        (qA.val.testBit (Fin.natAdd k j).val) (qB.val.testBit (Fin.natAdd k j).val) =
        ∏ j : Fin s, (if yB.val.testBit j.val = xor (yA.val.testBit j.val) (e ⟨k + j.val, by omega⟩).1 then
          (if yA.val.testBit j.val && (e ⟨k + j.val, by omega⟩).2 then (-1 : ℂ) else 1) / (Real.sqrt 2 : ℂ)
        else 0) :=
      Finset.prod_congr rfl fun j _ => by
        dsimp only [qA, qB]
        rw [Fin.val_natAdd, hbitR, hbitR]; rfl
    rw [hsimp]
    by_cases hcond : xorFinBits yA yB = xTop e
    · simp only [hcond, ↓reduceIte]
      have hbit_eq : ∀ j : Fin s, yB.val.testBit j.val = xor (yA.val.testBit j.val) (e ⟨k + j.val, by omega⟩).1 := by
        intro j
        have := congrArg (fun x : Fin (2 ^ s) => x.val.testBit j.val) hcond
        simp [xorFinBits, xTop, bitsEquivFinPow_testBit] at this
        rcases h1 : yA.val.testBit j.val with _ | _ <;>
        rcases h2 : yB.val.testBit j.val with _ | _ <;>
        rcases h3 : (e ⟨k + j.val, by omega⟩).1 with _ | _ <;>
          simp [h1, h2, h3] at this ⊢
      simp_rw [hbit_eq]
      simp only [↓reduceIte, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, one_mul, one_div]
    · simp only [hcond, ↓reduceIte]
      have hex : ∃ j : Fin s, yB.val.testBit j.val ≠ xor (yA.val.testBit j.val) (e ⟨k + j.val, by omega⟩).1 := by
        by_contra hall; push Not at hall; apply hcond
        apply fin_eq_of_testBit; intro j
        simp only [xorFinBits, xTop, bitsEquivFinPow_testBit, hall j]
        cases yA.val.testBit j.val <;> cases (e ⟨k + j.val, by omega⟩).1 <;> rfl
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  rw [hbot, htop, mul_comm]; rfl


private lemma distill_single_outcome {k s : ℕ}
    (seq : List (ElemGate (k + s))) (decode : Fin (2 ^ s) → Vec (k + s))
    (u : Vec (k + s)) (ψ ψC : Amplitude) (hψC_ne : normSqE ψC ≠ ⊤)
    (hψC_slice : ∀ e : Vec (k + s), bellSliceM (k + s) ψC (seqAct seq e) =
      fun rA rB => seqPhase seq e * ((1 / ((2 : ℂ) ^ (k + s))) * chi u e) * bellSliceM (k + s) ψ e rA rB)
    (yA yB : Fin (2 ^ s)) :
    let m := k + s
    let phTop : Fin (2 ^ s) → Vec m → ℂ := fun y e' =>
      ∏ j : Fin s, (if y.val.testBit j.val && (e' ⟨k + j.val, by omega⟩).2 then (-1 : ℂ) else 1)
    let phBob : Vec k → Vec k → ℂ := fun v eL =>
      ∏ j : Fin k, (if (eL j).1 && (v j).2 then (-1 : ℂ) else 1)
    let v := vecBot (seqAct seq (decode (xorFinBits yA yB)))
    bellOverlap (2 ^ k)
      (onBob (qubitUnitaryInst k (pauliEntryM k v) (pauliEntryM_unitary k v)) 0
        (onBob (measureTopInst k s) yB.val (onAlice (measureTopInst k s) yA.val ψC))) =
    (1 / ((2 ^ s : ℕ) : ℝ)) * (1 / ((4 ^ m : ℕ) : ℝ)) *
      normSq (fun rA rB => ∑ e : Vec m, chi u e *
        ((if xTop (seqAct seq e) = xorFinBits yA yB ∧ vecBot (seqAct seq e) = v then
          seqPhase seq e * phTop yA (seqAct seq e) * phBob v (vecBot (seqAct seq e))
        else 0) * bellSliceM m ψ e rA rB)) := by
  intro m phTop phBob v
  let actEq := Equiv.ofBijective (seqAct seq) (seqAct_bij seq)
  set φ := onBob (qubitUnitaryInst k (pauliEntryM k v) (pauliEntryM_unitary k v)) 0
      (onBob (measureTopInst k s) yB.val (onAlice (measureTopInst k s) yA.val ψC))
  have hφ_ne : normSqE φ ≠ ⊤ := by
    have h1 := onAlice_normSqE_le (measureTopInst k s) yA.val ψC hψC_ne
    have h1ne : normSqE (onAlice (measureTopInst k s) yA.val ψC) ≠ ⊤ :=
      (h1.trans_lt hψC_ne.lt_top).ne
    have h2 := onBob_normSqE_le (measureTopInst k s) yB.val
      (onAlice (measureTopInst k s) yA.val ψC) h1ne
    have h2ne : normSqE (onBob (measureTopInst k s) yB.val
        (onAlice (measureTopInst k s) yA.val ψC)) ≠ ⊤ :=
      (h2.trans_lt h1ne.lt_top).ne
    have h3 := onBob_normSqE_le (qubitUnitaryInst k (pauliEntryM k v) (pauliEntryM_unitary k v)) 0
      (onBob (measureTopInst k s) yB.val (onAlice (measureTopInst k s) yA.val ψC)) h2ne
    exact (h3.trans_lt h2ne.lt_top).ne
  rw [← bellSliceM_zero_normSq k φ hφ_ne]
  have hscale_c : (1 / ((2 ^ s : ℕ) : ℝ)) * (1 / ((4 ^ m : ℕ) : ℝ)) =
      ‖(1 / (Real.sqrt 2 : ℂ)) ^ s * (1 / ((2 : ℂ) ^ m))‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_pow]
    have hs2 : ‖(1 / (Real.sqrt 2 : ℂ))‖ ^ s * ‖(1 / (Real.sqrt 2 : ℂ))‖ ^ s = 1 / ((2 ^ s : ℕ) : ℝ) := by
      rw [← mul_pow, one_div, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), ← mul_inv,
        Real.mul_self_sqrt (by norm_num), inv_pow, one_div]; push_cast; rfl
    have h1 : (‖(1 / (Real.sqrt 2 : ℂ))‖ ^ s) ^ 2 = 1 / ((2 ^ s : ℕ) : ℝ) := by
      rw [sq]; exact hs2
    have h2 : (‖(1 / ((2 : ℂ) ^ m))‖) ^ 2 = 1 / ((4 ^ m : ℕ) : ℝ) := by
      rw [one_div, norm_inv, norm_pow, Complex.norm_ofNat, inv_pow, ← pow_mul, mul_comm m 2, pow_mul]
      norm_num [one_div]
    rw [h1, h2]
  rw [hscale_c, ← normSq_smul]
  congr 1; ext rA rB
  have hφ_entry : ∀ qAL qBL : Fin (2 ^ k),
      φ (rA * 2 ^ k + qAL.val) (rB * 2 ^ k + qBL.val) =
      ∑ qBL' : Fin (2 ^ k), pauliEntryM k v qBL qBL' *
        ψC (rA * 2 ^ m + (⟨qAL.val + yA.val * 2 ^ k, by have := qAL.isLt; have := yA.isLt; rw [pow_add]; nlinarith⟩ : Fin (2 ^ m)).val)
           (rB * 2 ^ m + (⟨qBL'.val + yB.val * 2 ^ k, by have := qBL'.isLt; have := yB.isLt; rw [pow_add]; nlinarith⟩ : Fin (2 ^ m)).val) := by
    intro qAL qBL
    dsimp only [φ]; rw [onBob_qubitUnitaryInst]
    refine Finset.sum_congr rfl fun qBL' _ => ?_
    congr 1
    rw [onBob_measureTop yB.val yB.isLt, onAlice_measureTop yA.val yA.isLt]
    congr 1 <;> ring
  have hψC_rec : ∀ (qA qB : Fin (2 ^ m)),
      ψC (rA * 2 ^ m + qA.val) (rB * 2 ^ m + qB.val) =
      ∑ e : Vec m, bellAmpM m (seqAct seq e) qA qB *
        (seqPhase seq e * ((1 / ((2 : ℂ) ^ m)) * chi u e) * bellSliceM m ψ e rA rB) := by
    intro qA qB
    rw [← bellSliceM_reconstruct m ψC rA rB qA qB, ← actEq.sum_comp]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hs1 := congrFun (congrFun (hψC_slice e) rA) rB
    change bellAmpM m (seqAct seq e) qA qB * bellSliceM m ψC (seqAct seq e) rA rB = _
    rw [hs1]
  have hφ_rec : ∀ qAL qBL : Fin (2 ^ k),
      φ (rA * 2 ^ k + qAL.val) (rB * 2 ^ k + qBL.val) =
      ∑ qBL' : Fin (2 ^ k), pauliEntryM k v qBL qBL' *
        ∑ e : Vec m,
          bellAmpM m (seqAct seq e)
            ⟨qAL.val + yA.val * 2 ^ k, by have := qAL.isLt; have := yA.isLt; rw [pow_add]; nlinarith⟩
            ⟨qBL'.val + yB.val * 2 ^ k, by have := qBL'.isLt; have := yB.isLt; rw [pow_add]; nlinarith⟩ *
            (seqPhase seq e * ((1 / ((2 : ℂ) ^ m)) * chi u e) * bellSliceM m ψ e rA rB) := by
    intro qAL qBL
    rw [hφ_entry qAL qBL]
    refine Finset.sum_congr rfl fun qBL' _ => ?_
    congr 1
    exact hψC_rec
      ⟨qAL.val + yA.val * 2 ^ k, by have := qAL.isLt; have := yA.isLt; rw [pow_add]; nlinarith⟩
      ⟨qBL'.val + yB.val * 2 ^ k, by have := qBL'.isLt; have := yB.isLt; rw [pow_add]; nlinarith⟩
  change ∑ qAL : Fin (2 ^ k), ∑ qBL : Fin (2 ^ k),
      star (bellAmpM k (fun _ => (false, false)) qAL qBL) *
        φ (rA * 2 ^ k + qAL.val) (rB * 2 ^ k + qBL.val) = _
  simp_rw [hφ_rec, Finset.mul_sum]
  have hsum_step : ∀ (e : Vec m),
      ∑ qAL : Fin (2 ^ k), ∑ qBL : Fin (2 ^ k), ∑ qBL' : Fin (2 ^ k),
        star (bellAmpM k (fun _ => (false, false)) qAL qBL) *
        (pauliEntryM k v qBL qBL' *
          (bellAmpM m (seqAct seq e) ⟨qAL.val + yA.val * 2 ^ k, by have := qAL.isLt; have := yA.isLt; rw [pow_add]; nlinarith⟩
                                     ⟨qBL'.val + yB.val * 2 ^ k, by have := qBL'.isLt; have := yB.isLt; rw [pow_add]; nlinarith⟩ *
            (seqPhase seq e * ((1 / ((2 : ℂ) ^ m)) * chi u e) * bellSliceM m ψ e rA rB))) =
      (1 / (Real.sqrt 2 : ℂ)) ^ s * (1 / ((2 : ℂ) ^ m)) *
        (chi u e * ((if xTop (seqAct seq e) = xorFinBits yA yB ∧ vecBot (seqAct seq e) = v then
          seqPhase seq e * phTop yA (seqAct seq e) * phBob v (vecBot (seqAct seq e)) else 0) *
          bellSliceM m ψ e rA rB)) := by
    intro e
    set e' := seqAct seq e
    have hsplit := fun (qAL qBL' : Fin (2 ^ k)) => bellAmpM_split_top e' yA yB qAL qBL'
    calc ∑ qAL : Fin (2 ^ k), ∑ qBL : Fin (2 ^ k), ∑ qBL' : Fin (2 ^ k), _
        = ∑ qAL : Fin (2 ^ k), ∑ qBL : Fin (2 ^ k),
            star (bellAmpM k (fun _ => (false, false)) qAL qBL) *
            ((if xorFinBits yA yB = xTop e' then phTop yA e' * (1 / (Real.sqrt 2 : ℂ)) ^ s else 0) *
             (phBob v (vecBot e') * bellAmpM k (xorVec (vecBot e') v) qAL qBL) *
             (seqPhase seq e * ((1 / ((2 : ℂ) ^ m)) * chi u e) * bellSliceM m ψ e rA rB)) := by
            refine Finset.sum_congr rfl fun qAL _ => Finset.sum_congr rfl fun qBL _ => ?_
            have hinner : ∑ qBL' : Fin (2 ^ k),
                pauliEntryM k v qBL qBL' * bellAmpM m e'
                  ⟨qAL.val + yA.val * 2 ^ k, by have := qAL.isLt; have := yA.isLt; rw [pow_add]; nlinarith⟩
                  ⟨qBL'.val + yB.val * 2 ^ k, by have := qBL'.isLt; have := yB.isLt; rw [pow_add]; nlinarith⟩ =
                (if xorFinBits yA yB = xTop e' then phTop yA e' * (1 / (Real.sqrt 2 : ℂ)) ^ s else 0) *
                (phBob v (vecBot e') * bellAmpM k (xorVec (vecBot e') v) qAL qBL) := by
              calc ∑ qBL' : Fin (2 ^ k),
                      pauliEntryM k v qBL qBL' * bellAmpM m e'
                        ⟨qAL.val + yA.val * 2 ^ k, by have := qAL.isLt; have := yA.isLt; rw [pow_add]; nlinarith⟩
                        ⟨qBL'.val + yB.val * 2 ^ k, by have := qBL'.isLt; have := yB.isLt; rw [pow_add]; nlinarith⟩
                  = ∑ qBL' : Fin (2 ^ k),
                      (if xorFinBits yA yB = xTop e' then phTop yA e' * (1 / (Real.sqrt 2 : ℂ)) ^ s else 0) *
                        (pauliEntryM k v qBL qBL' * bellAmpM k (vecBot e') qAL qBL') := by
                      refine Finset.sum_congr rfl fun qBL' _ => ?_
                      have hs := hsplit qAL qBL'
                      dsimp only at hs
                      change pauliEntryM k v qBL qBL' * bellAmpM (k + s) e' _ _ = _
                      rw [hs]; change _ = (if xorFinBits yA yB = xTop e' then phTop yA e' * _ else 0) * _; ring
                _ = (if xorFinBits yA yB = xTop e' then phTop yA e' * (1 / (Real.sqrt 2 : ℂ)) ^ s else 0) *
                      (phBob v (vecBot e') * bellAmpM k (xorVec (vecBot e') v) qAL qBL) := by
                      rw [← Finset.mul_sum, pauliEntryM_bob_bell]
            calc ∑ qBL' : Fin (2 ^ k), _
                = star (bellAmpM k (fun _ => (false, false)) qAL qBL) *
                    ((∑ qBL' : Fin (2 ^ k), pauliEntryM k v qBL qBL' * bellAmpM m e'
                      ⟨qAL.val + yA.val * 2 ^ k, by have := qAL.isLt; have := yA.isLt; rw [pow_add]; nlinarith⟩
                      ⟨qBL'.val + yB.val * 2 ^ k, by have := qBL'.isLt; have := yB.isLt; rw [pow_add]; nlinarith⟩) *
                     (seqPhase seq e * ((1 / ((2 : ℂ) ^ m)) * chi u e) * bellSliceM m ψ e rA rB)) := by
                    rw [Finset.sum_mul, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := by rw [hinner]
      _ = (∑ qAL : Fin (2 ^ k), ∑ qBL : Fin (2 ^ k),
            star (bellAmpM k (fun _ => (false, false)) qAL qBL) * bellAmpM k (xorVec (vecBot e') v) qAL qBL) *
          ((if xorFinBits yA yB = xTop e' then phTop yA e' * (1 / (Real.sqrt 2 : ℂ)) ^ s else 0) *
           phBob v (vecBot e') * (seqPhase seq e * ((1 / ((2 : ℂ) ^ m)) * chi u e) * bellSliceM m ψ e rA rB)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (if (fun _ => (false, false)) = xorVec (vecBot e') v then (1 : ℂ) else 0) * _ := by
          rw [bellAmpM_ortho]
      _ = _ := by
          have hxv : ((fun _ => (false, false)) = xorVec (vecBot e') v) ↔ vecBot e' = v := by
            rw [eq_comm, xorVec_eq_zero_iff]
          by_cases h1 : xTop e' = xorFinBits yA yB <;> by_cases h2 : vecBot e' = v
          · rw [if_pos (hxv.mpr h2), if_pos h1.symm, if_pos ⟨h1, h2⟩]; ring
          · rw [if_neg (mt hxv.mp h2), if_pos h1.symm, if_neg (fun h => h2 h.2)]; ring
          · rw [if_pos (hxv.mpr h2), if_neg (fun h => h1 h.symm), if_neg (fun h => h1 h.1)]; ring
          · rw [if_neg (mt hxv.mp h2), if_neg (fun h => h1 h.symm), if_neg (fun h => h1 h.1)]; ring
  calc ∑ qAL : Fin (2 ^ k), ∑ qBL : Fin (2 ^ k), ∑ qBL' : Fin (2 ^ k), ∑ e : Vec m, _
      = ∑ e : Vec m, ∑ qAL : Fin (2 ^ k), ∑ qBL : Fin (2 ^ k), ∑ qBL' : Fin (2 ^ k), _ := by
          calc _ = ∑ qAL, ∑ qBL, ∑ e, ∑ qBL', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ qAL, ∑ e, ∑ qBL, ∑ qBL', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ e, ∑ qAL, ∑ qBL, ∑ qBL', _ := Finset.sum_comm
    _ = ∑ e : Vec m, (1 / (Real.sqrt 2 : ℂ)) ^ s * (1 / ((2 : ℂ) ^ m)) *
          (chi u e * ((if xTop (seqAct seq e) = xorFinBits yA yB ∧
              vecBot (seqAct seq e) = v then
            seqPhase seq e * phTop yA (seqAct seq e) * phBob v (vecBot (seqAct seq e))
          else 0) * bellSliceM m ψ e rA rB)) :=
        Finset.sum_congr rfl fun e _ => hsum_step e
    _ = _ := by rw [← Finset.mul_sum]

/-- Full distillation protocol: run `seq` (Clifford), Pauli twirl, measure top `s` qubits,
apply Pauli correction `decode (yA ⊕ yB)` on bottom `k` qubits, and finish with `bellOverlap (2^k)`. -/
lemma distill_after_copies {t : ℝ} (ht0 : 0 < t) {k s : ℕ}
    (seq : List (ElemGate (k + s))) (decode : Fin (2 ^ s) → Vec (k + s)) :
    let m := k + s
    let good : Vec m → ℝ := fun e =>
      if vecBot (seqAct seq e) = vecBot (seqAct seq (decode (xTop (seqAct seq e)))) then 1 else 0
    ∃ D : Amplitude → ℝ, Protocol t (2 ^ k) 0 D ∧
      ∀ ψ : Amplitude, normSqE ψ ≠ ⊤ → D ψ = bellTest m good ψ := by
  intro m good
  let eqV := Fintype.equivFin (Vec m)
  have hcardV : Fintype.card (Vec m) = 4 ^ m := by simp [Fintype.card_prod]
  let bobPauli : ℕ → Instrument := fun r =>
    if hr : r < 4 ^ m then
      let u := eqV.symm ⟨r, by simp [hcardV]; exact hr⟩
      qubitUnitaryInst m (pauliEntryM m u) (pauliEntryM_unitary m u)
    else qubitUnitaryInst m (fun a b => if a = b then 1 else 0) (fun i j => by
      simp [eq_comm])
  let bobCorr : ℕ → ℕ → Instrument := fun yA yB =>
    if hy : yA < 2 ^ s ∧ yB < 2 ^ s then
      let v := vecBot (seqAct seq (decode (xorFinBits ⟨yA, hy.1⟩ ⟨yB, hy.2⟩)))
      qubitUnitaryInst k (pauliEntryM k v) (pauliEntryM_unitary k v)
    else qubitUnitaryInst k (fun a b => if a = b then 1 else 0) (fun i j => by
      simp [eq_comm])
  let postSeq : Amplitude → ℝ := fun ψ1 =>
    ∑' yA : ℕ, ∑' yB : ℕ, ∑' rc : ℕ,
      bellOverlap (2 ^ k)
        (onBob (bobCorr yA yB) rc
          (onBob (measureTopInst k s) yB (onAlice (measureTopInst k s) yA ψ1)))
  let D : Amplitude → ℝ := fun ψ =>
    ∑' r : ℕ, ∑' rb : ℕ, gateSeqCont t seq postSeq
      (onBob (bobPauli r) rb (onAlice (twirlInst m) r ψ))
  have hD_prot : Protocol t (2 ^ k) 0 D := by
    refine Protocol.alice (twirlInst m) _ fun r => Protocol.bob (bobPauli r) _ fun rb => ?_
    exact (protocolCont_gateSeq t seq).apply_protocol
      (Protocol.alice (measureTopInst k s) _ fun yA =>
        Protocol.bob (measureTopInst k s) _ fun yB =>
          Protocol.bob (bobCorr yA yB) _ fun _ => Protocol.finish)
  have hbo0 : bellOverlap (2 ^ k) (fun _ _ => 0) = 0 := by unfold bellOverlap; simp
  have hpost0 : postSeq (fun _ _ => 0) = 0 := by
    dsimp only [postSeq]
    have h0a : ∀ yA, onAlice (measureTopInst k s) yA (fun _ _ => 0) = fun _ _ => 0 := by
      intro yA; ext a b; simp [onAlice]
    have h0b : ∀ yB, onBob (measureTopInst k s) yB (fun _ _ => 0) = fun _ _ => 0 := by
      intro yB; ext a b; simp [onBob]
    have h0c : ∀ yA yB rc, onBob (bobCorr yA yB) rc (fun _ _ => 0) = fun _ _ => 0 := by
      intro yA yB rc; ext a b; simp [onBob]
    simp [h0a, h0b, h0c, hbo0]
  have hgs0 : gateSeqCont t seq postSeq (fun _ _ => 0) = 0 :=
    (protocolCont_gateSeq t seq).zero hpost0
  refine ⟨D, hD_prot, fun ψ hψ => ?_⟩
  let phTop (yA : Fin (2 ^ s)) (e' : Vec m) : ℂ :=
    ∏ j : Fin s, (if yA.val.testBit j.val && (e' ⟨k + j.val, by omega⟩).2 then (-1 : ℂ) else 1)
  let phBob (v eL : Vec k) : ℂ :=
    ∏ j : Fin k, (if (eL j).1 && (v j).2 then (-1 : ℂ) else 1)
  let termFn : Fin (2 ^ s) → Fin (2 ^ s) → Vec m → Amplitude := fun yA yB e rA rB =>
    (if xTop (seqAct seq e) = xorFinBits yA yB ∧
        vecBot (seqAct seq e) = vecBot (seqAct seq (decode (xorFinBits yA yB))) then
      seqPhase seq e * phTop yA (seqAct seq e) *
        phBob (vecBot (seqAct seq (decode (xorFinBits yA yB)))) (vecBot (seqAct seq e))
    else 0) * bellSliceM m ψ e rA rB
  have hphTop_norm : ∀ yA e', ‖phTop yA e'‖ = 1 := fun yA e' => by
    unfold phTop; rw [norm_prod]
    exact Finset.prod_eq_one fun _ _ => by split_ifs <;> simp
  have hphBob_norm : ∀ v eL, ‖phBob v eL‖ = 1 := fun v eL => by
    unfold phBob; rw [norm_prod]
    exact Finset.prod_eq_one fun _ _ => by split_ifs <;> simp
  have hbranch : ∀ r : Fin (4 ^ m),
      let u := eqV.symm ⟨r.val, by simp [hcardV]⟩
      ∑' rb : ℕ, gateSeqCont t seq postSeq
          (onBob (bobPauli r.val) rb (onAlice (twirlInst m) r.val ψ)) =
      (1 / ((2 ^ s : ℕ) : ℝ)) * (1 / ((4 ^ m : ℕ) : ℝ)) *
        ∑ yA : Fin (2 ^ s), ∑ yB : Fin (2 ^ s),
          normSq (fun rA rB => ∑ e : Vec m, chi u e * termFn yA yB e rA rB) := by
    intro r u
    have hrb0 : ∀ rb, rb ≠ 0 → onBob (bobPauli r.val) rb (onAlice (twirlInst m) r.val ψ) = fun _ _ => 0 := by
      intro rb hrb
      simp only [bobPauli, r.isLt, ↓reduceDIte]
      exact onBob_qubitUnitaryInst_ne_zero m _ _ rb hrb _
    rw [tsum_eq_single 0 (fun rb hrb => by rw [hrb0 rb hrb, hgs0])]
    set ψu := onBob (bobPauli r.val) 0 (onAlice (twirlInst m) r.val ψ)
    have hψu_slice : ∀ e : Vec m, bellSliceM m ψu e =
        fun rA rB => ((1 / ((2 : ℂ) ^ m)) * chi u e) * bellSliceM m ψ e rA rB := by
      have hbp : bobPauli r.val = qubitUnitaryInst m (pauliEntryM m u) (pauliEntryM_unitary m u) := by
        simp [bobPauli, r.isLt, u]
      dsimp only [ψu]; rw [hbp]
      exact onAlice_twirl_bob_pauli r.val r.isLt ψ
    obtain ⟨ψC, hψC_eq, hψC_slice, hψC_norm⟩ := gateSeqCont_apply t seq hpost0 ψu
    have hψC_ne : normSqE ψC ≠ ⊤ := by
      rw [hψC_norm]
      have h1 := onAlice_normSqE_le (twirlInst m) r.val ψ hψ
      have h1ne : normSqE (onAlice (twirlInst m) r.val ψ) ≠ ⊤ := (h1.trans_lt hψ.lt_top).ne
      have h2 := onBob_normSqE_le (bobPauli r.val) 0 (onAlice (twirlInst m) r.val ψ) h1ne
      exact ((h2.trans h1).trans_lt hψ.lt_top).ne
    have hψC_sl : ∀ e : Vec m, bellSliceM (k + s) ψC (seqAct seq e) =
        fun rA rB => seqPhase seq e * ((1 / ((2 : ℂ) ^ (k + s))) * chi u e) * bellSliceM (k + s) ψ e rA rB := by
      intro e; ext rA rB
      have hs1 := congrFun (congrFun (hψC_slice e) rA) rB
      have hs2 := congrFun (congrFun (hψu_slice e) rA) rB
      rw [hs1, hs2]; ring
    rw [hψC_eq]
    dsimp only [postSeq]
    have hyA_sum : ∀ yA : ℕ, 2 ^ s ≤ yA →
        (∑' yB : ℕ, ∑' rc : ℕ, bellOverlap (2 ^ k)
          (onBob (bobCorr yA yB) rc (onBob (measureTopInst k s) yB (onAlice (measureTopInst k s) yA ψC)))) = 0 := by
      intro yA hyA
      have h0a := @onAlice_measureTop_ge k s yA hyA ψC
      have h0b : ∀ yB, onBob (measureTopInst k s) yB (fun _ _ => 0) = fun _ _ => 0 := fun _ => by ext; simp [onBob]
      have h0c : ∀ yB rc, onBob (bobCorr yA yB) rc (fun _ _ => 0) = fun _ _ => 0 := fun _ _ => by ext; simp [onBob]
      simp [h0a, h0b, h0c, hbo0]
    have hyB_sum : ∀ yA yB : ℕ, 2 ^ s ≤ yB →
        (∑' rc : ℕ, bellOverlap (2 ^ k)
          (onBob (bobCorr yA yB) rc (onBob (measureTopInst k s) yB (onAlice (measureTopInst k s) yA ψC)))) = 0 := by
      intro yA yB hyB
      have h0b := @onBob_measureTop_ge k s yB hyB (onAlice (measureTopInst k s) yA ψC)
      have h0c : ∀ rc, onBob (bobCorr yA yB) rc (fun _ _ => 0) = fun _ _ => 0 := fun _ => by ext; simp [onBob]
      simp [h0b, h0c, hbo0]
    rw [tsum_eq_sum (s := Finset.range (2 ^ s)) fun yA hyA => hyA_sum yA (by simpa [Finset.mem_range] using hyA)]
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun yA _ => ?_
    rw [tsum_eq_sum (s := Finset.range (2 ^ s)) fun yB hyB => hyB_sum yA.val yB (by simpa [Finset.mem_range] using hyB)]
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun yB _ => ?_
    have hy : yA.val < 2 ^ s ∧ yB.val < 2 ^ s := ⟨yA.isLt, yB.isLt⟩
    have hcorr_eq : bobCorr yA.val yB.val =
        qubitUnitaryInst k (pauliEntryM k (vecBot (seqAct seq (decode (xorFinBits yA yB)))))
          (pauliEntryM_unitary k _) := by simp [bobCorr, hy]
    rw [tsum_eq_single 0]
    · rw [hcorr_eq]
      exact distill_single_outcome seq decode u ψ ψC hψC_ne hψC_sl yA yB
    · intro rc hrc; rw [hcorr_eq, onBob_qubitUnitaryInst_ne_zero k _ _ rc hrc, hbo0]
  dsimp only [D]
  rw [tsum_eq_sum (s := Finset.range (4 ^ m)) fun r hr => by
    have hge : 4 ^ m ≤ r := by simpa [Finset.mem_range] using hr
    have h0 : onAlice (twirlInst m) r ψ = fun _ _ => 0 := by
      ext a b; unfold onAlice twirlInst twirlEntry
      refine (tsum_congr fun i => ?_).trans tsum_zero
      simp [show ¬ (r < 4 ^ m ∧ a / 2 ^ m = i / 2 ^ m) by intro ⟨h, _⟩; omega]
    have h0b : ∀ rb, onBob (bobPauli r) rb (fun _ _ => 0) = fun _ _ => 0 := fun _ => by ext; simp [onBob]
    simp [h0, h0b, hgs0]]
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_congr rfl fun r _ => hbranch r, ← Finset.mul_sum]
  let finToVec : Fin (4 ^ m) ≃ Vec m := (finCongr hcardV.symm).trans eqV.symm
  let S_pair : Fin (2 ^ s) → Fin (2 ^ s) → ℝ := fun yA yB =>
    ∑ u : Vec m, normSq (fun rA rB => ∑ e : Vec m, chi u e * termFn yA yB e rA rB)
  have hreidx : ∑ r : Fin (4 ^ m), ∑ yA : Fin (2 ^ s), ∑ yB : Fin (2 ^ s),
        normSq (fun rA rB => ∑ e : Vec m, chi (finToVec r) e * termFn yA yB e rA rB) =
      ∑ yA : Fin (2 ^ s), ∑ yB : Fin (2 ^ s), S_pair yA yB := by
    rw [finToVec.sum_comp (fun u => ∑ yA : Fin (2 ^ s), ∑ yB : Fin (2 ^ s),
      normSq (fun rA rB => ∑ e : Vec m, chi u e * termFn yA yB e rA rB))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  let indTerm : Fin (2 ^ s) → Fin (2 ^ s) → Vec m → ℝ := fun yA yB e =>
    if xTop (seqAct seq e) = xorFinBits yA yB ∧
        vecBot (seqAct seq e) = vecBot (seqAct seq (decode (xorFinBits yA yB))) then
      normSq (bellSliceM m ψ e) else 0
  have hparseval : ∀ yA yB : Fin (2 ^ s),
      (1 / ((4 ^ m : ℕ) : ℝ)) * S_pair yA yB = ∑ e : Vec m, indTerm yA yB e := by
    intro yA yB
    have hfin_e : ∀ e : Vec m, normSqE (termFn yA yB e) ≠ ⊤ := fun e => by
      dsimp only [termFn]; rw [normSqE_smul]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) (bellSliceM_normSqE_ne_top m hψ e)
    dsimp only [S_pair]
    rw [parseval_chi_normSq (termFn yA yB) hfin_e]
    rw [← mul_assoc, one_div_mul_cancel (by positivity : ((4 ^ m : ℕ) : ℝ) ≠ 0), one_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [termFn, indTerm]; rw [normSq_smul]
    split_ifs
    · simp [seqPhase_norm, hphTop_norm, hphBob_norm]
    · simp
  have hsum_y : ∀ e : Vec m,
      ∑ yA : Fin (2 ^ s), ∑ yB : Fin (2 ^ s), indTerm yA yB e =
      ((2 ^ s : ℕ) : ℝ) * (good e * normSq (bellSliceM m ψ e)) := by
    intro e
    have hinner : ∀ yA : Fin (2 ^ s),
        ∑ yB : Fin (2 ^ s), indTerm yA yB e = good e * normSq (bellSliceM m ψ e) := by
      intro yA
      let yB0 := xorFinBits yA (xTop (seqAct seq e))
      have hiff : ∀ yB : Fin (2 ^ s), xTop (seqAct seq e) = xorFinBits yA yB ↔ yB = yB0 := by
        intro yB; constructor
        · intro h; apply fin_eq_of_testBit; intro j
          have hj := congrArg (fun x : Fin (2 ^ s) => x.val.testBit j.val) h
          simp only [xorFinBits, yB0, bitsEquivFinPow_testBit] at hj ⊢
          rw [hj]; cases yA.val.testBit j.val <;> cases yB.val.testBit j.val <;> rfl
        · rintro rfl; apply fin_eq_of_testBit; intro j
          simp only [xorFinBits, yB0, bitsEquivFinPow_testBit]
          cases yA.val.testBit j.val <;> cases (xTop (seqAct seq e)).val.testBit j.val <;> rfl
      rw [Finset.sum_eq_single yB0]
      · have hxb : xorFinBits yA yB0 = xTop (seqAct seq e) := ((hiff yB0).mpr rfl).symm
        simp only [indTerm, hxb, true_and, good]
        split_ifs <;> simp
      · intro yB _ hyB
        have hne : xTop (seqAct seq e) ≠ xorFinBits yA yB := mt (hiff yB).mp hyB
        simp [indTerm, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (1 / ((2 ^ s : ℕ) : ℝ)) * (1 / ((4 ^ m : ℕ) : ℝ)) *
      ∑ r : Fin (4 ^ m), ∑ yA : Fin (2 ^ s), ∑ yB : Fin (2 ^ s),
        normSq (fun rA rB => ∑ e : Vec m, chi (finToVec r) e * termFn yA yB e rA rB) = bellTest m good ψ
  rw [hreidx, mul_assoc, Finset.mul_sum]
  simp_rw [Finset.mul_sum, hparseval]
  simp_rw [← Finset.mul_sum]
  calc (1 / ((2 ^ s : ℕ) : ℝ)) * ∑ yA : Fin (2 ^ s), ∑ yB : Fin (2 ^ s), ∑ e : Vec m, indTerm yA yB e
      = (1 / ((2 ^ s : ℕ) : ℝ)) * ∑ e : Vec m, ∑ yA : Fin (2 ^ s), ∑ yB : Fin (2 ^ s), indTerm yA yB e := by
          congr 1
          calc _ = ∑ yA : Fin (2 ^ s), ∑ e : Vec m, ∑ yB : Fin (2 ^ s), indTerm yA yB e :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
    _ = (1 / ((2 ^ s : ℕ) : ℝ)) * ∑ e : Vec m, ((2 ^ s : ℕ) : ℝ) * (good e * normSq (bellSliceM m ψ e)) := by
          congr 1; exact Finset.sum_congr rfl fun e _ => hsum_y e
    _ = bellTest m good ψ := by
          rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel (by positivity : ((2 ^ s : ℕ) : ℝ) ≠ 0), one_mul]
          rfl
end
end Part3

section Part4
open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise
open Filter Finset
open scoped ENNReal BigOperators Classical
noncomputable section

/-! ### 20. Hamming weight, rational Chernoff bounds, and main theorem -/

def p1Weight (p : P1) : ℕ := if p = (false, false) then 0 else 1

def vecWeight {m : ℕ} (e : Vec m) : ℕ := ∑ j : Fin m, p1Weight (e j)

lemma vecWeight_sum_prod {m : ℕ} (f : P1 → ℝ) :
    ∑ e : Vec m, ∏ j : Fin m, f (e j) = (∑ p : P1, f p) ^ m := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (p : P1) => f p)]
  simp

lemma sum_pow_weight_mul_prod {m : ℕ} (a : ℝ) (p : P1 → ℝ) :
    ∑ e : Vec m, a ^ (vecWeight e) * ∏ j : Fin m, p (e j) =
      (p (false, false) + a * (p (false, true) + p (true, false) + p (true, true))) ^ m := by
  have h1 : ∀ e : Vec m, a ^ (vecWeight e) * ∏ j : Fin m, p (e j) =
      ∏ j : Fin m, (a ^ (p1Weight (e j)) * p (e j)) := by
    intro e
    unfold vecWeight
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl fun e _ => h1 e, vecWeight_sum_prod (fun x => a ^ p1Weight x * p x)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_bool, p1Weight]
  ring

lemma typical_card_sq_bound (k m : ℕ) (hm : m = 4 * k) :
    let T : Finset (Vec m) := Finset.univ.filter (fun e => 2 * vecWeight e ≤ k)
    ((T.card : ℝ) / ((2 ^ (3 * k) : ℕ) : ℝ)) ^ 2 ≤ ((786432 : ℝ) / 823543) ^ k := by
  subst hm
  intro T
  let m := 4 * k
  have hsum : ∑ e : Vec m, ((1 / 21 : ℝ) ^ (vecWeight e)) ≤ ((8 / 7 : ℝ)) ^ m := by
    have h := sum_pow_weight_mul_prod (m := m) (1 / 21 : ℝ) (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.prod_const_one] at h
    rw [h]; norm_num
  have hlow : (T.card : ℝ) * ((1 / Real.sqrt 21 : ℝ) ^ k) ≤
      ∑ e : Vec m, (1 / 21 : ℝ) ^ (vecWeight e) := by
    calc (T.card : ℝ) * ((1 / Real.sqrt 21 : ℝ) ^ k)
        = ∑ _e ∈ T, (1 / Real.sqrt 21 : ℝ) ^ k := by simp
      _ ≤ ∑ e ∈ T, (1 / 21 : ℝ) ^ (vecWeight e) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hwt : 2 * vecWeight e ≤ k := (Finset.mem_filter.mp he).2
          have hsq : (1 / Real.sqrt 21 : ℝ) ^ (2 * vecWeight e) = (1 / 21 : ℝ) ^ (vecWeight e) := by
            rw [pow_mul, one_div_pow, Real.sq_sqrt (by norm_num), one_div_pow]
          rw [← hsq]
          exact pow_le_pow_of_le_one (by positivity)
            (by rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
                exact Real.one_le_sqrt.mpr (by norm_num))
            hwt
      _ ≤ ∑ e : Vec m, (1 / 21 : ℝ) ^ (vecWeight e) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  have hT_bound : (T.card : ℝ) * (1 / Real.sqrt 21 : ℝ) ^ k ≤ (8 / 7 : ℝ) ^ (4 * k) :=
    hlow.trans hsum
  have hT_sq : (T.card : ℝ) ^ 2 * (1 / 21 : ℝ) ^ k ≤ (8 / 7 : ℝ) ^ (8 * k) := by
    have hsq := pow_le_pow_left₀ (by positivity) hT_bound 2
    have hL : ((T.card : ℝ) * (1 / Real.sqrt 21 : ℝ) ^ k) ^ 2 = (T.card : ℝ) ^ 2 * (1 / 21 : ℝ) ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, one_div_pow, Real.sq_sqrt (by norm_num)]
    have hR : ((8 / 7 : ℝ) ^ (4 * k)) ^ 2 = (8 / 7 : ℝ) ^ (8 * k) := by
      rw [← pow_mul]; congr 1; omega
    rwa [hL, hR] at hsq
  have hT_le : (T.card : ℝ) ^ 2 ≤ (21 : ℝ) ^ k * (8 / 7 : ℝ) ^ (8 * k) := by
    have h21 : (0 : ℝ) < (21 : ℝ) ^ k := by positivity
    calc (T.card : ℝ) ^ 2
        = (21 : ℝ) ^ k * ((T.card : ℝ) ^ 2 * (1 / 21 : ℝ) ^ k) := by
            rw [one_div_pow]; field_simp
      _ ≤ (21 : ℝ) ^ k * (8 / 7 : ℝ) ^ (8 * k) := mul_le_mul_of_nonneg_left hT_sq h21.le
  have h2pow : ((2 ^ (3 * k) : ℕ) : ℝ) ^ 2 = (64 : ℝ) ^ k := by
    push_cast
    rw [← pow_mul, show 3 * k * 2 = 6 * k by omega, pow_mul]; norm_num
  rw [div_pow, h2pow]
  calc (T.card : ℝ) ^ 2 / (64 : ℝ) ^ k
      ≤ ((21 : ℝ) ^ k * (8 / 7 : ℝ) ^ (8 * k)) / (64 : ℝ) ^ k :=
          div_le_div_of_nonneg_right hT_le (by positivity)
    _ = ((786432 : ℝ) / 823543) ^ k := by
          rw [show (8 * k) = 8 * k from rfl, pow_mul (8 / 7 : ℝ) 8 k,
            ← mul_pow, ← div_pow]
          congr 1; norm_num

lemma atypical_prob_sq_bound (k m : ℕ) (hm : m = 4 * k) (p : P1 → ℝ) (hp_nn : ∀ e, 0 ≤ p e)
    (hp_sum : ∑ e : P1, p e = 1) (hp0 : (9 : ℝ) / 10 ≤ p (false, false)) :
    let T : Finset (Vec m) := Finset.univ.filter (fun e => 2 * vecWeight e ≤ k)
    (∑ e ∈ Finset.univ \ T, ∏ j : Fin m, p (e j)) ^ 2 ≤ ((7984925229121 : ℝ) / 8192000000000) ^ k := by
  subst hm
  intro T
  let m := 4 * k
  have hsum1 : p (false, false) + p (false, true) + p (true, false) + p (true, true) = 1 := by
    simp [Fintype.sum_prod_type, Fintype.sum_bool] at hp_sum; linarith
  have hperr : p (false, true) + p (true, false) + p (true, true) ≤ 1 / 10 := by linarith
  have hbase : p (false, false) + (5 / 4 : ℝ) * (p (false, true) + p (true, false) + p (true, true)) ≤ 41 / 40 := by linarith
  have hsum : ∑ e : Vec m, (5 / 4 : ℝ) ^ (vecWeight e) * ∏ j : Fin m, p (e j) ≤ (41 / 40 : ℝ) ^ m := by
    rw [sum_pow_weight_mul_prod]
    exact pow_le_pow_left₀ (by
      refine add_nonneg (hp_nn _) (mul_nonneg (by norm_num) ?_)
      exact add_nonneg (add_nonneg (hp_nn _) (hp_nn _)) (hp_nn _)) hbase m
  have hlow : (∑ e ∈ Finset.univ \ T, ∏ j : Fin m, p (e j)) * (Real.sqrt (5 / 4 : ℝ)) ^ k ≤
      ∑ e : Vec m, (5 / 4 : ℝ) ^ (vecWeight e) * ∏ j : Fin m, p (e j) := by
    rw [Finset.sum_mul]
    calc ∑ e ∈ Finset.univ \ T, (∏ j : Fin m, p (e j)) * (Real.sqrt (5 / 4 : ℝ)) ^ k
        ≤ ∑ e ∈ Finset.univ \ T, (5 / 4 : ℝ) ^ (vecWeight e) * ∏ j : Fin m, p (e j) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hwt : k < 2 * vecWeight e := by
            simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, not_le] at he
            exact he
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => hp_nn _)
          have hsq : (Real.sqrt (5 / 4 : ℝ)) ^ (2 * vecWeight e) = (5 / 4 : ℝ) ^ (vecWeight e) := by
            rw [pow_mul, Real.sq_sqrt (by norm_num)]
          rw [← hsq]
          exact pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by norm_num)) hwt.le
      _ ≤ ∑ e : Vec m, (5 / 4 : ℝ) ^ (vecWeight e) * ∏ j : Fin m, p (e j) :=
          Finset.sum_le_univ_sum_of_nonneg fun e =>
            mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hp_nn _)
  have hprob_sq : (∑ e ∈ Finset.univ \ T, ∏ j : Fin m, p (e j)) ^ 2 * (5 / 4 : ℝ) ^ k ≤ (41 / 40 : ℝ) ^ (8 * k) := by
    have hsq := pow_le_pow_left₀
      (mul_nonneg (Finset.sum_nonneg fun e _ => Finset.prod_nonneg fun j _ => hp_nn _) (by positivity))
      (hlow.trans hsum) 2
    have hL : ((∑ e ∈ Finset.univ \ T, ∏ j : Fin m, p (e j)) * (Real.sqrt (5 / 4 : ℝ)) ^ k) ^ 2 =
        (∑ e ∈ Finset.univ \ T, ∏ j : Fin m, p (e j)) ^ 2 * (5 / 4 : ℝ) ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]
    have hR : ((41 / 40 : ℝ) ^ (4 * k)) ^ 2 = (41 / 40 : ℝ) ^ (8 * k) := by
      rw [← pow_mul]; congr 1; omega
    rwa [hL, hR] at hsq
  calc (∑ e ∈ Finset.univ \ T, ∏ j : Fin m, p (e j)) ^ 2
      ≤ (41 / 40 : ℝ) ^ (8 * k) / (5 / 4 : ℝ) ^ k := (le_div_iff₀ (by positivity)).mpr hprob_sq
    _ = ((7984925229121 : ℝ) / 8192000000000) ^ k := by
          rw [pow_mul (41 / 40 : ℝ) 8 k, ← div_pow]
          congr 1; norm_num

lemma exists_good_distill_at_k {t : ℝ} (ht0 : 0 < t) {n : ℕ}
    {f : Amplitude → ℝ} (hf : Protocol t 2 n f) (hF : (9 : ℝ) / 10 ≤ f initial) (k : ℕ) :
    ∃ g : Amplitude → ℝ, Protocol t (2 ^ k) (4 * k * n) g ∧
      1 - Real.sqrt (((7984925229121 : ℝ) / 8192000000000) ^ k) -
          Real.sqrt (((786432 : ℝ) / 823543) ^ k) ≤ g initial := by
  obtain ⟨F1, hF1, hF1_eq⟩ := protocol_to_cont hf
  obtain ⟨hp_nn, hp_sum, hm_ex⟩ := bellDist_m_copies ht0 hF1
  let p : P1 → ℝ := fun e => F1 (fun φ => normSq (bellSliceM 1 φ (fun _ => e))) initial
  have hp0 : (9 : ℝ) / 10 ≤ p (false, false) := by
    refine hF.trans_eq ?_
    rw [← hF1_eq]
    refine hF1.congr_on_valid ht0 (fun φ hφ => ?_) initial normSqE_initial_ne_top
    exact (bellSliceM_zero_normSq 1 φ hφ).symm
  let s := 3 * k
  let T : Finset (Vec (k + s)) := Finset.univ.filter (fun e => 2 * vecWeight e ≤ k)
  let prob : Vec (k + s) → ℝ := fun e => ∏ j : Fin (k + s), p (e j)
  have hprob_nn : ∀ e, 0 ≤ prob e := fun e => Finset.prod_nonneg fun j _ => hp_nn _
  have hprob_sum : ∑ e : Vec (k + s), prob e = 1 := by
    rw [vecWeight_sum_prod, hp_sum, one_pow]
  -- Pair weight W(d) = ∑_{e ∈ T, xorVec e d ∈ T} prob e
  let W : Vec (k + s) → ℝ := fun d => ∑ e ∈ T, if xorVec e d ∈ T then prob e else 0
  have hW_nn : ∀ d, 0 ≤ W d := fun d =>
    Finset.sum_nonneg fun e _ => by split_ifs <;> [exact hprob_nn e; exact le_rfl]
  obtain ⟨seq, hseq⟩ := exists_good_clifford s (by omega : s ≤ k + s) W hW_nn
  have hsub_eq : k + s - s = k := by omega
  rw [hsub_eq] at hseq
  have hW_tot : ∑ d : Vec (k + s), (if d ≠ (fun _ => (false, false)) then W d else 0) ≤ (T.card : ℝ) := by
    calc ∑ d : Vec (k + s), (if d ≠ (fun _ => (false, false)) then W d else 0)
        ≤ ∑ d : Vec (k + s), W d := Finset.sum_le_sum fun d _ => by
            split_ifs <;> [exact le_rfl; exact hW_nn d]
      _ = ∑ e ∈ T, prob e * ((Finset.univ.filter (fun d : Vec (k + s) => xorVec e d ∈ T)).card : ℝ) := by
            dsimp only [W]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ T, prob e * (T.card : ℝ) := by
            refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hprob_nn e)
            have hc : (Finset.univ.filter (fun d : Vec (k + s) => xorVec e d ∈ T)).card = T.card := by
              refine Finset.card_bij (fun d _ => xorVec e d)
                (fun d hd => (Finset.mem_filter.mp hd).2)
                (fun d1 _ d2 _ h => by
                  have := congrArg (xorVec e) h
                  simpa [xorVec_cancel_left] using this)
                (fun e' he' => ⟨xorVec e e',
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [xorVec_cancel_left] using he'⟩,
                  xorVec_cancel_left e e'⟩)
            exact_mod_cast hc.le
      _ = (∑ e ∈ T, prob e) * (T.card : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (T.card : ℝ) := mul_le_mul_of_nonneg_right
            ((Finset.sum_le_univ_sum_of_nonneg hprob_nn).trans_eq hprob_sum) (Nat.cast_nonneg _)
      _ = (T.card : ℝ) := one_mul _
  let decode : Fin (2 ^ s) → Vec (k + s) := fun x =>
    if h : ∃ e ∈ T, xTop (seqAct seq e) = x then h.choose
    else fun _ => (false, false)
  obtain ⟨D, hD, hD_eq⟩ := distill_after_copies ht0 seq decode
  obtain ⟨Fm, hFm, hFm_eq⟩ := hm_ex (k + s)
  let good : Vec (k + s) → ℝ := fun e =>
    if vecBot (seqAct seq e) = vecBot (seqAct seq (decode (xTop (seqAct seq e)))) then 1 else 0
  have hD_prot : Protocol t (2 ^ k) (4 * k * n) (Fm D) := by
    have := hFm.apply_protocol hD
    rwa [show (k + s) * n + 0 = 4 * k * n by dsimp only [s]; ring] at this
  refine ⟨Fm D, hD_prot, ?_⟩
  have hgood0 : ∀ e, 0 ≤ good e := fun e => by dsimp [good]; split_ifs <;> norm_num
  have hgood1 : ∀ e, good e ≤ 1 := fun e => by dsimp [good]; split_ifs <;> norm_num
  have hgood_eval : Fm D initial = ∑ e : Vec (k + s), good e * prob e := by
    rw [hFm.congr_on_valid ht0 hD_eq initial normSqE_initial_ne_top]
    exact hFm_eq good hgood0 hgood1
  rw [hgood_eval]
  -- Bad typical errors are bounded by `bad_s(seq)`!
  have hbad_T : ∑ e ∈ T, (if good e = 0 then prob e else 0) ≤
      ∑ d : Vec (k + s), if isBadDiff k (seqAct seq d) then W d else 0 := by
    have h1 : ∑ e ∈ T, (if good e = 0 then prob e else 0) ≤
        ∑ e ∈ T, ∑ e' ∈ T, if isBadDiff k (seqAct seq (xorVec e e')) then prob e else 0 := by
      refine Finset.sum_le_sum fun e he => ?_
      by_cases hg : good e = 0
      · simp only [hg, ↓reduceIte]
        have hne_bot : vecBot (seqAct seq e) ≠ vecBot (seqAct seq (decode (xTop (seqAct seq e)))) := by
          dsimp [good] at hg; split_ifs at hg with h
          · norm_num at hg
          · exact h
        have hex : ∃ e' ∈ T, xTop (seqAct seq e') = xTop (seqAct seq e) := ⟨e, he, rfl⟩
        let e' := hex.choose
        have he'_mem : e' ∈ T := hex.choose_spec.1
        have he'_top : xTop (seqAct seq e') = xTop (seqAct seq e) := hex.choose_spec.2
        have hdec : decode (xTop (seqAct seq e)) = e' := by
          dsimp [decode]; rw [dif_pos hex]
        have hbad : isBadDiff k (seqAct seq (xorVec e e')) := by
          refine ⟨fun j hj => ?_, ?_⟩
          · have hjs : j.val - k < s := by have := j.isLt; omega
            have hx := congrArg (fun z : Fin (2 ^ s) => z.val.testBit (⟨j.val - k, hjs⟩ : Fin s).val) he'_top
            rw [xTop, xTop, bitsEquivFinPow_testBit, bitsEquivFinPow_testBit] at hx
            have hj_eq : (⟨k + (j.val - k), by omega⟩ : Fin (k + s)) = j := Fin.ext (by dsimp only; omega)
            rw [hj_eq] at hx
            rw [seqAct_xor]
            change xor (seqAct seq e j).1 (seqAct seq e' j).1 = false
            rw [hx]; cases (seqAct seq e j).1 <;> rfl
          · by_contra hall; push Not at hall; apply hne_bot
            rw [hdec]; funext j
            have h0 := hall ⟨j.val, by omega⟩ j.isLt
            rw [seqAct_xor] at h0
            have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
            simp only [xorVec, xorP1] at h1 h2
            refine Prod.ext ?_ ?_
            · change (seqAct seq e ⟨j.val, by omega⟩).1 = (seqAct seq e' ⟨j.val, by omega⟩).1
              rcases h1a : (seqAct seq e ⟨j.val, by omega⟩).1 with _ | _ <;>
              rcases h1b : (seqAct seq e' ⟨j.val, by omega⟩).1 with _ | _ <;>
                simp [h1a, h1b] at h1 ⊢
            · change (seqAct seq e ⟨j.val, by omega⟩).2 = (seqAct seq e' ⟨j.val, by omega⟩).2
              rcases h2a : (seqAct seq e ⟨j.val, by omega⟩).2 with _ | _ <;>
              rcases h2b : (seqAct seq e' ⟨j.val, by omega⟩).2 with _ | _ <;>
                simp [h2a, h2b] at h2 ⊢
        calc prob e = (if isBadDiff k (seqAct seq (xorVec e e')) then prob e else 0) := by simp [hbad]
          _ ≤ ∑ e'' ∈ T, if isBadDiff k (seqAct seq (xorVec e e'')) then prob e else 0 :=
              Finset.single_le_sum (f := fun e'' => if isBadDiff k (seqAct seq (xorVec e e'')) then prob e else 0)
                (fun _ _ => by split_ifs <;> [exact hprob_nn e; exact le_rfl]) he'_mem
      · simp only [hg, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hprob_nn e; exact le_rfl]
    refine h1.trans_eq ?_
    have hrhs : ∑ d : Vec (k + s), (if isBadDiff k (seqAct seq d) then W d else 0) =
        ∑ e ∈ T, ∑ d : Vec (k + s),
          if isBadDiff k (seqAct seq d) ∧ xorVec e d ∈ T then prob e else 0 := by
      dsimp only [W]
      simp_rw [show ∀ d, (if isBadDiff k (seqAct seq d) then ∑ e ∈ T, (if xorVec e d ∈ T then prob e else 0) else 0) =
          ∑ e ∈ T, if isBadDiff k (seqAct seq d) ∧ xorVec e d ∈ T then prob e else 0 from fun d => by
        split_ifs with h <;> simp [h]]
      exact Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun e _ => ?_
    have heq_f : ∑ d : Vec (k + s), (if isBadDiff k (seqAct seq d) ∧ xorVec e d ∈ T then prob e else 0) =
        ∑ d ∈ Finset.univ.filter (fun d => xorVec e d ∈ T),
          if isBadDiff k (seqAct seq d) then prob e else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => by by_cases h1 : isBadDiff k (seqAct seq d) <;> by_cases h2 : xorVec e d ∈ T <;> simp [h1, h2]
    rw [heq_f]
    refine Finset.sum_bij (fun e' _ => xorVec e e')
      (fun e' he' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [xorVec_cancel_left] using he'⟩)
      (fun e1 _ e2 _ h => by have := congrArg (xorVec e) h; simpa [xorVec_cancel_left] using this)
      (fun d hd => ⟨xorVec e d, (Finset.mem_filter.mp hd).2, xorVec_cancel_left e d⟩)
      (fun _ _ => rfl)
  -- Combine: ∑ good e * prob e ≥ ∑_{e ∈ T} prob e - ∑_{e ∈ T, good e = 0} prob e
  have hmain_lb : 1 - (∑ e ∈ Finset.univ \ T, prob e) - ((T.card : ℝ) / ((2 ^ (3 * k) : ℕ) : ℝ)) ≤
      ∑ e : Vec (k + s), good e * prob e := by
    have hsplit : ∑ e ∈ T, prob e + ∑ e ∈ Finset.univ \ T, prob e = 1 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _), hprob_sum]
    have hT_good : ∑ e ∈ T, prob e - ∑ e ∈ T, (if good e = 0 then prob e else 0) =
        ∑ e ∈ T, good e * prob e := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : vecBot (seqAct seq e) = vecBot (seqAct seq (decode (xTop (seqAct seq e)))) <;>
        simp [good, h]
    have hbad_bound : ∑ d : Vec (k + s), (if isBadDiff k (seqAct seq d) then W d else 0) ≤
        (T.card : ℝ) / ((2 ^ (3 * k) : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ (3 * k) : ℕ) : ℝ))]
      push_cast; rw [mul_comm]
      exact hseq.trans hW_tot
    have hsub_sum : ∑ e ∈ T, good e * prob e ≤ ∑ e : Vec (k + s), good e * prob e :=
      Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (hgood0 e) (hprob_nn e)
    linarith [hbad_T.trans hbad_bound]
  -- Apply the two rational Chernoff bounds!
  have hsq1 := atypical_prob_sq_bound k (k + s) (by omega) p hp_nn hp_sum hp0
  have hsq2 := typical_card_sq_bound k (k + s) (by omega)
  have hprob_out_le : ∑ e ∈ Finset.univ \ T, prob e ≤
      Real.sqrt (((7984925229121 : ℝ) / 8192000000000) ^ k) := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun e _ => hprob_nn e)]
    exact Real.sqrt_le_sqrt hsq1
  have hcard_le : (T.card : ℝ) / ((2 ^ (3 * k) : ℕ) : ℝ) ≤
      Real.sqrt (((786432 : ℝ) / 823543) ^ k) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (T.card : ℝ) / ((2 ^ (3 * k) : ℕ) : ℝ))]
    exact Real.sqrt_le_sqrt hsq2
  linarith

end
end Part4
end QtwH3

section Solution
open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise
open Filter Finset
open scoped ENNReal BigOperators Classical


theorem OMA.solution :
    OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R1.H3 := by
  intro δ n hδ0 hδ1 hn ⟨f, hf, hF⟩
  have ht0 : 0 < 1 - δ := by linarith
  refine ⟨by positivity, ?_⟩
  let g : ℕ → Amplitude → ℝ := fun N =>
    let k := N / (4 * n)
    let rem := N - 4 * k * n
    let hbase := QtwH3.exists_good_distill_at_k ht0 hf hF k
    (QtwH3.dummyTransmit_iter ht0 hbase.choose_spec.1 rem).choose
  -- Check `2 ^ ⌊N * (1/(4n))⌋₊ = 2 ^ (N / (4n))` and `rem + 4*k*n = N`!
  have hfloor : ∀ N : ℕ, ⌊(N : ℝ) * (1 / (4 * (n : ℝ)))⌋₊ = N / (4 * n) := by
    intro N
    have h4n : 0 < 4 * n := by omega
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · have := Nat.div_mul_le_self N (4 * n)
      have hle : ((N / (4 * n) * (4 * n) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      push_cast at hle
      have hpos : (0 : ℝ) < 4 * (n : ℝ) := by positivity
      calc ((N / (4 * n) : ℕ) : ℝ)
          = (((N / (4 * n) : ℕ) : ℝ) * (4 * (n : ℝ))) * (1 / (4 * (n : ℝ))) := by field_simp
        _ ≤ (N : ℝ) * (1 / (4 * (n : ℝ))) := mul_le_mul_of_nonneg_right hle (by positivity)
    · have := Nat.lt_div_mul_add h4n (a := N)
      have hlt : (N : ℝ) < ((N / (4 * n) + 1) * (4 * n) : ℕ) := by
        exact_mod_cast (show N < (N / (4 * n) + 1) * (4 * n) by nlinarith)
      push_cast at hlt
      have hpos : (0 : ℝ) < 4 * (n : ℝ) := by positivity
      calc (N : ℝ) * (1 / (4 * (n : ℝ)))
          < ((((N / (4 * n) : ℕ) : ℝ) + 1) * (4 * (n : ℝ))) * (1 / (4 * (n : ℝ))) :=
              mul_lt_mul_of_pos_right hlt (by positivity)
        _ = ((N / (4 * n) : ℕ) : ℝ) + 1 := by field_simp
  refine ⟨g, fun N => ?_, ?_⟩
  · dsimp only [g]
    rw [hfloor N]
    have h4n : 4 * (N / (4 * n)) * n ≤ N := by
      have := Nat.div_mul_le_self N (4 * n); nlinarith
    have hprot := (QtwH3.dummyTransmit_iter ht0
      (QtwH3.exists_good_distill_at_k ht0 hf hF (N / (4 * n))).choose_spec.1
      (N - 4 * (N / (4 * n)) * n)).choose_spec.1
    have heq : N - 4 * (N / (4 * n)) * n + 4 * (N / (4 * n)) * n = N := by omega
    convert hprot using 1
    exact heq.symm
  · -- Tendsto g N initial → 1 as N → ∞ via squeeze theorem!
    have hle1 : ∀ N, g N initial ≤ 1 := by
      intro N
      have hprot := (QtwH3.dummyTransmit_iter ht0
        (QtwH3.exists_good_distill_at_k ht0 hf hF (N / (4 * n))).choose_spec.1
        (N - 4 * (N / (4 * n)) * n)).choose_spec.1
      exact (QtwH3.protocol_le_normSq ht0 hprot initial QtwH3.normSqE_initial_ne_top).trans_eq
        QtwH3.normSq_initial
    have hge : ∀ N,
        1 - Real.sqrt (((7984925229121 : ℝ) / 8192000000000) ^ (N / (4 * n))) -
            Real.sqrt (((786432 : ℝ) / 823543) ^ (N / (4 * n))) ≤ g N initial := by
      intro N
      dsimp only [g]
      rw [(QtwH3.dummyTransmit_iter ht0
        (QtwH3.exists_good_distill_at_k ht0 hf hF (N / (4 * n))).choose_spec.1
        (N - 4 * (N / (4 * n)) * n)).choose_spec.2 initial]
      exact (QtwH3.exists_good_distill_at_k ht0 hf hF (N / (4 * n))).choose_spec.2
    have hdiv_top : Tendsto (fun N : ℕ => N / (4 * n)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b * (4 * n), fun N hN =>
        (Nat.le_div_iff_mul_le (by omega : 0 < 4 * n)).mpr hN⟩
    have h1 : Tendsto (fun N : ℕ =>
        Real.sqrt (((7984925229121 : ℝ) / 8192000000000) ^ (N / (4 * n)))) atTop (nhds 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7984925229121 : ℝ) / 8192000000000)
        (by norm_num) (by norm_num)
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp (hp.comp hdiv_top)
    have h2 : Tendsto (fun N : ℕ =>
        Real.sqrt (((786432 : ℝ) / 823543) ^ (N / (4 * n)))) atTop (nhds 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (786432 : ℝ) / 823543)
        (by norm_num) (by norm_num)
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp (hp.comp hdiv_top)
    have hlow : Tendsto (fun N : ℕ =>
        1 - Real.sqrt (((7984925229121 : ℝ) / 8192000000000) ^ (N / (4 * n))) -
            Real.sqrt (((786432 : ℝ) / 823543) ^ (N / (4 * n)))) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.sub h1).sub h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hge hle1

end Solution

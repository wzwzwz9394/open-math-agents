import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1

private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def modulus (u : Quad) : ℕ := u.1 * u.2.1 * u.2.2.1 * u.2.2.2

private noncomputable def smallDivisor (L : ℝ) (q : ℕ) : ℕ :=
  (insert 1 (q.divisors.filter (· ≤ ⌊L⌋₊))).max' (by simp)

private noncomputable def projected (n q d : ℕ) : ℝ :=
  if n.Coprime q ∧ n ≡ 1 [MOD d] then (d.totient : ℝ) / (q.totient : ℝ) else 0

private noncomputable def smoothSlice (x a b α : ℝ) : Finset ℕ :=
  let z₀ := ⌊x ^ ((1 : ℝ) / log (log x) ^ 3)⌋₊
  let y₁ := ⌊x ^ ((1 : ℝ) / (4 * log (log x)))⌋₊
  (Ioc ⌊a * x ^ α⌋₊ ⌊b * x ^ α⌋₊).filter
    (fun n => (∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p) < y₁)

private noncomputable def fineDiscrepancy (L : ℝ) (n : ℕ) (u : Quad) : ℝ :=
  (if n ≡ 1 [MOD modulus u] then (1 : ℝ) else 0) -
    projected n (modulus u) (smallDivisor L (modulus u))

private noncomputable def moduli (x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ) (rough : Bool) : Finset Quad :=
  let I := smoothSlice x
  let Im0 := I m₁ m₂ (293 / 625)
  let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
  I r₁ r₂ (1249 / 40000) ×ˢ (I s₁ s₂ (1247 / 80000) ×ˢ (I t₁ t₂ (1247 / 80000) ×ˢ Im))


private def siegelBound (x : ℝ) (B A' N N' : ℕ) (β : ℕ → ℝ) : Prop :=
  ∀ d r k : ℕ, 1 ≤ d → (d : ℝ) ≤ log x ^ B → Nat.Coprime r d → 1 ≤ k → (k : ℝ) ≤ 2 * x →
  |(∑ b ∈ (Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k), β b) -
  ((1 : ℝ) / (Nat.totient d : ℝ)) *
  (∑ b ∈ (Ioc N N').filter (fun b => Nat.Coprime b (d * k)), β b)| ≤
  (k.divisors.card : ℝ) * (N' : ℝ) / log x ^ A'

private noncomputable def band (y : ℝ) : Finset ℕ := Ioc ⌊y⌋₊ ⌊(9 / 8 : ℝ) * y⌋₊

private noncomputable def fullBox (R S T U : ℝ) : Finset Quad := band R ×ˢ (band S ×ˢ (band T ×ˢ band U))

private noncomputable def divisorWeight (q : ℕ) : ℝ := (q.divisors.card : ℝ) / (q.totient : ℝ)

private noncomputable def baseline (n q : ℕ) : ℝ :=
  if n.Coprime q then 1 / (q.totient : ℝ) else 0

private theorem smallDivisor_spec {L : ℝ} {q : ℕ} (hL : 1 ≤ L) :
    1 ≤ smallDivisor L q ∧ (smallDivisor L q : ℝ) ≤ L ∧ smallDivisor L q ∣ q := by
  have hh := max'_mem (insert 1 (q.divisors.filter (· ≤ ⌊L⌋₊))) (by simp)
  change smallDivisor L q ∈ _ at hh
  rcases mem_insert.mp hh with he | hf
  · simp [he, hL]
  · obtain ⟨hm, hb⟩ := mem_filter.mp hf
    have hd := (Nat.mem_divisors.mp hm).1
    have hn := (Nat.mem_divisors.mp hm).2
    have hp : 0 < smallDivisor L q := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
    exact ⟨hp, (Nat.cast_le.mpr hb).trans (Nat.floor_le (by linarith)), hd⟩

private theorem residue_inverse {a d : ℕ} (ha : a.Coprime d) :
    ∃ r : ℕ, r.Coprime d ∧ ∀ b : ℕ, (a * b ≡ 1 [MOD d]) ↔ b ≡ r [MOD d] := by
  let r := ((a : ZMod d)⁻¹).val
  have hr : a * r ≡ 1 [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_mul, Nat.cast_one] using ZMod.mul_val_inv ha
  refine ⟨r, Nat.coprime_of_mul_modEq_one a (by simpa only [mul_comm] using hr), ?_⟩
  intro b
  constructor
  · intro hb
    exact (hb.trans hr.symm).cancel_left_of_coprime ha.symm
  · intro hb
    exact (hb.mul_left a).trans hr

private theorem correction_bound (J : Finset ℕ) (β : ℕ → ℝ) {a q d : ℕ} {D : ℝ}
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hdq : d ∣ q) (hD : 0 ≤ D)
    (hsw : ∀ r : ℕ, r.Coprime d →
      |(∑ b ∈ J.filter (fun b => b ≡ r [MOD d] ∧ b.Coprime q), β b) -
        (1 / (d.totient : ℝ)) * (∑ b ∈ J.filter (fun b => b.Coprime (d * q)), β b)| ≤
        (q.divisors.card : ℝ) * D) :
    |∑ b ∈ J, β b * (projected (a * b) q d - baseline (a * b) q)| ≤
      (d.totient : ℝ) * divisorWeight q * D := by
  by_cases ha : a.Coprime q
  · obtain ⟨r, hr, hres⟩ := residue_inverse (ha.coprime_dvd_right hdq)
    have hcop : ∀ b : ℕ, b.Coprime (d * q) ↔ b.Coprime q := by
      intro b
      rw [Nat.coprime_mul_iff_right]
      exact ⟨And.right, fun hb => ⟨hb.coprime_dvd_right hdq, hb⟩⟩
    have hab (b : ℕ) : (a * b).Coprime q ↔ b.Coprime q :=
      Nat.coprime_mul_iff_left.trans (and_iff_right ha)
    have h₁ : (∑ b ∈ J, β b * projected (a * b) q d) =
        (d.totient : ℝ) / (q.totient : ℝ) *
          ∑ b ∈ J.filter (fun b => b ≡ r [MOD d] ∧ b.Coprime q), β b := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      have ht : ((a * b).Coprime q ∧ a * b ≡ 1 [MOD d]) ↔
          (b ≡ r [MOD d] ∧ b.Coprime q) :=
        (and_congr (hab b) (hres b)).trans and_comm
      by_cases hb : b ≡ r [MOD d] ∧ b.Coprime q
      · rw [projected, if_pos (ht.mpr hb), if_pos hb, mul_comm]
      · rw [projected, if_neg (fun hh => hb (ht.mp hh)), if_neg hb, mul_zero]
    have h₂ : (∑ b ∈ J, β b * baseline (a * b) q) =
        1 / (q.totient : ℝ) * ∑ b ∈ J.filter (fun b => b.Coprime (d * q)), β b := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      have ht := (hab b).trans (hcop b).symm
      by_cases hb : b.Coprime (d * q)
      · rw [baseline, if_pos (ht.mpr hb), if_pos hb, mul_comm]
      · rw [baseline, if_neg (fun hh => hb (ht.mp hh)), if_neg hb, mul_zero]
    have hφd : (d.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hd).ne'
    have hφq : (q.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    simp_rw [mul_sub, Finset.sum_sub_distrib, h₁, h₂]
    rw [show 1 / (q.totient : ℝ) =
        ((d.totient : ℝ) / (q.totient : ℝ)) * (1 / (d.totient : ℝ)) by
          field_simp]
    rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ ((d.totient : ℝ) / (q.totient : ℝ)) * ((q.divisors.card : ℝ) * D) :=
        mul_le_mul_of_nonneg_left (hsw r hr) (by positivity)
      _ = _ := by unfold divisorWeight; ring
  · have hnot (b : ℕ) : ¬ (a * b).Coprime q := fun hb => ha (Nat.coprime_mul_iff_left.mp hb).1
    simp only [projected, baseline, hnot, false_and, if_false,
      sub_self, mul_zero, Finset.sum_const_zero, abs_zero]
    exact mul_nonneg (by unfold divisorWeight; positivity) hD

private theorem four_le {a b c d A B C D : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) (hD : d ≤ D) :
    a * b * c * d ≤ A * B * C * D :=
  mul_le_mul
    (mul_le_mul (mul_le_mul hA hB hb (ha.trans hA)) hC hc
      (mul_nonneg (ha.trans hA) (hb.trans hB))) hD hd
    (mul_nonneg (mul_nonneg (ha.trans hA) (hb.trans hB)) (hc.trans hC))

private theorem band_bounds {y : ℝ} (hy : 1 ≤ y) {n : ℕ} (hn : n ∈ band y) :
    y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 9 / 8 * y := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
  exact ⟨((Nat.floor_lt (by linarith)).mp hl).le,
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))⟩

private theorem box_modulus_bounds {R S T U x : ℝ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    (hT : 1 ≤ T) (hU : 1 ≤ U) (hprod : R * S * T * U ≤ x)
    {u : Quad} (hu : u ∈ fullBox R S T U) : 1 ≤ modulus u ∧ (modulus u : ℝ) ≤ 2 * x := by
  simp only [fullBox, Finset.mem_product] at hu
  obtain ⟨hr, hs, ht, hm⟩ := hu
  have hr' := band_bounds hR hr
  have hs' := band_bounds hS hs
  have ht' := band_bounds hT ht
  have hm' := band_bounds hU hm
  have hlow := four_le (by linarith : 0 ≤ R) (by linarith : 0 ≤ S)
    (by linarith : 0 ≤ T) (by linarith : 0 ≤ U) hr'.1 hs'.1 ht'.1 hm'.1
  have hhi := four_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hr'.2 hs'.2 ht'.2 hm'.2
  have h1 : 1 ≤ R * S * T * U := by
    simpa using four_le (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) (by norm_num) (by norm_num)
      hR hS hT hU
  constructor
  · exact_mod_cast (show (1 : ℝ) ≤ (modulus u : ℝ) by simpa only [modulus, Nat.cast_mul] using h1.trans hlow)
  · push_cast [modulus]
    calc
      _ ≤ (9 / 8 * R) * (9 / 8 * S) * (9 / 8 * T) * (9 / 8 * U) := hhi
      _ = (9 / 8 : ℝ) ^ 4 * (R * S * T * U) := by ring
      _ ≤ 2 * x := by nlinarith only [h1, hprod]

private theorem filtered_band_subset {a b y : ℝ} (ha : 1 ≤ a) (hb : b ≤ 9 / 8)
    (hy : 0 ≤ y) (g : ℕ → Prop) [DecidablePred g] :
    (Ioc ⌊a * y⌋₊ ⌊b * y⌋₊).filter g ⊆ band y := by
  intro n hn
  obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.floor_mono (le_mul_of_one_le_left hy ha)) hl,
    hu.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hb hy))⟩

private theorem divisorWeight_nonneg (q : ℕ) : 0 ≤ divisorWeight q := by
  unfold divisorWeight
  positivity

private theorem log_error_budget {x : ℝ} (hx : 1 ≤ x) (hxlog : 2 ≤ log x)
    {A B A' M' N' : ℕ} (hA' : A + 1 + B + 20 ≤ A')
    (hprodhi : ((M' * N' : ℕ) : ℝ) ≤ 2 * x) :
    ((M' : ℝ) * log x ^ B * ((N' : ℝ) / log x ^ A')) * log x ^ (16 : ℕ) ≤
      x / log x ^ (A + 1) := by
  have hlog1 : 1 ≤ log x := by linarith
  have hlogpos : 0 < log x := by linarith
  have hnum : (M' : ℝ) * (N' : ℝ) ≤ 2 * x := by exact_mod_cast hprodhi
  have hfour : log x ^ (A + 1 + B + 16 + 1) ≤ log x ^ A' :=
    pow_le_pow_right₀ hlog1 (by omega)
  have hstrong : 2 * (log x ^ (A + 1) * log x ^ B * log x ^ (16 : ℕ)) ≤ log x ^ A' := by
    refine (mul_le_mul_of_nonneg_right hxlog (by positivity)).trans ?_
    simpa only [pow_add, pow_one, mul_comm (log x)] using hfour
  rw [show (M' : ℝ) * log x ^ B * (↑N' / log x ^ A') * log x ^ (16 : ℕ) =
    ((M' : ℝ) * (N' : ℝ) * (log x ^ B * log x ^ (16 : ℕ))) / log x ^ A' by ring]
  apply (div_le_div_iff₀ (pow_pos hlogpos _) (pow_pos hlogpos _)).mpr
  calc
    _ ≤ (2 * x) * (log x ^ B * log x ^ (16 : ℕ)) * log x ^ (A + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity)) (by positivity)
    _ = x * (2 * (log x ^ (A + 1) * log x ^ B * log x ^ (16 : ℕ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hstrong (by positivity)
private noncomputable def cell (L : ℝ) (β : ℕ → ℝ) (a : ℕ) (v : Quad × ℕ) : ℝ :=
  β v.2 * fineDiscrepancy L (a * v.2) v.1

private noncomputable def diagonal {ι : Type*} (K : Finset ℕ) (V : Finset ι)
    (f : ℕ → ι → ℝ) : ℝ :=
  ∑ a ∈ K, ∑ v ∈ V, f a v ^ 2

private noncomputable def offDiagonal {ι : Type*} (K : Finset ℕ) (V : Finset ι)
    (f : ℕ → ι → ℝ) : ℝ :=
  ∑ a ∈ K, ∑ v ∈ V, ∑ w ∈ V.erase v, f a v * f a w

private theorem square_decomposition {ι : Type*} (K : Finset ℕ) (V : Finset ι)
    (f : ℕ → ι → ℝ) :
    (∑ a ∈ K, (∑ v ∈ V, f a v) ^ 2) = diagonal K V f + offDiagonal K V f := by
  unfold diagonal offDiagonal
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [pow_two, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [mul_sum, ← sum_erase_add _ _ hv]
  ring

private def largeFactor (u : Quad) : ℕ := u.2.2.2

private noncomputable def row (box : Finset Quad) (J : Finset ℕ)
    (β : ℕ → ℝ) (F : ℕ → Quad → ℝ) (a : ℕ) : ℝ :=
  ∑ u ∈ box, ∑ b ∈ J, β b * F (a * b) u

private noncomputable def hit (n : ℕ) (u : Quad) : ℝ :=
  if n ≡ 1 [MOD modulus u] then 1 else 0

private noncomputable def mean (n : ℕ) (u : Quad) : ℝ :=
  baseline n (modulus u)

private noncomputable def groupedMoment (f : ℝ → ℝ → ℝ)
    (box : Finset Quad) (K J : Finset ℕ) (β : ℕ → ℝ) : ℝ :=
  let G := box.image largeFactor
  (K.card : ℝ) * ((G.card : ℝ) *
    ∑ a ∈ K, ∑ m ∈ G,
      let fibre := box.filter (fun u => largeFactor u = m)
      f (row fibre J β hit a) (row fibre J β mean a))

private theorem row_sub (box : Finset Quad) (J : Finset ℕ)
    (β : ℕ → ℝ) (F H : ℕ → Quad → ℝ) (a : ℕ) :
    row box J β (fun n u => F n u - H n u) a =
      row box J β F a - row box J β H a := by
  simp only [row, mul_sub, sum_sub_distrib]

private theorem grouped_variance (box : Finset Quad) (K J : Finset ℕ) (β : ℕ → ℝ) :
    (K.card : ℝ) * (∑ a ∈ K, (row box J β (fun n u => hit n u - mean n u) a) ^ 2) ≤
      groupedMoment (fun h p => h * (h - p)) box K J β +
        groupedMoment (fun h p => p * (p - h)) box K J β := by
  let G := box.image largeFactor
  let R := fun a m => row (box.filter (fun u => largeFactor u = m)) J β
    (fun n u => hit n u - mean n u) a
  have hs (a : ℕ) : (∑ m ∈ G, R a m) = row box J β (fun n u => hit n u - mean n u) a :=
    sum_fiberwise_of_maps_to (g := largeFactor) (fun u hu => mem_image_of_mem _ hu) _
  have hv (a : ℕ) : (row box J β (fun n u => hit n u - mean n u) a) ^ 2 ≤
      (G.card : ℝ) * ∑ m ∈ G, (R a m) ^ 2 := by
    rw [← hs]
    exact sq_sum_le_card_mul_sum_sq
  calc
    _ ≤ (K.card : ℝ) * ∑ a ∈ K, (G.card : ℝ) * ∑ m ∈ G, (R a m) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => hv a)) (Nat.cast_nonneg _)
    _ = _ := by
      have hpoly (h p : ℝ) : (h - p) ^ 2 = h * (h - p) + p * (p - h) := by ring
      simp only [groupedMoment, ← mul_sum, ← sum_add_distrib, ← mul_add, R, G, row_sub, hpoly]

private theorem offDiagonal_le_row (box : Finset Quad) (K J : Finset ℕ)
    (β : ℕ → ℝ) (L : ℝ) :
    offDiagonal K (box ×ˢ J) (cell L β) ≤
      ∑ a ∈ K, (row box J β (fineDiscrepancy L) a) ^ 2 := by
  have hrow (a : ℕ) : (∑ v ∈ box ×ˢ J, cell L β a v) =
      row box J β (fineDiscrepancy L) a := by
    rw [sum_product]
    rfl
  simp_rw [← hrow]
  rw [square_decomposition]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
private noncomputable def hitCount (box : Finset Quad) (n m : ℕ) : ℕ :=
  (box.filter fun u => n ≡ 1 [MOD modulus u] ∧ largeFactor u = m).card

private noncomputable def repeatedHits (box : Finset Quad) (K J : Finset ℕ) (β : ℕ → ℝ) : ℝ :=
  let G := box.image largeFactor
  (K.card : ℝ) * (G.card : ℝ) * ∑ a ∈ K, ∑ b ∈ J,
    β b ^ 2 * ∑ m ∈ G, (hitCount box (a * b) m : ℝ) ^ 2

private def MomentBound (F : Finset Quad → Finset ℕ → Finset ℕ → (ℕ → ℝ) → ℝ) : Prop :=
  ∀ r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ,
    1 ≤ r₁ → r₁ < r₂ → r₂ ≤ 9 / 8 → 1 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 8 →
    1 ≤ t₁ → t₁ < t₂ → t₂ ≤ 9 / 8 → 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ 9 / 8 →
    ∀ (rough : Bool) (A : ℕ), ∃ B A' : ℕ, ∀ᶠ x : ℝ in atTop,
      let box := moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough
      ∀ (M M' N N' : ℕ) (β : ℕ → ℝ),
        x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
        x ^ (293 / 625 + 1 / 100000 : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ x ^ ((1 : ℝ) / 2) →
        N ≤ N' → N' ≤ 2 * N → x / log x ^ (A + 20) < ((M' * N' : ℕ) : ℝ) →
        ((M' * N' : ℕ) : ℝ) ≤ 2 * x →
        (∀ b ∈ Ioc N N', |β b| ≤ 1) → siegelBound x B A' N N' β →
        F box (Ioc M M') (Ioc N N') β ≤ (x / log x ^ A) ^ 2

private theorem siegel_mono {x : ℝ} {B B' A A' N N' : ℕ} {β : ℕ → ℝ}
    (hx : 1 ≤ log x) (hB : B ≤ B') (hA : A ≤ A')
    (hsw : siegelBound x B' A' N N' β) : siegelBound x B A N N' β := by
  intro d r k hd hdB hr hk hkx
  apply (hsw d r k hd (hdB.trans (pow_le_pow_right₀ hx hB)) hr hk hkx).trans
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _) (pow_le_pow_right₀ hx hA)
private theorem projection_row_bound {x : ℝ} {A B A' M' N N' : ℕ}
    {β : ℕ → ℝ} {box : Finset Quad}
    (hx : 1 ≤ x) (hxlog : 2 ≤ log x)
    (hA' : A + 1 + B + 20 ≤ A')
    (hprodhi : ((M' * N' : ℕ) : ℝ) ≤ 2 * x)
    (hmass : ∑ u ∈ box, divisorWeight (modulus u) ≤ log x ^ (16 : ℕ))
    (hmod : ∀ u ∈ box, 1 ≤ modulus u ∧ (modulus u : ℝ) ≤ 2 * x)
    (hsw : siegelBound x B A' N N' β) (a : ℕ) :
    (M' : ℝ) *
      |row box (Ioc N N') β (fun n u =>
        projected n (modulus u) (smallDivisor (log x ^ B) (modulus u)) - mean n u) a|
      ≤ x / log x ^ (A + 1) := by
  let D : ℝ := (N' : ℝ) / log x ^ A'
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hl : 1 ≤ log x ^ B := one_le_pow₀ (by linarith)
  have hrow : ∀ u ∈ box,
      |∑ b ∈ Ioc N N', β b * (projected (a * b) (modulus u)
        (smallDivisor (log x ^ B) (modulus u)) - mean (a * b) u)| ≤
          log x ^ B * D * divisorWeight (modulus u) := by
    intro u hu
    obtain ⟨hq, hqx⟩ := hmod u hu
    let q := modulus u
    let d := smallDivisor (log x ^ B) q
    obtain ⟨hd, hdL, hdq⟩ := smallDivisor_spec (q := q) hl
    have hh := correction_bound (Ioc N N') β (a := a) hq hd hdq hD (by
      intro r hr
      simpa only [D, mul_div_assoc] using hsw d r q hd hdL hr hq hqx)
    have hφ : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
    refine hh.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hφ.trans hdL) hD)
      (divisorWeight_nonneg _)
  have hs : |row box (Ioc N N') β (fun n u =>
      projected n (modulus u) (smallDivisor (log x ^ B) (modulus u)) - mean n u) a| ≤
        log x ^ B * D * log x ^ (16 : ℕ) := by
    unfold row
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hrow).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hmass (mul_nonneg (by linarith) hD)
  calc
    _ ≤ (M' : ℝ) * (log x ^ B * D * log x ^ (16 : ℕ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = ((M' : ℝ) * log x ^ B * D) * log x ^ (16 : ℕ) := by ring
    _ ≤ _ := log_error_budget hx hxlog hA' hprodhi

private theorem variance_bound {K : Finset ℕ} {f g e : ℕ → ℝ} {P : ℝ}
    (heq : ∀ a ∈ K, f a = g a - e a)
    (hg : (K.card : ℝ) * (∑ a ∈ K, g a ^ 2) ≤ 3 * P ^ 2)
    (he : ∀ a ∈ K, (K.card : ℝ) * |e a| ≤ P) :
    (K.card : ℝ) * (∑ a ∈ K, f a ^ 2) ≤ 8 * P ^ 2 := by
  have hk : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
  have hes : (K.card : ℝ) * (∑ a ∈ K, e a ^ 2) ≤ P ^ 2 := by
    by_cases hempty : K = ∅
    · simp [hempty, sq_nonneg]
    have hcard : (0 : ℝ) < K.card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hempty)
    have hb : ∀ a ∈ K, e a ^ 2 ≤ (P / (K.card : ℝ)) ^ 2 := by
      intro a ha
      have hh := (le_div_iff₀ hcard).mpr (by simpa only [mul_comm] using he a ha)
      rw [← sq_abs (e a)]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    calc
      _ ≤ (K.card : ℝ) * ∑ _a ∈ K, (P / (K.card : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum hb) hk
      _ = _ := by rw [sum_const, nsmul_eq_mul]; field_simp
  have hs : ∑ a ∈ K, f a ^ 2 ≤ 2 * (∑ a ∈ K, g a ^ 2) + 2 * (∑ a ∈ K, e a ^ 2) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    rw [heq a ha]
    nlinarith [sq_nonneg (g a + e a)]
  have h := mul_le_mul_of_nonneg_left hs hk
  nlinarith only [h, hg, hes]
private theorem moduli_bounds {x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ} (hx : 1 ≤ x)
    (hr₁ : 1 ≤ r₁) (hr₂ : r₂ ≤ 9 / 8) (hs₁ : 1 ≤ s₁) (hs₂ : s₂ ≤ 9 / 8)
    (ht₁ : 1 ≤ t₁) (ht₂ : t₂ ≤ 9 / 8) (hm₁ : 1 ≤ m₁) (hm₂ : m₂ ≤ 9 / 8)
    (rough : Bool)
    (hmass : ∀ R S T U : ℝ, 1 ≤ R → 1 ≤ S → 1 ≤ T → 1 ≤ U → R * S * T * U ≤ x →
      ∑ u ∈ fullBox R S T U, divisorWeight (modulus u) ≤ log x ^ (16 : ℕ)) :
    let box := moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough
    (∑ u ∈ box, divisorWeight (modulus u) ≤ log x ^ (16 : ℕ)) ∧
      ∀ u ∈ box, 1 ≤ modulus u ∧ (modulus u : ℝ) ≤ 2 * x := by
  let R := x ^ (1249 / 40000 : ℝ)
  let S := x ^ (1247 / 80000 : ℝ)
  let U := x ^ (293 / 625 : ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow hx (by norm_num)
  have hS : 1 ≤ S := Real.one_le_rpow hx (by norm_num)
  have hU : 1 ≤ U := Real.one_le_rpow hx (by norm_num)
  have hproduct : R * S * S * U ≤ x := by
    dsimp [R, S, U]
    rw [← Real.rpow_add (by linarith : 0 < x), ← Real.rpow_add (by linarith : 0 < x),
      ← Real.rpow_add (by linarith : 0 < x)]
    apply (Real.rpow_le_rpow_of_exponent_le hx (show _ ≤ (1 : ℝ) by norm_num)).trans_eq
    exact Real.rpow_one x
  have hs (a b e : ℝ) (ha : 1 ≤ a) (hb : b ≤ 9 / 8) :
      smoothSlice x a b e ⊆ band (x ^ e) :=
    filtered_band_subset ha hb (rpow_nonneg (by linarith) _) _
  have hsub : moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough ⊆ fullBox R S S U := by
    have hm : (if rough then (smoothSlice x m₁ m₂ (293 / 625)).filter
        (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)
        else smoothSlice x m₁ m₂ (293 / 625)) ⊆ band U := by
      split_ifs
      · exact (filter_subset _ _).trans (hs _ _ _ hm₁ hm₂)
      · exact hs _ _ _ hm₁ hm₂
    exact product_subset_product (hs _ _ _ hr₁ hr₂)
      (product_subset_product (hs _ _ _ hs₁ hs₂) (product_subset_product (hs _ _ _ ht₁ ht₂) hm))
  exact ⟨(sum_le_sum_of_subset_of_nonneg hsub
    (fun u _ _ => divisorWeight_nonneg (modulus u))).trans (hmass R S S U hR hS hS hU hproduct),
    fun u hu => box_modulus_bounds hR hS hS hU hproduct (hsub hu)⟩

private theorem largeFactor_card {x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ}
    (hx : 1 ≤ x) (hm₁ : 1 ≤ m₁) (hm₂ : m₂ ≤ 9 / 8) (rough : Bool) :
    (((moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough).image largeFactor).card : ℝ) ≤
      2 * x ^ (293 / 625 : ℝ) := by
  let U := x ^ (293 / 625 : ℝ)
  have hU : 0 ≤ U := rpow_nonneg (by linarith) _
  let I := smoothSlice x m₁ m₂ (293 / 625)
  have hi : I ⊆ band U := filtered_band_subset hm₁ hm₂ hU _
  have hi' : (if rough then I.filter (fun m => ∃ q ∈ m.primeFactors,
      ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else I) ⊆ band U := by
    split_ifs
    · exact (filter_subset _ _).trans hi
    · exact hi
  have hsub : (moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough).image largeFactor ⊆ band U := by
    intro m hm
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hm
    simp only [moduli, mem_product] at hu
    exact hi' hu.2.2.2
  calc
    _ ≤ ((band U).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ (9 / 8 : ℝ) * U := by
      rw [band, Nat.card_Ioc]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
    _ ≤ 2 * U := mul_le_mul_of_nonneg_right (by norm_num) hU
-- Two signed differences of moments over pairs sharing the last factor.
-- The common mixed moment cancels twice when the differences are added.
-- Compare the Cauchy-Schwarz grouping in Lichtman, arXiv:2211.09641, Section 7.
-- In Section 8 the large factor is m, the middle factor is r times s, and the short factor is t.
-- The repeated b terms in the hit-hit moment are covered by H4.
def H1 : Prop := MomentBound (fun box K J β =>
  groupedMoment (fun h p => h * (h - p)) box K J β - repeatedHits box K J β)

def H2 : Prop := MomentBound (groupedMoment (fun h p => p * (p - h)))

-- Divisor-weight mass on the four intervals before the smooth-part filters.
def H3 : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ R S T U : ℝ, 1 ≤ R → 1 ≤ S → 1 ≤ T → 1 ≤ U → R * S * T * U ≤ x →
    ∑ u ∈ fullBox R S T U, divisorWeight (modulus u) ≤ log x ^ (16 : ℕ)

-- Repeated b in the hit-hit term has a power saving from N being larger than the last factor.
def H4 : Prop :=
  ∀ A : ℕ, ∀ᶠ x : ℝ in atTop, ∀ (box : Finset Quad) (M M' N N' : ℕ) (β : ℕ → ℝ),
    1 ≤ M → 1 ≤ N → x ^ (293 / 625 + 1 / 100000 : ℝ) ≤ (N : ℝ) → N ≤ N' →
    ((M' * N' : ℕ) : ℝ) ≤ 2 * x →
    ((box.image largeFactor).card : ℝ) ≤ 2 * x ^ (293 / 625 : ℝ) →
    (∀ b ∈ Ioc N N', |β b| ≤ 1) →
    repeatedHits box (Ioc M M') (Ioc N N') β ≤ (x / log x ^ A) ^ 2
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄ r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂
    ht₁ ht₁₂ ht₂ hm₁ hm₁₂ hm₂ rough A
  obtain ⟨B₁, D₁, h₁⟩ :=
    h₁ r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂ ht₁ ht₁₂ ht₂ hm₁ hm₁₂ hm₂ rough (A + 1 + 1)
  obtain ⟨B₂, D₂, h₂⟩ :=
    h₂ r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂ ht₁ ht₁₂ ht₂ hm₁ hm₁₂ hm₂ rough (A + 1 + 1)
  let B := max B₁ B₂
  let A' := max (max D₁ D₂) (A + 1 + 1 + B + 20)
  have hA' : A + 1 + 1 + B + 20 ≤ A' := le_max_right _ _
  refine ⟨B, A', by omega, ?_⟩
  filter_upwards [h₁, h₂, h₃, h₄ (A + 1 + 1), eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 3] with x hx₁ hx₂ hx₃ hx₄ hx hlog
  let box := moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough
  dsimp only
  intro M M' N N' β hM hMM' hM'2M hN hNhalf hNN' hN'2N hprodlo hprodhi hβ hsw
  let K := Ioc M M'
  let J := Ioc N N'
  let P := x / log x ^ (A + 1 + 1)
  let L := log x ^ B
  let E := fun n u => projected n (modulus u) (smallDivisor L (modulus u)) - mean n u
  change (K.card : ℝ) * offDiagonal K (box ×ˢ J) (cell L β) ≤ _
  change siegelBound x B A' N N' β at hsw
  have hlog1 : 1 ≤ log x := by linarith
  have hlogpos : 0 < log x := by linarith
  have hprodlo' : x / log x ^ (A + 1 + 1 + 20) < ((M' * N' : ℕ) : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hlogpos _)
      (pow_le_pow_right₀ hlog1 (by omega))).trans_lt hprodlo
  have hw₁ := siegel_mono hlog1 (le_max_left B₁ B₂)
    ((le_max_left D₁ D₂).trans (le_max_left _ _)) hsw
  have hw₂ := siegel_mono hlog1 (le_max_right B₁ B₂)
    ((le_max_right D₁ D₂).trans (le_max_left _ _)) hsw
  have hb₁ : groupedMoment (fun h p => h * (h - p)) box K J β - repeatedHits box K J β ≤ P ^ 2 :=
    hx₁ M M' N N' β hM hMM' hM'2M hN hNhalf hNN' hN'2N hprodlo' hprodhi hβ hw₁
  have hb₂ : groupedMoment (fun h p => p * (p - h)) box K J β ≤ P ^ 2 :=
    hx₂ M M' N N' β hM hMM' hM'2M hN hNhalf hNN' hN'2N hprodlo' hprodhi hβ hw₂
  have hrep : repeatedHits box K J β ≤ P ^ 2 := by
    have hM₁ : 1 ≤ M := by
      exact_mod_cast (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 3 / 7 - 1 / 500)).trans hM
    have hN₁ : 1 ≤ N := by
      exact_mod_cast (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 293 / 625 + 1 / 100000)).trans hN
    exact hx₄ box M M' N N' β hM₁ hN₁ hN hNN' hprodhi (largeFactor_card hx hm₁ hm₂ rough) hβ
  have hv : (K.card : ℝ) * (∑ a ∈ K, (row box J β (fun n u => hit n u - mean n u) a) ^ 2)
      ≤ 3 * P ^ 2 := by
    have hsum := grouped_variance box K J β
    linarith only [hsum, hb₁, hb₂, hrep]
  obtain ⟨hmass, hmod⟩ := moduli_bounds hx hr₁ hr₂ hs₁ hs₂ ht₁ ht₂ hm₁ hm₂ rough hx₃
  have hc : (K.card : ℝ) ≤ (M' : ℝ) := by
    dsimp [K]
    rw [Nat.card_Ioc]
    exact_mod_cast Nat.sub_le M' M
  have he (a : ℕ) : (K.card : ℝ) * |row box J β E a| ≤ P := by
    apply (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
    exact projection_row_bound hx (by linarith) hA' hprodhi hmass hmod hsw a
  have heq (a : ℕ) (ha : a ∈ K) :
      row box J β (fineDiscrepancy L) a =
        row box J β (fun n u => hit n u - mean n u) a - row box J β E a := by
    rw [← row_sub]
    refine sum_congr rfl fun u _ => sum_congr rfl fun b _ => ?_
    simp only [fineDiscrepancy, hit, E]
    ring
  have hscale : 8 * P ^ 2 ≤ (x / log x ^ (A + 1)) ^ 2 := by
    have hle : (8 : ℝ) ≤ log x ^ 2 := by nlinarith only [hlog, sq_nonneg (log x - 3)]
    have hp : x / log x ^ (A + 1) = P * log x := by
      dsimp [P]
      rw [show log x ^ (A + 1 + 1) = log x ^ (A + 1) * log x from pow_succ _ _,
        ← div_div, div_mul_cancel₀ _ hlogpos.ne']
    rw [hp, mul_pow]
    rw [mul_comm (8 : ℝ)]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg P)
  exact (mul_le_mul_of_nonneg_left (offDiagonal_le_row box K J β L) (by positivity)).trans
    ((variance_bound heq hv (fun a _ => he a)).trans hscale)

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1

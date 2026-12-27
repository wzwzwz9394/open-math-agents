import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R3

-- Reduction Erdos357.erdos_357.variants.monotone.parts.i.R3.H2.R1 of step Erdos357.erdos_357.variants.monotone.parts.i.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R3_H2_R1

open Finset Filter
open scoped ComplexConjugate

/-!
After separating the diagonal, count unordered pairs. A cut at any k
gives a subfamily, so every lost value of the cross sumset still counts
as a loss in the whole family. In a fibre of size n, n² ≥ 3n - 2.
Restoring both orders of each pair makes every lost value worth at least
eight extra terms. Only positivity of the two-point kernel is needed.
-/

/-- Complete character sums, allowing coincidences modulo q. -/
def H1 : Prop :=
  ∀ q : ℕ, 0 < q → ∀ u v : ℤ,
    (if u = v then (q : ℝ) else 0) ≤
      ∑ r ∈ range q, (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (u : ℂ) / (q : ℂ)) *
        conj (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (v : ℂ) / (q : ℂ)))).re

/-- An integer sumset question. The cut may depend on the sequence. -/
def H2 : Prop :=
  ∀ b : ℕ, ∀ᶠ s : ℕ in atTop,
    let L : ℕ := 2 ^ s
    ∀ p a : Fin L → ℤ, StrictMono a →
      (∀ i, (L : ℤ) ≤ a i ∧ a i ≤ ((2 ^ b * L : ℕ) : ℤ)) →
      (∀ i j : Fin L, i.val + 1 = j.val → p j - p i = a i) →
      ∃ k : ℕ,
        let T := univ.filter (fun x : Fin L × Fin L => x.1.val < k ∧ k ≤ x.2.val)
        L ^ 2 ≤ 96 * 2 ^ b * (T.card - (T.image fun x => p x.1 + p x.2).card)

lemma loss_mono {α : Type} [DecidableEq α] {T U : Finset α} (f : α → ℤ) (h : T ⊆ U) :
    T.card - (T.image f).card ≤ U.card - (U.image f).card := by
  have hu : U = (U \ T) ∪ T := (sdiff_union_of_subset h).symm
  have hi : U.image f = (U \ T).image f ∪ T.image f := by
    conv => lhs; rw [hu, image_union]
  have hc := card_union_le ((U \ T).image f) (T.image f)
  have hs := card_sdiff_add_card_eq_card h
  have hm : ((U \ T).image f).card ≤ (U \ T).card := card_image_le
  rw [hi]
  omega

lemma fibres {α : Type} (U : Finset α) (f : α → ℤ) :
    3 * (U.card : ℝ) - 2 * ((U.image f).card : ℝ) ≤
      ∑ i ∈ U, ∑ j ∈ U, if f i = f j then (1 : ℝ) else 0 := by
  have hm : ∀ i ∈ U, f i ∈ U.image f := fun i hi => mem_image_of_mem f hi
  let n (z : ℤ) := (U.filter fun i => f i = z).card
  have he : ∑ z ∈ U.image f, (n z : ℝ) = U.card := by
    simpa [n] using sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ))
  calc
    _ = ∑ z ∈ U.image f, (3 * (n z : ℝ) - 2) := by
      rw [sum_sub_distrib, ← mul_sum, he, sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ z ∈ U.image f, ∑ i ∈ U with f i = z,
          ∑ j ∈ U, if f i = f j then (1 : ℝ) else 0 := by
      refine sum_le_sum fun z _ => ?_
      have hh : 3 * (n z : ℝ) - 2 ≤ (n z : ℝ) * n z := by
        by_cases hn : n z = 1
        · norm_num [hn]
        by_cases hz : n z = 0
        · norm_num [hz]
        have h2 : (2 : ℝ) ≤ n z := by exact_mod_cast (show 2 ≤ n z by omega)
        nlinarith
      refine hh.trans_eq ?_
      calc
        _ = ∑ _i ∈ U with f _i = z, (n z : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ = _ := by
          refine sum_congr rfl fun i hi => ?_
          simp only [(mem_filter.mp hi).2, eq_comm (a := z), sum_boole, n]
    _ = _ := sum_fiberwise_of_maps_to hm _

lemma split_pairs {L : ℕ} (p : Fin L → ℤ) (F : ℤ → ℝ) :
    (∑ i, ∑ j, F (p i + p j)) = (∑ i, F (p i + p i)) +
      2 * ∑ x ∈ univ.filter (fun x : Fin L × Fin L => x.1 < x.2), F (p x.1 + p x.2) := by
  have ht : (∑ x ∈ univ.filter (fun x : Fin L × Fin L => x.1 < x.2), F (p x.1 + p x.2)) =
      ∑ i, ∑ j, if i < j then F (p i + p j) else 0 := by
    rw [sum_filter, ← univ_product_univ, sum_product]
  have hd : ∑ i, F (p i + p i) =
      ∑ i, ∑ j, if i = j then F (p i + p j) else 0 := by simp
  rw [ht, hd, two_mul]
  conv => rhs; rhs; rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le, add_comm (p j) (p i)]

lemma lower {L : ℕ} (p : Fin L → ℤ) (K : ℤ → ℤ → ℝ)
    (q : ℝ) (hq : 0 ≤ q)
    (hk : ∀ u v, (if u = v then q else 0) ≤ K u v)
    (D : ℕ) (hD : ∃ T : Finset (Fin L × Fin L), (∀ x ∈ T, x.1 < x.2) ∧
      D ≤ T.card - (T.image fun x => p x.1 + p x.2).card) :
    q * (2 * (L : ℝ)^2 - L + 8 * D) ≤
      ∑ i, ∑ j, ∑ k, ∑ l, K (p i + p j) (p k + p l) := by
  let U := univ.filter fun x : Fin L × Fin L => x.1 < x.2
  let f := fun x : Fin L × Fin L => p x.1 + p x.2
  have hu : (L : ℝ)^2 = L + 2 * (U.card : ℝ) := by
    simpa [U, pow_two] using split_pairs p (fun _ => (1 : ℝ))
  obtain ⟨T, ht, hd⟩ := hD
  have hsub : T ⊆ U := fun x hx => mem_filter.mpr ⟨mem_univ _, ht x hx⟩
  have hd' : (D : ℝ) + (U.image f).card ≤ U.card := by
    have h := hd.trans (loss_mono f hsub)
    have h' : (U.image f).card ≤ U.card := card_image_le
    exact_mod_cast (show D + (U.image f).card ≤ U.card by omega)
  have kn : ∀ u v, 0 ≤ K u v := fun u v => le_trans (by split <;> simp [hq]) (hk u v)
  let F := fun u => ∑ k, ∑ l, K u (p k + p l)
  have diag : (L : ℝ) * q ≤ ∑ i, F (p i + p i) := by
    calc
      _ = ∑ _i : Fin L, q := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        have h := hk (p i + p i) (p i + p i)
        rw [if_pos rfl] at h
        exact h.trans ((single_le_sum (f := fun l => K (p i + p i) (p i + p l))
          (fun l _ => kn _ _) (mem_univ i)).trans
          (single_le_sum (f := fun k => ∑ l, K (p i + p i) (p k + p l))
            (fun k _ => sum_nonneg fun l _ => kn _ _) (mem_univ i)))
  have off : 2 * (q * (3 * (U.card : ℝ) - 2 * (U.image f).card)) ≤ ∑ x ∈ U, F (f x) := by
    have m := mul_le_mul_of_nonneg_left (fibres U f) hq
    refine (mul_le_mul_of_nonneg_left m (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun x _ => ?_
    dsimp only [F]
    rw [split_pairs p (K (f x))]
    refine le_add_of_nonneg_of_le (sum_nonneg fun i _ => kn _ _) ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    simpa only [mul_ite, mul_one, mul_zero] using hk (f x) (f y)
  rw [split_pairs p F]
  change _ ≤ (∑ i, F (p i + p i)) + 2 * ∑ x ∈ U, F (f x)
  linarith only [diag, off, congrArg (fun t : ℝ => q * t) hu,
    mul_le_mul_of_nonneg_left hd' hq]

lemma fourth {L : ℕ} (p : Fin L → ℤ) (E : ℤ → ℂ) (he : ∀ u v, E u * E v = E (u+v)) :
    ‖∑ i, E (p i)‖ ^ 4 =
      ∑ i, ∑ j, ∑ k, ∑ l, (E (p i + p j) * conj (E (p k + p l))).re := by
  let z := ∑ i, E (p i)
  calc
    _ = ((z*z) * conj (z*z)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul]
      dsimp [z]; ring
    _ = _ := by
      have hz : z*z = ∑ i, ∑ j, E (p i + p j) := by simp only [z, sum_mul_sum, he]
      rw [hz]
      simp only [map_sum, sum_mul]
      simp only [mul_sum, Complex.re_sum]

lemma periods {L q : ℕ} (p : Fin L → ℤ) (E : ℕ → ℤ → ℂ)
    (he : ∀ r u v, E r u * E r v = E r (u+v)) :
    (∑ r ∈ range q, ‖∑ i, E r (p i)‖ ^ 4) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ r ∈ range q,
        (E r (p i + p j) * conj (E r (p k + p l))).re := by
  simp_rw [fun r => fourth p (E r) (he r)]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]

lemma budget (L B D : ℝ) (hl : 0 ≤ L) (hs : 48 * B ≤ L)
    (hd : L^2 ≤ 96 * B * D) :
    2 * (8 * B * L^2) * L^2 - L^4 / 2 + L^4 ≤
      8 * B * L^2 * (2 * L^2 - L + 8 * D) := by
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg L),
    mul_le_mul_of_nonneg_right hs (pow_nonneg hl 3)]

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R3.H2 := by
  intro hK hT b
  have hl : ∀ᶠ s : ℕ in atTop, 48 * 2 ^ b ≤ (2 : ℕ) ^ s :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).eventually
      (eventually_ge_atTop _)
  filter_upwards [hT b, hl] with s hs hlarge
  intro L q p a ha hb hp
  obtain ⟨k, hk⟩ := hs p a ha hb hp
  let T := univ.filter (fun x : Fin L × Fin L => x.1.val < k ∧ k ≤ x.2.val)
  let D := T.card - (T.image fun x => p x.1 + p x.2).card
  have hd : (L : ℝ) ^ 2 ≤ 96 * (2 : ℝ) ^ b * D := by
    exact_mod_cast (show L ^ 2 ≤ 96 * 2 ^ b * D from hk)
  have hq : 0 < q := by unfold q L; positivity
  let E : ℕ → ℤ → ℂ := fun r u =>
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (u : ℂ) / (q : ℂ))
  have he : ∀ r u v, E r u * E r v = E r (u+v) := by
    intro r u v
    simp only [E, ← Complex.exp_add, Int.cast_add, mul_add, add_div]
  let K (u v : ℤ) := ∑ r ∈ range q, (E r u * conj (E r v)).re
  have h := lower p K q (by positivity) (hK q hq) D (by
    refine ⟨T, ?_, le_rfl⟩
    intro x hx
    change x.1.val < x.2.val
    exact lt_of_lt_of_le (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2)
  let A := fun r => ‖∑ i, E r (p i)‖ ^ 4
  have hz : A 0 = (L : ℝ)^4 := by simp [A, E, L]
  have ht : (∑ r ∈ (range q).erase 0, A r) + (L : ℝ)^4 =
      ∑ i, ∑ j, ∑ k, ∑ l, K (p i + p j) (p k + p l) := by
    rw [← hz, sum_erase_add _ _ (mem_range.mpr hq)]
    exact periods p E he
  change 2 * (q : ℝ) * (L : ℝ)^2 - (L : ℝ)^4 / 2 ≤ ∑ r ∈ (range q).erase 0, A r
  suffices 2 * (q : ℝ) * (L : ℝ)^2 - (L : ℝ)^4 / 2 + (L : ℝ)^4 ≤
      (∑ r ∈ (range q).erase 0, A r) + (L : ℝ)^4 from le_of_add_le_add_right this
  rw [ht]
  refine le_trans ?_ h
  have hs' : 48 * (2 : ℝ)^b ≤ L := by exact_mod_cast hlarge
  have hq' : (q : ℝ) = 8 * 2 ^ b * (L : ℝ)^2 := by simp [q]
  rw [hq']
  exact budget _ _ _ (by positivity) hs' hd

end OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R3_H2_R1

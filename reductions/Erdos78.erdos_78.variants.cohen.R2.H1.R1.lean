import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R2

open Filter Real ComplexityTheory Erdos78

namespace OMA.R_Erdos78_erdos_78_variants_cohen_R2_H1_R1

/-- The computational problem only asks for small aggregate low-degree parity bias
on the empirical row. No comparison distribution is needed. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ D > (0 : ℝ),
    ∃ sample : ℕ × ℕ × ℕ → List Bool, IsPolyTime sample ∧
    ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ A B : Finset (Fin n),
      A.card = ⌈(2 : ℝ) ^ (log (log n)) ^ D⌉₊ →
      B.card = ⌈(2 : ℝ) ^ (log (log n)) ^ D⌉₊ →
      ∃ v ∈ B, ∃ m ≥ M, ∃ G : Finset (Fin m),
        ((m - G.card : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 - δ) ∧
        (∀ u ∈ A, (sample (n, u.val, v.val)).length = m) ∧
        (∑ I ∈ G.powerset.filter (fun I => I.Nonempty ∧ I.card ≤ (m.log2 + 1) ^ 19),
          |(∑ z : Fin m → Bool, (((A.filter (fun u => sample (n, u.val, v.val) = List.ofFn z)).card : ℝ) / A.card) * ∏ i ∈ I, (if z i then (-1 : ℝ) else 1))|) ≤ 1 / 9

/-- Finite Walsh synthesis. The density relative to uniform can be taken to be
one plus the sum of the specified characters weighted by their coefficients. -/
def H2 : Prop :=
  ∀ (m : ℕ) (S : Finset (Finset (Fin m))), ∅ ∉ S →
    ∀ c : Finset (Fin m) → ℝ, (∑ I ∈ S, |c I|) ≤ 1 →
    ∃ q : (Fin m → Bool) → ℝ, (∀ z, 0 ≤ q z) ∧ (∑ z, q z) = 1 ∧
      ∀ I ∈ S, (∑ z : Fin m → Bool, q z * ∏ i ∈ I, (if z i then (-1 : ℝ) else 1)) = c I

/-- Fourier inversion on a cylinder by expanding its indicator into products
of the one-bit signs. -/
def H3 : Prop :=
  ∀ (m : ℕ) (p : (Fin m → Bool) → ℝ), (∑ z, p z) = 1 →
    ∀ I : Finset (Fin m), (∀ J ⊆ I, J.Nonempty → (∑ z : Fin m → Bool, p z * ∏ i ∈ J, (if z i then (-1 : ℝ) else 1)) = 0) →
      ∀ a : Fin m → Bool,
        (∑ z : Fin m → Bool, if ∀ i ∈ I, z i = a i then p z else 0) =
          (1 / 2 : ℝ) ^ I.card

lemma total {n m : ℕ} (A : Finset (Fin n)) (ha : A.card ≠ 0)
    (row : Fin n → List Bool) (hl : ∀ u ∈ A, (row u).length = m) :
    (∑ z : Fin m → Bool, (((A.filter (fun u => row u = List.ofFn z)).card : ℝ) / A.card)) = 1 := by
  rw [← Finset.sum_div]
  have hc : (∑ z : Fin m → Bool,
      ((A.filter (fun u => row u = List.ofFn z)).card : ℝ)) = A.card := by
    simp only [← Finset.sum_boole]
    rw [Finset.sum_comm]
    trans ∑ _u ∈ A, (1 : ℝ)
    · apply Finset.sum_congr rfl
      intro u hu
      obtain ⟨z, hz⟩ : ∃ z : Fin m → Bool, row u = List.ofFn z := by
        have h := hl u hu
        generalize row u = l at h ⊢
        subst m
        exact ⟨l.get, (List.ofFn_get l).symm⟩
      simp [hz, List.ofFn_injective.eq_iff]
    · simp
  rw [hc, div_self (by exact_mod_cast ha)]

theorem main : H1 → H2 → H3 → OMA.R_Erdos78_erdos_78_variants_cohen_R2.H1 := by
  rintro ⟨δ, hd, hd', D, hD, sample, hp, hs⟩ synth invert
  refine ⟨δ, hd, hd', D, hD, sample, hp, ?_⟩
  intro M
  filter_upwards [hs M] with n hn
  intro A B ha hb
  obtain ⟨v, hv, m, hm, G, hg, hl, hsmall⟩ := hn A B ha hb
  let row := fun u : Fin n => sample (n, u.val, v.val)
  let p : (Fin m → Bool) → ℝ := fun z => (((A.filter (fun u => row u = List.ofFn z)).card : ℝ) / A.card)
  let S := G.powerset.filter (fun I => I.Nonempty ∧ I.card ≤ (m.log2 + 1) ^ 19)
  have h0 : A.card ≠ 0 := by rw [ha]; positivity
  have hsum : (∑ z, p z) = 1 := total A h0 row hl
  have hpos (z : Fin m → Bool) : 0 ≤ p z := by unfold p; positivity
  let moment := fun (r : (Fin m → Bool) → ℝ) (J : Finset (Fin m)) => (∑ z : Fin m → Bool, r z * ∏ i ∈ J, (if z i then (-1 : ℝ) else 1))
  have hc : (∑ I ∈ S, |(-9 : ℝ) * moment p I|) ≤ 1 := by
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9),
      ← Finset.mul_sum]
    change (∑ I ∈ S, |moment p I|) ≤ 1 / 9 at hsmall
    linarith
  obtain ⟨q, hq, hqsum, hmom⟩ := synth m S (by simp [S])
    (fun I => -9 * moment p I) hc
  let w := fun z => (9 * p z + q z) / 10
  have hw : (∑ z, w z) = 1 := by
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hqsum]
    norm_num
  refine ⟨v, hv, m, hm, G, w, fun z => by unfold w; exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (hpos z)) (hq z)) (by norm_num), hw, hg, ?_, hl, ?_⟩
  · intro I hi ht
    apply invert m w hw I
    intro J hj hne
    have he := hmom J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hj.trans hi),
      hne, (Finset.card_le_card hj).trans ht⟩)
    change moment q J = -9 * moment p J at he
    calc
      moment w J = (9 * moment p J + moment q J) / 10 := by
        unfold moment w
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = 0 := by rw [he]; ring
  · change (∑ z, |w z - p z|) < 1 / 4
    calc
      _ ≤ ∑ z, (p z + q z) / 10 := by
        apply Finset.sum_le_sum
        intro z _
        unfold w
        exact abs_le.mpr ⟨by linarith [hq z], by linarith [hpos z]⟩
      _ < 1 / 4 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsum, hqsum]
        norm_num

end OMA.R_Erdos78_erdos_78_variants_cohen_R2_H1_R1

import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R2

/-!
Uniform resilience plus one-sided polynomial approximation.
For monotone formulas a single extremal restriction certifies each output
against all possible choices of the bad coordinates.
-/

open Filter ComplexityTheory

namespace OMA.R_Erdos78_erdos_78_variants_cohen_R2_H2_R1

/-- Polynomial-time AND of ORs of positive conjunctions with uniform
balance and small coalition influence under fully independent bits. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ f : List Bool → Bool, IsPolyTime f ∧
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop,
      let g : (Fin m → Bool) → Bool := fun z => f (List.ofFn z)
      let u := (1 / 2 : ℝ) ^ m
      (∃ A : Finset (Finset (Finset (Fin m))), A.card ≤ m ^ d ∧
        (∀ B ∈ A, B.card ≤ m ^ d) ∧
        ∀ z, g z = true ↔ ∀ B ∈ A, ∃ I ∈ B, ∀ i ∈ I, z i = true) ∧
      (∀ b : Bool, 3 / 8 ≤ ∑ z, if g z = b then u else 0) ∧
      ∀ G : Finset (Fin m), ((m - G.card : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 - δ) →
        let r := fun (a : Bool) (z : Fin m → Bool) => g (fun i => if i ∈ G then z i else a)
        (∑ z, if r false z = r true z then 0 else u) ≤ 1 / 16

/-- Lower sandwich polynomial for any restriction of a polynomial-size
depth-three monotone formula. Only uniform approximation error is needed. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ g : (Fin m → Bool) → Bool,
    (∃ A : Finset (Finset (Finset (Fin m))), A.card ≤ m ^ d ∧
      (∀ B ∈ A, B.card ≤ m ^ d) ∧
      ∀ z, g z = true ↔ ∀ B ∈ A, ∃ I ∈ B, ∀ i ∈ I, z i = true) →
    ∀ (G : Finset (Fin m)) (a b : Bool),
      let r := fun z : Fin m → Bool => g (fun i => if i ∈ G then z i else a)
      let u := (1 / 2 : ℝ) ^ m
      ∃ S : Finset (Finset (Fin m)), ∃ c : Finset (Fin m) → ℝ,
        let p := fun z : Fin m → Bool => ∑ I ∈ S, if ∀ i ∈ I, z i = true then c I else 0
        (∀ I ∈ S, I ⊆ G ∧ I.card ≤ (m.log2 + 1) ^ 19) ∧
        (∀ z, p z ≤ if r z = b then 1 else 0) ∧
        (∑ z, if r z = b then u else 0) - 1 / 16 ≤ ∑ z, p z * u

/-- Elementary counting of the free coordinates in a cube face. -/
def H3 : Prop :=
  ∀ (m : ℕ) (I : Finset (Fin m)),
    (∑ z : Fin m → Bool, if ∀ i ∈ I, z i = true then (1 / 2 : ℝ) ^ m else 0) =
      (1 / 2 : ℝ) ^ I.card

lemma expand {m : ℕ} (w : (Fin m → Bool) → ℝ) (S : Finset (Finset (Fin m)))
    (c : Finset (Fin m) → ℝ) :
    (∑ z, (∑ I ∈ S, if ∀ i ∈ I, z i = true then c I else 0) * w z) =
      ∑ I ∈ S, c I * ∑ z, if ∀ i ∈ I, z i = true then w z else 0 := by
  simp only [Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [Finset.sum_comm]

lemma extremes (x y z b : Bool) (h : x = true → y = true) (k : y = true → z = true)
    (u : ℝ) (hu : 0 ≤ u) :
    (if y = b then u else 0) - (if x = z then 0 else u) ≤
      (if (if b then x else z) = b then u else 0) ∧
    ((if b then x else z) = b → y = b) := by
  cases x <;> cases y <;> cases z <;> cases b <;> simp_all <;> linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos78_erdos_78_variants_cohen_R2.H2 := by
  intro h1 h2 h3 δ hδ hδ'
  obtain ⟨f, hf, d, hd⟩ := h1 δ hδ hδ'
  refine ⟨f, hf, ?_⟩
  filter_upwards [hd, h2 d] with m hm happ
  intro G w hw _ hG hind b
  let g : (Fin m → Bool) → Bool := fun z => f (List.ofFn z)
  let r := fun (a : Bool) (z : Fin m → Bool) => g (fun i => if i ∈ G then z i else a)
  let u := (1 / 2 : ℝ) ^ m
  obtain ⟨hg, hbal, hinf⟩ := hm
  obtain ⟨S, c, hs, hlow, herr⟩ := happ g hg G (!b) b
  obtain ⟨A, _, _, ha⟩ := hg
  have inc {x y : Fin m → Bool} (hle : ∀ i, x i = true → y i = true)
      (hx : g x = true) : g y = true := by
    apply (ha y).mpr
    intro B hB
    obtain ⟨I, hi, ht⟩ := (ha x).mp hx B hB
    exact ⟨I, hi, fun i hI => hle i (ht i hI)⟩
  have hb (z : Fin m → Bool) :
      (if g z = b then u else 0) - (if r false z = r true z then 0 else u) ≤
        (if r (!b) z = b then u else 0) ∧ (r (!b) z = b → g z = b) := by
    have lo : r false z = true → g z = true :=
      inc (x := fun i => if i ∈ G then z i else false)
        (fun i => by by_cases hi : i ∈ G <;> simp [hi])
    have hi : g z = true → r true z = true :=
      inc (y := fun i => if i ∈ G then z i else true)
        (fun i => by by_cases hi : i ∈ G <;> simp [hi])
    cases b <;> exact extremes _ _ _ _ lo hi u (by unfold u; positivity)
  have hu : 3 / 8 - 1 / 16 ≤ ∑ z, if r (!b) z = b then u else 0 := by
    apply (sub_le_sub (hbal b) (hinf G hG)).trans
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun z _ => (hb z).1
  let p := fun z : Fin m → Bool => ∑ I ∈ S, if ∀ i ∈ I, z i = true then c I else 0
  have heq : (∑ z, p z * u) = ∑ z, p z * w z := by
    unfold p
    rw [expand (fun _ => u), expand w]
    apply Finset.sum_congr rfl
    intro I hi
    unfold u
    rw [h3 m I, hind I (hs I hi).1 (hs I hi).2 (fun _ => true)]
  have hl : 1 / 4 ≤ ∑ z, p z * w z := by
    rw [← heq]
    exact le_trans (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8 - 1 / 16 - 1 / 16)
      ((sub_le_sub hu (le_refl _)).trans herr)
  apply hl.trans
  apply Finset.sum_le_sum
  intro z _
  change p z * w z ≤ if g z = b then w z else 0
  apply (mul_le_mul_of_nonneg_right (hlow z) (hw z)).trans
  change (if r (!b) z = b then (1 : ℝ) else 0) * w z ≤ _
  by_cases hz : r (!b) z = b
  · simp [hz, (hb z).2 hz]
  · simp [hz, hw z, ite_nonneg]

end OMA.R_Erdos78_erdos_78_variants_cohen_R2_H2_R1

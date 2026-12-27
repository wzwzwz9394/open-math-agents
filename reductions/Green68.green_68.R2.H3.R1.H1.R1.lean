import OMAReductions.R_Green68_green_68_R2_H3_R1

/- Conic secants via the partner involution and a one-sided second moment. -/
namespace OMA.R_Green68_green_68_R2_H3_R1_H1_R1
open Green68 MvPolynomial Finset
open scoped Classical

/-- Conic size and external secants. All but at most six centres are external. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p →
    ∀ F G : MvPolynomial (Fin 2) (ZMod p), Irreducible F → Irreducible G →
    F.totalDegree = 2 → G.totalDegree ≤ 3 → ¬ Associated F G →
    ∀ B C : Finset (Fin 2 → ZMod p),
      (∀ x ∈ B, eval x F = 0) → (∀ x ∈ C, eval x G = 0) →
      B.card ≤ p + 1 ∧ ∃ T ⊆ C, C.card ≤ T.card + 6 ∧
        ∀ z ∈ T, 2 * B.card ≤ p + 5 + ((B ×ˢ B).filter fun t ↦
          t.1 ≠ t.2 ∧ Collinear (ZMod p) {t.1,t.2,z}).card

/-- Over the whole second curve, bound the squared shortfall.
Subtraction in ℕ discards the positive deviations. -/
def H2 : Prop :=
  ∃ K N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
    ∀ F G : MvPolynomial (Fin 2) (ZMod p), Irreducible F → Irreducible G →
    F.totalDegree = 2 → 2 ≤ G.totalDegree → G.totalDegree ≤ 3 → ¬ Associated F G →
    ∀ B : Finset (Fin 2 → ZMod p), (∀ x ∈ B, eval x F = 0) → 4 * B.card < 3 * p →
      (∑ z ∈ univ.filter (fun x ↦ eval x G = 0),
        (B.card ^ 2 - p * ((B ×ˢ B).filter fun t ↦
          t.1 ≠ t.2 ∧ Collinear (ZMod p) {t.1,t.2,z}).card) ^ 2) ^ 2 ≤
          K * p ^ 5 * B.card ^ 4

lemma per_centre {p b r : ℕ} (hp : 200 ≤ p) (hb : b ≤ p + 1)
    (large : 3 * p ≤ 4 * b) (h : 2 * b ≤ p + 5 + r) :
    5 * b ^ 2 ≤ 8 * p * r := by
  nlinarith only [hp,hb,Nat.mul_le_mul_left p h,Nat.mul_le_mul_left p hp,
    Nat.mul_le_mul_left p large,Nat.mul_le_mul_left b hb]

lemma dense {α : Type} {p b : ℕ} (hp : 200 ≤ p) (hb : b ≤ p + 1)
    (large : 3 * p ≤ 4 * b) {C T : Finset α} (sub : T ⊆ C)
    (size : C.card ≤ T.card + 6) (hc : 30 ≤ C.card) (r : α → ℕ)
    (bound : ∀ z ∈ T, 2 * b ≤ p + 5 + r z) :
    b ^ 2 * C.card ≤ 2 * p * ∑ z ∈ C, r z := by
  have hs := sum_le_sum (s := T) fun z hz ↦ per_centre hp hb large (bound z hz)
  rw [sum_const, smul_eq_mul, ← mul_sum] at hs
  have ht : 4 * C.card ≤ 5 * T.card := by omega
  have hu := Nat.mul_le_mul_left (8 * p) (sum_le_sum_of_subset_of_nonneg sub
    (fun z _ _ ↦ Nat.zero_le (r z)))
  nlinarith only [hs,hu,Nat.mul_le_mul_left (b ^ 2) ht]

lemma sparse {α : Type} {p b K : ℕ} {C P : Finset α} (sub : C ⊆ P) (r : α → ℕ)
    (h : (∑ z ∈ P, (b ^ 2 - p * r z) ^ 2) ^ 2 ≤ K * p ^ 5 * b ^ 4)
    (low : 2 * p * ∑ z ∈ C, r z < b ^ 2 * C.card) :
    b ^ 4 * C.card ^ 2 ≤ 16 * K * p ^ 5 := by
  let d := fun z ↦ b ^ 2 - p * r z
  have total := sum_le_sum (s := C) fun z _ ↦
    (show b ^ 2 ≤ d z + p * r z by unfold d; omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at total
  have hd : b ^ 2 * C.card ≤ 2 * ∑ z ∈ C, d z := by nlinarith only [low,total]
  have cs : (∑ z ∈ C, d z) ^ 2 ≤ C.card * ∑ z ∈ P, d z ^ 2 := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [Nat.cast_id]
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg sub (by intros; omega))
  have hb : 0 < b ^ 2 * C.card := (Nat.zero_le _).trans_lt low
  have pos : 0 < b ^ 4 * C.card ^ 2 := by
    rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, ← mul_pow]
    exact pow_pos hb _
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = (b ^ 2 * C.card) ^ 4 := by ring
    _ ≤ (2 * ∑ z ∈ C, d z) ^ 4 := Nat.pow_le_pow_left hd _
    _ = 16 * ((∑ z ∈ C, d z) ^ 2) ^ 2 := by ring
    _ ≤ 16 * (C.card * ∑ z ∈ P, d z ^ 2) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cs _)
    _ = 16 * C.card ^ 2 * (∑ z ∈ P, d z ^ 2) ^ 2 := by ring
    _ ≤ 16 * C.card ^ 2 * (K * p ^ 5 * b ^ 4) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Green68_green_68_R2_H3_R1.H1 := by
  rintro geometry ⟨K,N,moment⟩
  refine ⟨max 14400 (16 * K), max 200 N, ?_⟩
  intro p _ hp F G hf hg df dg eg ne B C _ zb zc
  obtain ⟨hb,T,sub,size,bound⟩ := geometry p (by omega) F G hf hg df eg ne B C zb zc
  let r := fun z : Fin 2 → ZMod p ↦ ((B ×ˢ B).filter fun t ↦
    t.1 ≠ t.2 ∧ Collinear (ZMod p) {t.1,t.2,z}).card
  have eq : (((B ×ˢ B) ×ˢ C).filter fun t =>
      t.1.1 ≠ t.1.2 ∧ Collinear (ZMod p) {t.1.1,t.1.2,t.2}).card = ∑ z ∈ C, r z := by
    simp only [r,card_filter]
    rw [sum_product, sum_comm]
  rw [eq]
  by_cases hc : 30 ≤ C.card
  · by_cases large : 3 * p ≤ 4 * B.card
    · exact Or.inr (dense (by omega) hb large sub size hc r bound)
    by_cases low : 2 * p * ∑ z ∈ C, r z < B.card ^ 2 * C.card
    · have H := moment p (by omega) F G hf hg df dg eg ne B zb (by omega)
      have incl : C ⊆ univ.filter (fun x ↦ eval x G = 0) :=
        fun x hx ↦ mem_filter.mpr ⟨mem_univ _, zc x hx⟩
      exact Or.inl ((sparse incl r H low).trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
    exact Or.inr (le_of_not_gt low)
  left
  calc
    _ ≤ (2 * p) ^ 4 * 30 ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (by omega) _)
    _ = 14400 * p ^ 4 := by ring
    _ ≤ _ := Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (by decide))

end OMA.R_Green68_green_68_R2_H3_R1_H1_R1

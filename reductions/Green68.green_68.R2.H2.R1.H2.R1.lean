import OMAReductions.R_Green68_green_68_R2_H2_R1

/- Diagonal triples from counts on the full affine locus.
Only the first two slots need arbitrary samples. -/
namespace OMA.R_Green68_green_68_R2_H2_R1_H2_R1
open Green68 MvPolynomial Finset
open scoped Classical

/-- Explicit upper bound for affine points. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ F : MvPolynomial (Fin 2) (ZMod p),
    Irreducible F → 2 ≤ F.totalDegree →
    (univ.filter fun x : Fin 2 → ZMod p ↦ eval x F = 0).card ≤
      p + 7 * F.totalDegree ^ 2 * Nat.sqrt p

/-- Lower estimate for the total number of marked ordered secants. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
    ∀ F : MvPolynomial (Fin 2) (ZMod p), F.totalDegree = d → Irreducible F →
      (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
        Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) →
      ∀ T : Finset (Fin 2 → ZMod p), (∀ x ∈ T, eval x F = 0) →
      (∃ i : Fin 2, ∀ x ∈ T, eval x (pderiv i F) ≠ 0) →
        let P := univ.filter fun x : Fin 2 → ZMod p ↦ eval x F = 0
        let r := fun z : Fin 2 → ZMod p ↦
          (((T ×ˢ T).filter fun t ↦ t.1 ≠ t.2 ∧ t.1 ≠ z ∧ t.2 ≠ z ∧
            Collinear (ZMod p) {t.1,t.2,z}).card : ℝ)
        (T.card : ℝ) ^ 2 ≤ (∑ z ∈ P, r z) + K * p * Nat.sqrt p

/-- Upper estimate for pairs of marked secants sharing their centre. -/
def H3 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
    ∀ F : MvPolynomial (Fin 2) (ZMod p), F.totalDegree = d → Irreducible F →
      (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
        Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) →
      ∀ T : Finset (Fin 2 → ZMod p), (∀ x ∈ T, eval x F = 0) →
      (∃ i : Fin 2, ∀ x ∈ T, eval x (pderiv i F) ≠ 0) →
        let P := univ.filter fun x : Fin 2 → ZMod p ↦ eval x F = 0
        let r := fun z : Fin 2 → ZMod p ↦
          (((T ×ˢ T).filter fun t ↦ t.1 ≠ t.2 ∧ t.1 ≠ z ∧ t.2 ≠ z ∧
            Collinear (ZMod p) {t.1,t.2,z}).card : ℝ)
        (p : ℝ) * (∑ z ∈ P, r z ^ 2) ≤ (T.card : ℝ) ^ 4 + K * p * Nat.sqrt p * T.card ^ 2

lemma variance {α : Type} (P T : Finset α) (sub : T ⊆ P) (r : α → ℝ)
    {p t L K J : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hl : 0 ≤ L)
    (pts : (P.card : ℝ) ≤ p + L * t) (b : ℝ) (hb : b = T.card)
    (first : b ^ 2 ≤ (∑ z ∈ P, r z) + K * p * t)
    (second : p * (∑ z ∈ P, r z ^ 2) ≤ b ^ 4 + J * p * t * b ^ 2)
    (coarse : b ≤ 2 * p) :
    (b ^ 3 - p * ∑ z ∈ T, r z) ^ 2 ≤ (4*L + 2*K + J) * p ^ 2 * t * b ^ 3 := by
  have bn : 0 ≤ b := by rw [hb]; positivity
  let f := fun z ↦ b ^ 2 - p * r z
  have v : ∑ z ∈ P, f z ^ 2 ≤ (4*L + 2*K + J) * p ^ 2 * t * b ^ 2 := by
    have eq (z) : f z ^ 2 = b ^ 4 - 2 * b ^ 2 * p * r z + p ^ 2 * r z ^ 2 := by
      unfold f; ring
    simp_rw [eq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    have aux := pow_le_pow_left₀ bn coarse 2
    linear_combination b^4 * pts + (2*b^2*p) * first + p * second + (L*t*b^2) * aux
  have eq : b ^ 3 - p * ∑ z ∈ T, r z = ∑ z ∈ T, f z := by
    unfold f
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← hb]
    ring
  rw [eq]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [← hb]
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub
    (fun z _ _ ↦ sq_nonneg (f z))).trans v) bn).trans ?_
  exact le_of_eq (by ring)

lemma total {p : ℕ} [Fact p.Prime] (T : Finset (Fin 2 → ZMod p)) :
    ({t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) × (Fin 2 → ZMod p) |
        t.1 ∈ T ∧ t.2.1 ∈ T ∧ t.2.2 ∈ T ∧
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        Collinear (ZMod p) ({t.1, t.2.1, t.2.2} : Set (Fin 2 → ZMod p))}).ncard =
      ∑ z ∈ T, ((T ×ˢ T).filter fun t ↦ t.1 ≠ t.2 ∧ t.1 ≠ z ∧ t.2 ≠ z ∧
        Collinear (ZMod p) {t.1,t.2,z}).card := by
  let U := (T ×ˢ (T ×ˢ T)).filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    Collinear (ZMod p) {t.1, t.2.1, t.2.2}
  have eq : (U : Set ((Fin 2 → ZMod p) × (Fin 2 → ZMod p) × (Fin 2 → ZMod p))) = {t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) × (Fin 2 → ZMod p) | t.1 ∈ T ∧ t.2.1 ∈ T ∧ t.2.2 ∈ T ∧
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        Collinear (ZMod p) ({t.1, t.2.1, t.2.2} : Set (Fin 2 → ZMod p))} := by
    ext t; simp [U,and_assoc]
  rw [← eq,Set.ncard_coe_finset]
  simp only [U,card_filter,sum_product]
  rw [sum_comm (s := T) (t := T) (f := fun z x ↦ ∑ y ∈ T, if
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Collinear (ZMod p) {x,y,z} then 1 else (0 : ℕ))]
  exact sum_congr rfl fun _ _ ↦ sum_comm

lemma threshold {p b t M S : ℝ} (hb : 0 ≤ b) (hs : t ^ 2 ≤ p) (_hm : 0 ≤ M)
    (v : (b ^ 3 - p * S) ^ 2 ≤ M * p ^ 2 * t * b ^ 3)
    (big : (4*M) ^ 2 * p ^ 5 < b ^ 6) : b ^ 3 ≤ 2 * p * S := by
  by_contra! low
  have bp : 0 < b ^ 3 := by
    have hp := (sq_nonneg t).trans hs
    have : 0 < b ^ 6 := lt_of_le_of_lt (by positivity) big
    have ne : b ≠ 0 := by intro e; simp [e] at this
    exact pow_pos (lt_of_le_of_ne hb ne.symm) _
  have h : b ^ 3 ≤ 4 * M * p ^ 2 * t := by
    apply le_of_mul_le_mul_right _ bp
    nlinarith only [v,mul_self_le_mul_self bp.le (show b^3 ≤ 2*(b^3-p*S) by linarith only [low])]
  have hh := pow_le_pow_left₀ bp.le h 2
  linarith only [big,hh,mul_le_mul_of_nonneg_left hs (show 0 ≤ (4*M)^2*p^4 by positivity)]

theorem main : H1 → H2 → H3 → OMA.R_Green68_green_68_R2_H2_R1.H2 := by
  intro points lower upper d hd
  obtain ⟨K,hK,N,hN⟩ := lower d hd
  obtain ⟨J,hJ,M,hM⟩ := upper d hd
  let L := 7 * d ^ 2
  refine ⟨(4 * (4 * (L : ℝ) + 2*K + J)) ^ 2, max (L^2) (max N M), ?_⟩
  intro p _ hp F deg T reg big
  obtain ⟨dd,hi,ha,hz,hr⟩ := reg
  have h := hN p (by omega) F deg hi ha T hz hr
  have g := hM p (by omega) F deg hi ha T hz hr
  let P := univ.filter (fun x : Fin 2 → ZMod p ↦ eval x F = 0)
  let r := fun z : Fin 2 → ZMod p ↦ (((T ×ˢ T).filter fun t ↦
    t.1 ≠ t.2 ∧ t.1 ≠ z ∧ t.2 ≠ z ∧ Collinear (ZMod p) {t.1,t.2,z}).card : ℝ)
  have sub : T ⊆ P := fun z hz' ↦ mem_filter.mpr ⟨mem_univ _,hz z hz'⟩
  have bd : P.card ≤ p + L * Nat.sqrt p := by
    have lt := points p F hi dd
    rw [deg] at lt
    exact lt
  have sqp : Nat.sqrt p ^ 2 ≤ p := by rw [sq]; exact Nat.sqrt_le _
  have le : L * Nat.sqrt p ≤ p := by
    have le1 : L ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by rw [← sq]; omega)
    exact (Nat.mul_le_mul_right _ le1).trans (Nat.sqrt_le _)
  have coarse : T.card ≤ 2 * p := (card_le_card sub).trans (by omega)
  have v := variance P T sub r (Nat.cast_nonneg p) (Nat.cast_nonneg (Nat.sqrt p))
    (Nat.cast_nonneg L) (by exact_mod_cast bd) _ rfl h g (by exact_mod_cast coarse)
  rw [total]
  have fin := threshold (by positivity) (by exact_mod_cast sqp) (by positivity) v big
  unfold r at fin
  exact_mod_cast fin

end OMA.R_Green68_green_68_R2_H2_R1_H2_R1

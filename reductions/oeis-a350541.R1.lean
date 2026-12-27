import OMAStatements.S_oeis_a350541

/-!
Source: https://oeis.org/A350541
Credit: Gerhard Kirchner (conjecture and the two six-tuples)

The congruence obstructions below establish the exact disjoint union. Each
hypothesis is the Hardy–Littlewood asymptotic for one six-tuple, counted
with its first twin center below the cutoff.
-/

namespace OMA.R_oeis_a350541_R1

open OMA.S_oeis_a350541
open Asymptotics Filter Classical
open scoped Interval

private theorem prime_ndvd {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hlt : q < p) : ¬ q ∣ p := by
  intro h
  exact hlt.ne ((Nat.dvd_prime_two_le hp hq).mp h)

private theorem twin_center_dvd_six {x : ℕ} (hx : 4 < x) (ht : isTwinAvg x) : 6 ∣ x := by
  have hx₂ : 2 ∣ x := by
    obtain ⟨k, hk⟩ := ht.1.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have hx₃ : 3 ∣ x := by
    have hleft := prime_ndvd (q := 3) ht.1 (by omega) (by omega)
    have hright := prime_ndvd (q := 3) ht.2 (by omega) (by omega)
    have hmod := Nat.mod_lt x (by decide : 0 < 3)
    have hsum := Nat.mod_add_div x 3
    have hcases : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hcases with hz | ho | ht
    · exact Nat.dvd_iff_mod_eq_zero.mpr hz
    · exact (hleft ⟨x / 3, by omega⟩).elim
    · exact (hright ⟨x / 3 + 1, by omega⟩).elim
  exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hx₂ hx₃

private theorem interior_center {x y : ℕ} (hx : 6 < x) (ht : isTwinAvg x)
    (hxy : x < y) (hyx : y < x + 18) (hu : isTwinAvg y) : y = x + 6 ∨ y = x + 12 := by
  have h₁ := twin_center_dvd_six (by omega : 4 < x) ht
  have h₂ := twin_center_dvd_six (by omega : 4 < y) hu
  simp only [Nat.dvd_iff_mod_eq_zero] at h₁ h₂
  omega

private theorem adjacent_interiors_incompatible {x : ℕ} (hx : 6 < x)
    (ht : isTwinAvg x) (h₆ : isTwinAvg (x + 6)) (h₁₂ : isTwinAvg (x + 12)) : False := by
  have h₀ := prime_ndvd (q := 5) ht.1 (by omega) (by omega)
  have h₂ := prime_ndvd (q := 5) ht.2 (by omega) (by omega)
  have h₆' := prime_ndvd (q := 5) h₆.1 (by omega) (by omega)
  have h₈ := prime_ndvd (q := 5) h₆.2 (by omega) (by omega)
  have h₁₄ := prime_ndvd (q := 5) h₁₂.2 (by omega) (by omega)
  simp only [Nat.dvd_iff_mod_eq_zero] at h₀ h₂ h₆' h₈ h₁₄
  omega

private theorem first_pattern (x : ℕ) : (∀ t ∈ H₁, (x - 1 + t).Prime) ↔
    isTwinAvg x ∧ isTwinAvg (x + 6) ∧ isTwinAvg (x + 18) := by
  cases x with
  | zero => simp [H₁, isTwinAvg, Nat.not_prime_zero]
  | succ p =>
    simp only [H₁, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    change (p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime ∧
      (p + 18).Prime ∧ (p + 20).Prime) ↔
      (p.Prime ∧ (p + 2).Prime) ∧ ((p + 6).Prime ∧ (p + 8).Prime) ∧
      (p + 18).Prime ∧ (p + 20).Prime
    tauto

private theorem second_pattern (x : ℕ) : (∀ t ∈ H₂, (x - 1 + t).Prime) ↔
    isTwinAvg x ∧ isTwinAvg (x + 12) ∧ isTwinAvg (x + 18) := by
  cases x with
  | zero => simp [H₂, isTwinAvg, Nat.not_prime_zero]
  | succ p =>
    simp only [H₂, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    change (p.Prime ∧ (p + 2).Prime ∧ (p + 12).Prime ∧ (p + 14).Prime ∧
      (p + 18).Prime ∧ (p + 20).Prime) ↔
      (p.Prime ∧ (p + 2).Prime) ∧ ((p + 12).Prime ∧ (p + 14).Prime) ∧
      (p + 18).Prime ∧ (p + 20).Prime
    tauto

private theorem endpoints_gt_six {x : ℕ} (h₀ : isTwinAvg x) (h₁₈ : isTwinAvg (x + 18)) : 6 < x := by
  by_contra! hx
  have hn : ¬ (isTwinAvg x ∧ isTwinAvg (x + 18)) := by
    interval_cases x <;> unfold isTwinAvg <;> decide
  exact hn ⟨h₀, h₁₈⟩

private theorem exact_patterns (x : ℕ) : isA350541 x ↔
    (∀ t ∈ H₁, (x - 1 + t).Prime) ∨ (∀ t ∈ H₂, (x - 1 + t).Prime) := by
  rw [first_pattern, second_pattern]
  constructor
  · rintro ⟨h₀, h₁₈, y, ⟨hxy, hyx, hy⟩, _⟩
    rcases interior_center (endpoints_gt_six h₀ h₁₈) h₀ hxy hyx hy with rfl | rfl
    · exact Or.inl ⟨h₀, hy, h₁₈⟩
    · exact Or.inr ⟨h₀, hy, h₁₈⟩
  · rintro (⟨h₀, h₆, h₁₈⟩ | ⟨h₀, h₁₂, h₁₈⟩)
    · have hx := endpoints_gt_six h₀ h₁₈
      refine ⟨h₀, h₁₈, x + 6, ⟨by omega, by omega, h₆⟩, ?_⟩
      rintro y ⟨hxy, hyx, hy⟩
      rcases interior_center hx h₀ hxy hyx hy with h | rfl
      · exact h
      · exact (adjacent_interiors_incompatible hx h₀ h₆ hy).elim
    · have hx := endpoints_gt_six h₀ h₁₈
      refine ⟨h₀, h₁₈, x + 12, ⟨by omega, by omega, h₁₂⟩, ?_⟩
      rintro y ⟨hxy, hyx, hy⟩
      rcases interior_center hx h₀ hxy hyx hy with rfl | h
      · exact (adjacent_interiors_incompatible hx h₀ hy h₁₂).elim
      · exact h

private theorem singular_series_nonneg (H : Finset ℕ) : 0 ≤ hlConstant H := by
  unfold hlConstant
  apply tprod_nonneg
  intro q
  let p : ℕ := q
  have hp : p.Prime := q.property
  have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hone : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hcard : residueCount p H ≤ p := by
    have hsubset : H.image (· % p) ⊆ Finset.range p := by
      intro r hr
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (Nat.mod_lt d hp.pos)
    simpa only [residueCount, Finset.card_range] using Finset.card_le_card hsubset
  change 0 ≤ (1 - (residueCount p H : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ H.card
  apply div_nonneg
  · apply sub_nonneg.mpr
    rw [div_le_iff₀ hpos, one_mul]
    exact_mod_cast hcard
  · exact pow_nonneg (sub_nonneg.mpr ((div_le_iff₀ hpos).2 (by simpa only [one_mul] using hone))) _

private theorem add_asymptotics {a b c d : ℕ → ℝ}
    (ha : Asymptotics.IsEquivalent atTop a c) (hb : Asymptotics.IsEquivalent atTop b d)
    (hc : ∀ᶠ n in atTop, 0 ≤ c n) (hd : ∀ᶠ n in atTop, 0 ≤ d n) :
    Asymptotics.IsEquivalent atTop (a + b) (c + d) := by
  let cPos := fun n => max (c n) 0
  let dPos := fun n => max (d n) 0
  have hcPos : c =ᶠ[atTop] cPos := hc.mono (fun n hn => (max_eq_left hn).symm)
  have hdPos : d =ᶠ[atTop] dPos := hd.mono (fun n hn => (max_eq_left hn).symm)
  have h := IsEquivalent.add_add_of_nonneg (fun n => le_max_right (c n) 0)
    (fun n => le_max_right (d n) 0) (ha.congr_right hcPos) (hb.congr_right hdPos)
  exact h.congr_right (hcPos.symm.add hdPos.symm)

/-- Hardy–Littlewood for the six-tuple with middle twin center `x + 6`. -/
def H1 : Prop := Asymptotics.IsEquivalent atTop
  (fun n : ℕ => (((Finset.range n).filter (fun x => ∀ t ∈ H₁, (x - 1 + t).Prime)).card : ℝ))
  (fun n : ℕ => hlConstant H₁ * ∫ t in (2 : ℝ)..(n : ℝ), 1 / (Real.log t) ^ 6)

/-- Hardy–Littlewood for the six-tuple with middle twin center `x + 12`. -/
def H2 : Prop := Asymptotics.IsEquivalent atTop
  (fun n : ℕ => (((Finset.range n).filter (fun x => ∀ t ∈ H₂, (x - 1 + t).Prime)).card : ℝ))
  (fun n : ℕ => hlConstant H₂ * ∫ t in (2 : ℝ)..(n : ℝ), 1 / (Real.log t) ^ 6)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350541.main := by
  intro h₁ h₂
  let P₁ := fun x : ℕ => ∀ t ∈ H₁, (x - 1 + t).Prime
  let P₂ := fun x : ℕ => ∀ t ∈ H₂, (x - 1 + t).Prime
  let C₁ := fun n : ℕ => (((Finset.range n).filter P₁).card : ℝ)
  let C₂ := fun n : ℕ => (((Finset.range n).filter P₂).card : ℝ)
  let I := fun n : ℕ => ∫ t in (2 : ℝ)..(n : ℝ), 1 / (Real.log t) ^ 6
  have hI : ∀ᶠ n : ℕ in atTop, 0 ≤ I n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    apply intervalIntegral.integral_nonneg_of_forall (by exact_mod_cast hn)
    intro t
    exact div_nonneg zero_le_one ((show Even (6 : ℕ) by decide).pow_nonneg (Real.log t))
  have hN (H : Finset ℕ) : ∀ᶠ n in atTop, 0 ≤ hlConstant H * I n :=
    hI.mono fun n hn => mul_nonneg (singular_series_nonneg H) hn
  have h₁' : Asymptotics.IsEquivalent atTop C₁ (fun n => hlConstant H₁ * I n) := h₁
  have h₂' : Asymptotics.IsEquivalent atTop C₂ (fun n => hlConstant H₂ * I n) := h₂
  refine (add_asymptotics h₁' h₂' (hN H₁) (hN H₂) |>.congr_right ?_).congr_left ?_
  · exact Eventually.of_forall (fun n => by simp only [Pi.add_apply, add_mul, I])
  · apply Eventually.of_forall
    intro n
    let A := (Finset.range n).filter P₁
    let B := (Finset.range n).filter P₂
    have hdis : Disjoint A B := by
      apply Finset.disjoint_left.2
      intro x ha hb
      have hₐ := (first_pattern x).1 (Finset.mem_filter.mp ha).2
      have hᵦ := (second_pattern x).1 (Finset.mem_filter.mp hb).2
      exact adjacent_interiors_incompatible (endpoints_gt_six hₐ.1 hₐ.2.2) hₐ.1 hₐ.2.1 hᵦ.2.1
    have hunion : A ∪ B = (Finset.range n).filter isA350541 := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter, P₁, P₂, exact_patterns]
      tauto
    change (A.card : ℝ) + (B.card : ℝ) = (countA350541 n : ℝ)
    exact_mod_cast ((Finset.card_union_of_disjoint hdis).symm.trans (congrArg Finset.card hunion))

end OMA.R_oeis_a350541_R1

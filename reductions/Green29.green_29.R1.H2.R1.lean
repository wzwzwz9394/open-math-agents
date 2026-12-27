import OMAReductions.R_Green29_green_29_R1
import Mathlib

-- Reduction Green29.green_29.R1.H2.R1 of step Green29.green_29.R1.H2
-- Credit: @MonMothma1ABY

/-!
# Packing translates of a height function

For a height function f, attach to x in A the row z ↦ f (x⁻¹ z).
Two rows are close if their entries differ by at most one everywhere.
With f supported on A⁴, only columns in A⁵ can be nonzero.

* H1 is proved below for every group, length L and window B. A maximal family
  P of pairwise non-close rows gives A ⊆ P S. Every s in S decreases height by
  at most one under left translation. Starting at height L + 1, all words of
  length L therefore land in B. Taking differences allows S to leave A.
* H2 is open. At L = 8 it asks for a height function whose row packing
  number is polynomial in the approximate group parameter. No estimate for
  growing lengths is required.
* To compare this parameter with long roots, `packing_of_long_root` constructs
  the height function explicitly from a set X ⊆ A with (X⁻¹ X)^L ⊆ B.
  It proves |P| |X| ≤ |A A⁻¹| by injecting P × X⁻¹ into A A⁻¹.
  For an approximate group the right side is at most K |A|.
  See A. Gupta, The quantitative structure of approximate groups,
  https://arxiv.org/abs/2612.19666, Theorem 1.3, for a quasipolynomial
  long-root bound. The polynomial packing estimate remains to be shown.
-/

open scoped Pointwise

namespace OMA.R_Green29_green_29_R1_H2_R1

/-- Extraction at arbitrary word length from a packing of translates.
The covering set S consists of differences, so it need not lie in A. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (A B : Finset G) (L : ℕ) (f : G → ℕ),
    f 1 = L + 1 → (∀ z, 0 < f z → z ∈ B) →
    ∃ P ⊆ A, (∀ x ∈ P, ∀ y ∈ P,
      (∀ z, f (x⁻¹ * z) ≤ f (y⁻¹ * z) + 1 ∧ f (y⁻¹ * z) ≤ f (x⁻¹ * z) + 1) → x = y) ∧
    ∃ S : Finset G, S ⊆ A⁻¹ * A ∧ A ⊆ P * S ∧ S ^ L ⊆ B

/-- The remaining packing problem. For a suitable finite-valued height function,
each family of translates by A pairwise separated by at least two has polynomial size. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (G : Type) [Group G] [DecidableEq G],
      (∃ x y : G, x * y ≠ y * x) →
      ∀ m : ℕ, 1 ≤ m → ∀ A : Finset G,
        IsApproximateSubgroup ((2 : ℝ) ^ m) (A : Set G) →
        ∃ f : G → ℕ, f 1 = 9 ∧ (∀ z, f z ≤ 9) ∧ (∀ z, 0 < f z → z ∈ A ^ 4) ∧
          ∀ P ⊆ A, (∀ x ∈ P, ∀ y ∈ P,
            (∀ z, f (x⁻¹ * z) ≤ f (y⁻¹ * z) + 1 ∧ f (y⁻¹ * z) ≤ f (x⁻¹ * z) + 1) → x = y) →
            (P.card : ℝ) ≤ ((2 : ℝ) ^ m) ^ c

/-- A maximal separated subfamily covers even when the rows are indexed with repetition. -/
theorem maximal_rows {G : Type} [DecidableEq G] (A : Finset G)
    (R : G → G → Prop) (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x) :
    ∃ P ⊆ A, (∀ x ∈ P, ∀ y ∈ P, R x y → x = y) ∧ ∀ a ∈ A, ∃ p ∈ P, R p a := by
  classical
  let sep : Finset G → Prop := fun P => ∀ x ∈ P, ∀ y ∈ P, R x y → x = y
  let D := A.powerset.filter sep
  have he : ∅ ∈ D := by simp [D, sep]
  obtain ⟨P, hP, hm⟩ := Finset.exists_max_image D Finset.card ⟨∅, he⟩
  obtain ⟨hsub, hsep⟩ := Finset.mem_filter.mp hP
  have hPA := Finset.mem_powerset.mp hsub
  refine ⟨P, hPA, hsep, ?_⟩
  intro a ha
  by_contra h
  have hn : ∀ p ∈ P, ¬ R p a := fun p hp hpa => h ⟨p, hp, hpa⟩
  have haP : a ∉ P := fun hp => hn a hp (hr a)
  have hi : insert a P ∈ D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha hPA), ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hxa | hxi <;>
      rcases Finset.mem_insert.mp hy with hya | hyi
    · exact hxa.trans hya.symm
    · subst x
      exact (hn _ hyi (hs _ _ hxy)).elim
    · subst y
      exact (hn _ hxi hxy).elim
    · exact hsep x hxi y hyi hxy
  have hle := hm _ hi
  rw [Finset.card_insert_of_notMem haP] at hle
  omega

/-- The loss along a word is at most its length. No commutativity is used. -/
theorem word_loss {G : Type} [Group G] [DecidableEq G] (f : G → ℕ) (S : Finset G)
    (hs : ∀ s ∈ S, ∀ z, f z ≤ f (s * z) + 1) (n : ℕ) :
    ∀ x ∈ S ^ n, f 1 ≤ f x + n := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero, Finset.mem_one] at hx
    simp [hx]
  | succ n ih =>
    intro x hx
    rw [pow_succ'] at hx
    obtain ⟨s, hS, z, hz, rfl⟩ := Finset.mem_mul.mp hx
    have := hs s hS z
    have := ih z hz
    omega

/-- The first hypothesis holds for every finite window B. -/
theorem extract_packing : H1 := by
  classical
  intro G _ _ A B L f hf hB
  let R : G → G → Prop := fun x y =>
    ∀ z, f (x⁻¹ * z) ≤ f (y⁻¹ * z) + 1 ∧ f (y⁻¹ * z) ≤ f (x⁻¹ * z) + 1
  have hr : ∀ x, R x x := by
    intro x z
    exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  have hs : ∀ x y, R x y → R y x := fun _ _ h z => (h z).symm
  obtain ⟨P, hPA, hsep, hcover⟩ := maximal_rows A R hr hs
  let S := (A⁻¹ * A).filter fun s => ∀ z, f z ≤ f (s * z) + 1
  refine ⟨P, hPA, hsep, S, Finset.filter_subset _ _, ?_, ?_⟩
  · intro a ha
    obtain ⟨p, hp, hpa⟩ := hcover a ha
    refine Finset.mem_mul.mpr ⟨p, hp, p⁻¹ * a, Finset.mem_filter.mpr ⟨?_, ?_⟩,
      mul_inv_cancel_left p a⟩
    · exact Finset.mem_mul.mpr ⟨p⁻¹, Finset.mem_inv.mpr ⟨p, hPA hp, rfl⟩, a, ha, rfl⟩
    · intro z
      simpa only [mul_assoc, inv_mul_cancel_left] using (hpa (a * z)).2
  · intro x hx
    have h := word_loss f S (fun _ h => (Finset.mem_filter.mp h).2) L x hx
    apply hB
    omega

/-- An independent comparison with the long-root formulation.
If every length L product of differences from X lies in B, the packing cost is
at most |A A⁻¹| / |X|. This also works with noncommutative G. -/
theorem packing_of_long_root {G : Type} [Group G] [DecidableEq G]
    (A B X : Finset G) (L : ℕ) (hX : X ⊆ A) (hne : X.Nonempty)
    (hroot : (X⁻¹ * X) ^ L ⊆ B) :
    ∃ f : G → ℕ, f 1 = L + 1 ∧ (∀ z, f z ≤ L + 1) ∧ (∀ z, 0 < f z → z ∈ B) ∧
      ∀ P ⊆ A, (∀ x ∈ P, ∀ y ∈ P,
        (∀ z, f (x⁻¹ * z) ≤ f (y⁻¹ * z) + 1 ∧ f (y⁻¹ * z) ≤ f (x⁻¹ * z) + 1) → x = y) →
          P.card * X.card ≤ (A * A⁻¹).card := by
  let D := X⁻¹ * X
  have diff : ∀ x ∈ X, ∀ y ∈ X, x⁻¹ * y ∈ D := by
    intro x hx y hy
    exact Finset.mem_mul.mpr ⟨x⁻¹, Finset.mem_inv.mpr ⟨x, hx, rfl⟩, y, hy, rfl⟩
  have hD : 1 ∈ D := by
    obtain ⟨x, hx⟩ := hne
    simpa using diff x hx x hx
  let I := Finset.range (L + 1)
  let w : G → ℕ → ℕ := fun z i => if z ∈ D ^ i then L + 1 - i else 0
  let f : G → ℕ := fun z => I.sup (w z)
  have bound (z : G) : f z ≤ L + 1 := by
    apply Finset.sup_le_iff.mpr
    intro i _
    unfold w
    split <;> omega
  have lower (z : G) (i : ℕ) (hi : i ≤ L) (hz : z ∈ D ^ i) : L + 1 - i ≤ f z := by
    have h : w z i ≤ f z := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    simpa only [w, if_pos hz] using h
  have move (s : G) (hs : s ∈ D) (z : G) : f z ≤ f (s * z) + 1 := by
    apply Finset.sup_le_iff.mpr
    intro i _
    unfold w
    split
    next hz =>
      by_cases hi : i + 1 ≤ L
      · have hz' : s * z ∈ D ^ (i + 1) := by
          rw [pow_succ']
          exact Finset.mem_mul.mpr ⟨s, hs, z, hz, rfl⟩
        have := lower _ _ hi hz'
        omega
      · omega
    next => omega
  refine ⟨f, le_antisymm (bound 1) ?_, bound, ?_, ?_⟩
  · exact lower 1 0 (Nat.zero_le _) (Finset.one_mem_pow hD)
  · intro z hz
    by_contra h
    have hzero : f z ≤ 0 := by
      apply Finset.sup_le_iff.mpr
      intro i hi
      have hi' : i ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hn : z ∉ D ^ i := fun hz' => h (hroot (Finset.pow_subset_pow_right hD hi' hz'))
      simp only [w, if_neg hn, le_refl]
    omega
  · intro P hP hsep
    have same (p q : G) (hp : p ∈ P) (hq : q ∈ P)
        (u v : G) (hu : u ∈ X) (hv : v ∈ X) (he : p * u⁻¹ = q * v⁻¹) : p = q := by
      have h : p⁻¹ * q = u⁻¹ * v := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, he, inv_mul_cancel_right]
      have h' : q⁻¹ * p = v⁻¹ * u := by simpa using congrArg Inv.inv h
      apply hsep p hp q hq
      intro z
      constructor
      · have hm := move (q⁻¹ * p) (h' ▸ diff v hv u hu) (p⁻¹ * z)
        simpa only [mul_assoc, mul_inv_cancel_left] using hm
      · have hm := move (p⁻¹ * q) (h ▸ diff u hu v hv) (q⁻¹ * z)
        simpa only [mul_assoc, mul_inv_cancel_left] using hm
    have heq : (P * X⁻¹).card = P.card * X⁻¹.card := by
      apply Finset.card_mul_iff.mpr
      rintro ⟨p, x⟩ ⟨hp, hx⟩ ⟨q, y⟩ ⟨hq, hy⟩ he
      change p * x = q * y at he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_inv.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_inv.mp hy
      have hpq := same p q hp hq u v hu hv he
      subst q
      exact Prod.ext rfl (mul_left_cancel he)
    have hsub : P * X⁻¹ ⊆ A * A⁻¹ := by
      intro z hz
      obtain ⟨p, hp, x, hx, rfl⟩ := Finset.mem_mul.mp hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_inv.mp hx
      exact Finset.mem_mul.mpr ⟨p, hP hp, u⁻¹, Finset.mem_inv.mpr ⟨u, hX hu, rfl⟩, rfl⟩
    rw [Finset.card_inv] at heq
    exact heq ▸ Finset.card_le_card hsub

theorem main : H1 → H2 → OMA.R_Green29_green_29_R1.H2 := by
  intro extract hp
  obtain ⟨c, hc, pack⟩ := hp
  refine ⟨1, c, zero_lt_one, hc, ?_⟩
  intro G _ _ hnc m hm A hA
  obtain ⟨f, hf, _, hsupp, hpack⟩ := pack G hnc m hm A hA
  obtain ⟨P, hP, hsep, S, _, hcov, hpow⟩ := extract G A (A ^ 4) 8 f hf hsupp
  refine ⟨S, ?_, hpow⟩
  have hcard : A.card ≤ P.card * S.card :=
    (Finset.card_le_card hcov).trans Finset.card_mul_le
  have hp' : (A.card : ℝ) ≤ ((2 : ℝ) ^ m) ^ c * S.card := by
    calc
      _ ≤ (P.card : ℝ) * S.card := by exact_mod_cast hcard
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpack P hP hsep) (by positivity)
  rw [one_mul, Real.rpow_neg (by positivity)]
  exact (inv_mul_le_iff₀ (by positivity)).mpr hp'

end OMA.R_Green29_green_29_R1_H2_R1

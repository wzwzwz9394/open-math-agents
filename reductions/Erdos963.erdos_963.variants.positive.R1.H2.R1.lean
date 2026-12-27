import OMAReductions.R_Erdos963_erdos_963_variants_positive_R1

/-!
Normalize by the smallest positive value attainable at the maximum by an integer
labeling preserving short relations. Mod-two rigidity lifts to uniqueness of
such labelings at fixed anchor by infinite descent. Thus the minimal labeling
is a scaled copy and has no common factor.

For H1, extend the maximum to a maximal dissociated set of size r ≤ k.
Every element is a signed sum of this set. Approximate the other r-1 ratios
to the maximum simultaneously by pigeonholing multiples into boxes of side
1/(k(k+1)). Extend the rounded coordinates by the signed sums. On a short
relation the total rounding error is strictly below one, hence zero.

H2 is a finite collision problem for each k. The indices are arbitrary names
for distinct bounded weights and can be relabeled by the weights themselves.
-/

open Finset

namespace OMA.R_Erdos963_erdos_963_variants_positive_R1_H2_R1

/-- Small integer solution to the short relation equations, with one prescribed
coordinate positive. No injectivity or positivity elsewhere is required. -/
def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ Odd x) →
    (∀ D ⊆ O, D.card = k + 1 → ¬ AddDissociated (D : Set ℤ)) →
    ∀ m ∈ O, (∀ x ∈ O, x ≤ m) →
    ∃ f : ℤ → ℤ, 0 < f m ∧ f m ≤ ((k : ℤ) * (k + 1)) ^ (k - 1) ∧
      ∀ P ⊆ O, ∀ N ⊆ O, Disjoint P N → (P ∪ N).Nonempty → P.card + N.card ≤ k + 1 →
        P.sum id = N.sum id → P.sum f = N.sum f

/-- Primitive bounded odd weights with rigid short collisions admit a
collision-free selection of size k+1 above the threshold. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∀ I : Finset ℤ, ∀ w : ℤ → ℤ, Set.InjOn w I →
    (∀ i ∈ I, 0 < w i ∧ Odd (w i) ∧ w i ≤ ((k : ℤ) * (k + 1)) ^ (k - 1)) →
    (∀ d : ℤ, 1 < d → (∀ i ∈ I, d ∣ w i) → False) →
    (∀ ψ : ℤ → ZMod 2,
      (∀ P ⊆ I, ∀ N ⊆ I, Disjoint P N → (P ∪ N).Nonempty → P.card + N.card ≤ k + 1 →
        P.sum w = N.sum w → ∑ x ∈ P ∪ N, ψ x = 0) →
      ∀ x ∈ I, ∀ y ∈ I, ψ x = ψ y) →
    2 ^ k < I.card → ∃ D ⊆ I, D.card = k + 1 ∧
      ∀ P ⊆ D, ∀ N ⊆ D, P.sum w = N.sum w → P = N

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_variants_positive_R1.H2 := by
  classical
  intro small finiteCase k hk O ho hd rigid
  by_contra! big
  have ne : O.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
  let m := O.max' ne
  have hm : m ∈ O := O.max'_mem ne
  have mp := (ho m hm).1
  have top : ∀ x ∈ O, x ≤ m := fun x hx ↦ O.le_max' x hx
  let R := fun f : ℤ → ℤ ↦ ∀ P ⊆ O, ∀ N ⊆ O, Disjoint P N → (P ∪ N).Nonempty →
    P.card + N.card ≤ k + 1 → P.sum id = N.sum id → P.sum f = N.sum f
  have divide : ∀ f : ℤ → ℤ, R f → ∀ d : ℤ, 1 < d → (∀ i ∈ O, d ∣ f i) →
      R (fun i ↦ f i / d) := by
    intro f hf d hd' dvd P hp N hn dis non len eq
    have aux : ∀ S ⊆ O, d * (∑ i ∈ S, f i / d) = S.sum f := by
      intro S hs
      rw [mul_sum]
      exact sum_congr rfl fun i hi ↦ Int.mul_ediv_cancel' (dvd i (hs hi))
    apply mul_left_cancel₀ (show d ≠ 0 by omega)
    rw [aux P hp, aux N hn]
    exact hf P hp N hn dis non len eq
  have parity : ∀ f : ℤ → ℤ, R f → ∀ i ∈ O, (f i : ZMod 2) = (f m : ZMod 2) := by
    intro f hf i hi
    refine rigid (fun j ↦ (f j : ZMod 2)) ?_ i hi m hm
    intro P hp N hn dis non len eq
    have e := congrArg (fun z : ℤ ↦ (z : ZMod 2)) (hf P hp N hn dis non len eq)
    simp only [Int.cast_sum] at e
    rw [sum_union dis, e]
    exact CharTwo.add_self_eq_zero _
  have unique : ∀ f : ℤ → ℤ, R f → f m = 0 → ∀ i ∈ O, f i = 0 := by
    intro f hf fm i hi
    suffices ∀ n : ℕ, ∀ g : ℤ → ℤ, R g → g m = 0 → (g i).natAbs = n → g i = 0 from
      this _ f hf fm rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro g hg gm gn
      have dv : ∀ j ∈ O, 2 ∣ g j := by
        intro j hj
        have e := parity g hg j hj
        rw [gm, Int.cast_zero] at e
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
      by_contra nz
      have di := dv i hi
      have z := ih (g i / 2).natAbs (by omega) _ (divide g hg 2 (by decide) dv)
        (by simp [gm]) rfl
      change g i / 2 = 0 at z
      omega
  obtain ⟨a, ha, bound, ra⟩ := small k hk O ho hd m hm top
  let Q := fun n : ℕ ↦ ∃ f : ℤ → ℤ, R f ∧ 0 < f m ∧ (f m).toNat = n
  have ex : ∃ n, Q n := ⟨_, a, ra, ha, rfl⟩
  obtain ⟨w, rw', wp, wn⟩ := Nat.find_spec ex
  have wb := Nat.find_min' ex (show Q (a m).toNat from ⟨a, ra, ha, rfl⟩)
  have primitive : ∀ d : ℤ, 1 < d → (∀ i ∈ O, d ∣ w i) → False := by
    intro d hd' dvd
    have pos : 0 < w m / d := by
      have e := Int.mul_ediv_cancel' (dvd m hm)
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d by omega) h
      omega
    have lt := Int.ediv_lt_self_of_pos_of_ne_one wp (show d ≠ 1 by omega)
    have le := Nat.find_min' ex (show Q (w m / d).toNat from
      ⟨_, divide w rw' d hd' dvd, pos, rfl⟩)
    omega
  have odd : Odd (w m) := by
    by_contra h
    have ev : Even (w m) := by simpa using h
    apply primitive 2 (by decide)
    intro i hi
    have e := parity w rw' i hi
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd (w m) 2).mpr (even_iff_two_dvd.mp ev)] at e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have scale : ∀ i ∈ O, m * w i = w m * i := by
    intro i hi
    apply sub_eq_zero.mp
    refine unique (fun j ↦ m * w j - w m * j) ?_ (by ring) i hi
    intro P hp N hn dis non len eq
    change (∑ j ∈ P, j) = ∑ j ∈ N, j at eq
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
      rw' P hp N hn dis non len eq, eq]
  have inj : Set.InjOn w O := by
    intro i hi j hj eq
    apply mul_left_cancel₀ wp.ne'
    rw [← scale i hi, ← scale j hj, eq]
  have rangeW : ∀ i ∈ O, 0 < w i ∧ Odd (w i) ∧ w i ≤ ((k : ℤ) * (k + 1)) ^ (k - 1) := by
    intro i hi
    refine ⟨?_, ZMod.intCast_eq_one_iff_odd.mp ((parity w rw' i hi).trans
      (ZMod.intCast_eq_one_iff_odd.mpr odd)), ?_⟩
    · have e := scale i hi
      nlinarith [mul_pos wp (ho i hi).1]
    · have le : w i ≤ w m := by
        apply le_of_mul_le_mul_left _ mp
        rw [scale i hi, mul_comm m]
        exact mul_le_mul_of_nonneg_left (top i hi) wp.le
      omega
  obtain ⟨D, sub, size, free⟩ := finiteCase k hk O w inj rangeW primitive
    (fun ψ hψ ↦ rigid ψ fun P hp N hn dis non len eq ↦
      hψ P hp N hn dis non len (rw' P hp N hn dis non len eq)) big
  apply hd D sub size
  intro P hp N hn eq
  have p := coe_subset.mp hp
  have n := coe_subset.mp hn
  apply free P p N n
  have aux : ∀ S ⊆ D, m * S.sum w = w m * ∑ j ∈ S, j := by
    intro S hs
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun i hi ↦ scale i (sub (hs hi))
  apply mul_left_cancel₀ mp.ne'
  change (∑ j ∈ P, j) = ∑ j ∈ N, j at eq
  rw [aux P p, aux N n, eq]

end OMA.R_Erdos963_erdos_963_variants_positive_R1_H2_R1

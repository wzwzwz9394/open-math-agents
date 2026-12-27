import OMAReductions.R_Erdos1029_erdos_1029_R3

-- Reduction Erdos1029.erdos_1029.R3.H2.R2 of step Erdos1029.erdos_1029.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos1029_erdos_1029_R3_H2_R2

open Finset SimpleGraph Filter
open scoped Classical

/-- Each prescribed k-set consumes k choose 2 bits. Count the assignments
by their unconstrained part, which can be completed in two colours. -/
private lemma twoColours {α : Type} [DecidableEq α] (E T : Finset α)
    (h : T ⊆ E) :
    (((E \ T).powerset ∪ (E \ T).powerset.image (fun P => T ∪ P)).card) *
      2 ^ T.card ≤ 2 * 2 ^ E.card := by
  have ht := Finset.card_le_card h
  have hsize : ((E \ T).powerset).card * 2 ^ T.card = 2 ^ E.card := by
    rw [card_powerset, card_sdiff_of_subset h, ← pow_add, Nat.sub_add_cancel ht]
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_union_le _ _)) ?_
  refine le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left Finset.card_image_le _)) ?_
  rw [add_mul, hsize, two_mul]

private lemma countGraph (n k : ℕ) (h : 2 * n.choose k < 2 ^ k.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  let E := (univ : Finset (Fin n)).powersetCard 2
  let K := (univ : Finset (Fin n)).powersetCard k
  let T := fun s : Finset (Fin n) => s.powersetCard 2
  let bad := fun s : Finset (Fin n) =>
    (E \ T s).powerset ∪ (E \ T s).powerset.image (fun P => T s ∪ P)
  have sub (s : Finset (Fin n)) : T s ⊆ E := by
    intro u hu
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hu).2⟩
  have hsmall : (K.biUnion bad).card * 2 ^ k.choose 2 < E.powerset.card * 2 ^ k.choose 2 := by
    calc
      _ ≤ (∑ s ∈ K, (bad s).card) * 2 ^ k.choose 2 :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _s ∈ K, 2 * 2 ^ E.card := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro s hs
        have hcard : (T s).card = k.choose 2 := by
          rw [show T s = s.powersetCard 2 from rfl, card_powersetCard, (mem_powersetCard.mp hs).2]
        rw [← hcard]
        exact twoColours E (T s) (sub s)
      _ = 2 ^ E.card * (2 * n.choose k) := by
        simp only [Finset.sum_const, smul_eq_mul, K, card_powersetCard, card_univ, Fintype.card_fin]
        ring
      _ < _ := by rw [card_powerset]; exact Nat.mul_lt_mul_of_pos_left h (by positivity)
  have hout : ¬ E.powerset ⊆ K.biUnion bad := by
    intro hs
    exact hsmall.not_ge (Nat.mul_le_mul_right _ (card_le_card hs))
  obtain ⟨P, hP, ho⟩ := Finset.not_subset.mp hout
  have hp : P ⊆ E := mem_powerset.mp hP
  let G := SimpleGraph.fromRel (fun x y : Fin n => ({x,y} : Finset (Fin n)) ∈ P)
  have adj {x y : Fin n} (hne : x ≠ y) : G.Adj x y ↔ ({x,y} : Finset (Fin n)) ∈ P := by
    simp only [G, fromRel_adj, Finset.pair_comm y x, or_self]
    exact and_iff_right hne
  refine ⟨G, ?_, ?_⟩
  · intro s hs
    apply ho
    refine mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hs.2⟩, ?_⟩
    have ht : T s ⊆ P := by
      intro u hu
      obtain ⟨hus, hcard⟩ := mem_powersetCard.mp hu
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      exact (adj hxy).mp (hs.1 (hus (by simp : x ∈ ({x,y} : Finset _)))
        (hus (by simp : y ∈ ({x,y} : Finset _))) hxy)
    apply mem_union.mpr
    right
    refine mem_image.mpr ⟨P \ T s, mem_powerset.mpr (sdiff_subset_sdiff hp (Subset.refl _)), ?_⟩
    exact union_sdiff_of_subset ht
  · intro s hs
    apply ho
    refine mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hs.2⟩, ?_⟩
    apply mem_union.mpr
    left
    apply mem_powerset.mpr
    intro u hu
    refine mem_sdiff.mpr ⟨hp hu, ?_⟩
    intro hut
    obtain ⟨hus, hcard⟩ := mem_powersetCard.mp hut
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    have hc := hs.1 (hus (by simp : x ∈ ({x,y} : Finset _)))
      (hus (by simp : y ∈ ({x,y} : Finset _))) hxy
    exact ((G.compl_adj x y).mp hc).2 ((adj hxy).mpr hu)

private lemma manyVertices (L m : ℕ) (hm : 1 ≤ m) (hL : 4 * L ^ 2 ≤ m) :
    2 * (L * 2 ^ m).choose (m + m) < 2 ^ (m + m).choose 2 := by
  have hfac : 2 * L ^ (m + m) * 2 ^ m < (m + m).factorial := by
    calc
      _ ≤ 2 ^ m * L ^ (m + m) * 2 ^ m := by
        have : 2 ≤ (2 : ℕ) ^ m := by
          simpa using (Nat.pow_le_pow_right (show 0 < 2 by decide) hm)
        gcongr
      _ = (4 * L ^ 2) ^ m := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, mul_pow, ← pow_mul, ← pow_mul, two_mul,
          pow_add, pow_add]
        ring
      _ < (m + 1) ^ m := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ m.factorial * (m + 1) ^ m := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ _ := Nat.factorial_mul_pow_le_factorial
  have hex : m + (m + m).choose 2 = m * (m + m) := by
    rw [Nat.choose_two_right, Nat.add_mul, ← two_mul, Nat.mul_div_cancel_left _ (by decide)]
    have hsub : m + m - 1 + 1 = m + m := by omega
    conv => rhs; arg 2; rw [← hsub]
    ring
  apply (Nat.mul_lt_mul_left (Nat.factorial_pos (m + m))).mp
  calc
    _ = 2 * (L * 2 ^ m).descFactorial (m + m) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ring
    _ ≤ 2 * (L * 2 ^ m) ^ (m + m) :=
      Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ = (2 * L ^ (m + m) * 2 ^ m) * 2 ^ (m + m).choose 2 := by
      rw [mul_pow, ← pow_mul, ← hex, pow_add]
      ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hfac (by positivity)

/-- A local prohibition on a turnaround propagates a single drop. -/
private lemma propagate (D : ℕ → ℕ) (k : ℕ)
    (h : ∀ j ≥ k, D (j+1) ^ 2 ≤ 2 * D j ^ 2 → D (j+2) ^ 2 ≤ 2 * D (j+1) ^ 2)
    (h0 : D (k+1) ^ 2 ≤ 2 * D k ^ 2) :
    ∀ j ≥ k, D j ^ 2 ≤ 2 ^ j * D k ^ 2 := by
  have fall : ∀ j ≥ k, D (j+1) ^ 2 ≤ 2 * D j ^ 2 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact h0
    | succ n hn ih => exact h n hn ih
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact Nat.le_mul_of_pos_left _ (by positivity)
  | succ n hn ih =>
    calc
      _ ≤ 2 * D n ^ 2 := fall n hn
      _ ≤ 2 * (2 ^ n * D k ^ 2) := Nat.mul_le_mul_left 2 ih
      _ = _ := by rw [pow_succ]; ring

private lemma forceRise (D : ℕ → ℕ)
    (large : ∀ L m : ℕ, 1 ≤ m → 4 * L ^ 2 ≤ m → L * 2 ^ m < D (m + m))
    (k : ℕ)
    (h : ∀ j ≥ k, D (j+1) ^ 2 ≤ 2 * D j ^ 2 → D (j+2) ^ 2 ≤ 2 * D (j+1) ^ 2) :
    2 * D k ^ 2 < D (k+1) ^ 2 := by
  by_contra! hd
  let m := 4 * D k ^ 2 + k + 1
  have hu := propagate D k h hd (m + m) (by unfold m; omega)
  have hl := large (D k) m (by unfold m; omega) (by unfold m; omega)
  apply hu.not_gt
  calc
    _ = (D k * 2 ^ m) ^ 2 := by rw [pow_add]; ring
    _ < _ := Nat.pow_lt_pow_left hl (by decide)

private lemma compareSteps (A B D : ℕ)
    (hB : B ^ 2 ≤ A * D) (hD : 2 * A ^ 2 < D ^ 2) :
    Real.sqrt (Real.sqrt 2) * (B : ℝ) ≤ (D : ℝ) := by
  have h1 : (B : ℝ) ^ 2 ≤ (A : ℝ) * D := by exact_mod_cast hB
  have h2 : 2 * (A : ℝ) ^ 2 < (D : ℝ) ^ 2 := by exact_mod_cast hD
  have hr : Real.sqrt 2 * (A : ℝ) ≤ (D : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact h2.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Real.sqrt 2)]
  calc
    _ ≤ Real.sqrt 2 * ((A : ℝ) * D) := by gcongr
    _ = (Real.sqrt 2 * A) * D := by ring
    _ ≤ (D : ℝ) * D := by gcongr
    _ = _ := (sq _).symm

/-- A multiplicative comparison within a single adjacent Ramsey square. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    classicalRamsey (k + 1) k ^ 2 ≤
      classicalRamsey k k * classicalRamsey (k + 1) (k + 1)

/-- Rule out a local turnaround of D(j)^2 / 2^j at all sufficiently
large indices, where D(j) is the diagonal Ramsey number. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    classicalRamsey (k + 1) (k + 1) ^ 2 ≤ 2 * classicalRamsey k k ^ 2 →
      classicalRamsey (k + 2) (k + 2) ^ 2 ≤ 2 * classicalRamsey (k + 1) (k + 1) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R3.H2 := by
  intro hcross hlocal
  let D := fun k : ℕ => classicalRamsey k k
  have large : ∀ L m : ℕ, 1 ≤ m → 4 * L ^ 2 ≤ m → L * 2 ^ m < D (m + m) := by
    intro L m hm hL
    exact OMA.R_Erdos1029_erdos_1029_R3.lt_classicalRamsey_diag
      (countGraph _ _ (manyVertices L m hm hL))
  unfold H2 at hlocal
  obtain ⟨K, hK⟩ := eventually_atTop.1 hlocal
  unfold H1 at hcross
  unfold OMA.R_Erdos1029_erdos_1029_R3.H2
  filter_upwards [hcross, eventually_ge_atTop K] with k hk hkl
  exact compareSteps _ _ _ hk (forceRise D large k (fun j hj => hK j (hkl.trans hj)))

end OMA.R_Erdos1029_erdos_1029_R3_H2_R2

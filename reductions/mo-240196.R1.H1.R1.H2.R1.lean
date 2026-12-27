import OMAReductions.R_mo_240196_R1_H1_R1

-- Reduction mo-240196.R1.H1.R1.H2.R1 of step mo-240196.R1.H1.R1.H2
-- Credit: @thematthewdunlop-cpu

/-!
A two-moment criterion for the distinct-summand process, MO 240196.
The question is due to Dominic van der Zypen. @jarrettbranch chose the
distinct-term convention, @UlteriorAI introduced the dyadic stage bound,
and @Deldor14 isolated the two-parent age condition.

Take consecutive blocks of length L = 2^(t/4), with integer division.
Write X for the sum of the representation counts on a block, and Y
for the sum of their squares. H2 controls the mass of same-age pairs
on blocks with X ≤ 2L. On the other blocks, H3 controls the fraction
for which k(LY - X²) > X². Neither test counts unique values.

H1 is the finite second-moment inequality, proved separately. The
total same-age count, multiplied by k, is at most six times the
length of the dyadic window once both block tests hold for k.
-/

open Finset
open OMA.S_mo_240196
open scoped Classical

namespace OMA.R_mo_240196_R1_H1_R1_H2_R1

/-- The sharp single-level bound from two raw moments, with no division. -/
def H1 : Prop := ∀ (W : Finset ℕ) (f : ℕ → ℕ),
  let L := W.card
  let X := ∑ z ∈ W, f z
  let Y := ∑ z ∈ W, f z ^ 2
  let c := (W.filter fun z => f z = 1).card
  c * (Y + L) + X ^ 2 ≤ L * Y + 2 * c * X

/-- In blocks of low total multiplicity the mass of pairs born together
is negligible. The counts include repeated representations. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → ∃ T : ℕ, ∀ t ≥ T,
  let P := step^[t] ({1, 2} : Finset ℕ)
  let S := step P
  let F := S \ P
  let L := 2 ^ (t / 4)
  let W := fun j : ℕ => Ico (j * L) ((j+1) * L)
  let r := fun (A : Finset ℕ) (z : ℕ) =>
    ((A ×ˢ A).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = z).card
  let low := (range (2 ^ (t+3-t/4))).filter fun j => (∑ z ∈ W j, r S z) ≤ 2 * L
  k * (∑ j ∈ low, ∑ z ∈ W j, r F z) ≤ 2 ^ (t+3)

/-- In high-multiplicity blocks the relative variance tends to zero
in measure. Only the first and second moments of the counts are used. -/
def H3 : Prop := ∀ k : ℕ, 0 < k → ∃ T : ℕ, ∀ t ≥ T,
  let S := step (step^[t] ({1, 2} : Finset ℕ))
  let L := 2 ^ (t / 4)
  let W := fun j : ℕ => Ico (j * L) ((j+1) * L)
  let r := fun z : ℕ =>
    ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = z).card
  let X := fun j => ∑ z ∈ W j, r z
  let Y := fun j => ∑ z ∈ W j, r z ^ 2
  let N := 2 ^ (t+3-t/4)
  k * ((range N).filter fun j =>
    2 * L < X j ∧ (k + 1) * X j ^ 2 < k * L * Y j).card ≤ N

/-- A block averaging over two pairs per site cannot have many singletons
if its relative variance is at most 1/k. All inequalities are integral. -/
lemma dense_estimate (cert : H1) (k : ℕ) (W : Finset ℕ) (f : ℕ → ℕ)
    (hi : 2 * W.card < ∑ z ∈ W, f z)
    (flat : k * W.card * (∑ z ∈ W, f z ^ 2) ≤ (k+1) * (∑ z ∈ W, f z) ^ 2) :
    k * (W.filter fun z => f z = 1).card ≤ 4 * W.card := by
  let X := ∑ z ∈ W, f z
  let Y := ∑ z ∈ W, f z ^ 2
  let L := W.card
  let c := (W.filter fun z => f z = 1).card
  have cs : X ^ 2 ≤ L * Y := by
    simpa [X, L, Y] using sum_mul_sq_le_sq_mul_sq W (fun _ => (1 : ℕ)) f
  have sharp : c * (Y + L) + X ^ 2 ≤ L * Y + 2 * c * X := cert W f
  change 2 * L < X at hi
  change k * L * Y ≤ (k+1) * X ^ 2 at flat
  have gap : c * X ^ 2 + 8 * c * L * X ≤ 4 * c * X ^ 2 + 4 * c * L ^ 2 := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hi.le
    rw [ha]
    nlinarith only [Nat.zero_le (c * L * a), Nat.zero_le (c * a ^ 2)]
  have spread : c * X ^ 2 + 4 * L * X ^ 2 ≤ 4 * L * L * Y := by
    nlinarith only [gap, Nat.mul_le_mul_left c cs, Nat.mul_le_mul_left L sharp]
  have xp : 0 < X := by omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos xp 2)
  change k * c * X ^ 2 ≤ 4 * L * X ^ 2
  nlinarith only [Nat.mul_le_mul_left k spread, Nat.mul_le_mul_left (4 * L) flat]

/-- The two exceptional costs can be paid separately. The set A need
only be supported where u is positive and f is exactly one. -/
lemma two_moment_bound (cert : H1) (A : Finset ℕ) (u f : ℕ → ℕ)
    (ha : ∀ z ∈ A, 0 < u z ∧ f z = 1) (k L N : ℕ) (lp : 0 < L)
    (cover : ∀ z ∈ A, z < N * L)
    (W : ℕ → Finset ℕ) (hw : ∀ j, W j = Ico (j * L) ((j+1) * L))
    (small : k * (∑ j ∈ (range N).filter (fun j => (∑ z ∈ W j, f z) ≤ 2 * L),
      ∑ z ∈ W j, u z) ≤ N * L)
    (large : k * ((range N).filter fun j =>
      2 * L < (∑ z ∈ W j, f z) ∧ (k+1) * (∑ z ∈ W j, f z) ^ 2 <
        k * L * (∑ z ∈ W j, f z ^ 2)).card ≤ N) :
    k * A.card ≤ 6 * (N * L) := by
  let C := fun j => (W j).filter (· ∈ A)
  let low := fun j => (∑ z ∈ W j, f z) ≤ 2 * L
  let bad := fun j => 2 * L < (∑ z ∈ W j, f z) ∧
      (k+1) * (∑ z ∈ W j, f z) ^ 2 < k * L * (∑ z ∈ W j, f z ^ 2)
  have cw (j : ℕ) : (W j).card = L := by
    rw [hw, Nat.card_Ico, Nat.succ_mul]
    omega
  have included : A ⊆ (range N).biUnion C := by
    intro z hz
    refine mem_biUnion.mpr ⟨z / L, mem_range.mpr ((Nat.div_lt_iff_lt_mul lp).mpr
      (cover z hz)), mem_filter.mpr ⟨?_,hz⟩⟩
    rw [hw]
    exact mem_Ico.mpr ⟨Nat.div_mul_le_self _ _, by
      rw [mul_comm]; exact Nat.lt_mul_div_succ z lp⟩
  have mass (j : ℕ) : (C j).card ≤ ∑ z ∈ W j, u z := by
    calc
      _ = ∑ _z ∈ C j, (1 : ℕ) := by simp
      _ ≤ ∑ z ∈ C j, u z := sum_le_sum fun z hz => (ha z (mem_filter.mp hz).2).1
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have atOne (j : ℕ) : C j ⊆ (W j).filter fun z => f z = 1 := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(ha z (mem_filter.mp hz).2).2⟩
  have per (j : ℕ) : k * (C j).card ≤ 4 * L +
      k * (if low j then ∑ z ∈ W j, u z else 0) +
      k * L * (if bad j then 1 else 0) := by
    by_cases h : low j
    · rw [if_pos h]
      exact (Nat.mul_le_mul_left k (mass j)).trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    rw [if_neg h]
    by_cases b : bad j
    · rw [if_pos b, mul_one]
      refine (Nat.mul_le_mul_left k ?_).trans (Nat.le_add_left _ _)
      exact (card_filter_le (W j) (· ∈ A)).trans (cw j).le
    have hi := lt_of_not_ge h
    have close := le_of_not_gt fun ne => b ⟨hi,ne⟩
    have d := dense_estimate cert k (W j) f (by rw [cw]; exact hi) (by rw [cw]; exact close)
    rw [cw] at d
    exact ((Nat.mul_le_mul_left k (card_le_card (atOne j))).trans d).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have s := sum_le_sum (s := range N) (fun j _ => per j)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_const, smul_eq_mul, card_range, ← sum_filter, ← mul_sum, ← card_filter] at s
  have inc := Nat.mul_le_mul_left k ((card_le_card included).trans card_biUnion_le)
  have pressure : k * L * ((range N).filter bad).card ≤ N * L := by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right L large
  refine (inc.trans s).trans ?_
  change k * (∑ j ∈ (range N).filter low, ∑ z ∈ W j, u z) ≤ N * L at small
  nlinarith only [small, pressure]

private theorem support (t : ℕ) :
    ∀ z ∈ step^[t] ({1,2} : Finset ℕ), z ≤ 2 ^ (t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro z hz
    rw [Function.iterate_succ_apply'] at hz
    rw [pow_succ]
    rcases mem_union.mp hz with hold | hnew
    · specialize ih z hold
      omega
    · have h := mem_range.mp (mem_filter.mp hnew).1
      have m : (step^[t] ({1,2} : Finset ℕ)).sup id ≤ 2 ^ (t+1) :=
        Finset.sup_le_iff.mpr ih
      omega

theorem main : H1 → H2 → H3 → OMA.R_mo_240196_R1_H1_R1.H2 := by
  intro cert small large δ pos
  obtain ⟨k, hk⟩ := exists_nat_gt (48 / δ)
  have kp : 0 < k := by
    exact_mod_cast (lt_trans (by positivity : 0 < (48 : ℝ) / δ) hk)
  obtain ⟨T, hT⟩ := small k kp
  obtain ⟨V, hV⟩ := large k kp
  refine ⟨max T V, fun t ht => ?_⟩
  let J := fun i : ℕ => step^[i] ({1, 2} : Finset ℕ)
  let v := fun i : ℕ => J (i+1) \ J i
  let pairs := fun (S : Finset ℕ) (z : ℕ) =>
    (S ×ˢ S).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = z
  change ((((v (t+1)).filter fun z =>
    0 < ((pairs (J (t+1)) z).filter fun p =>
       p.1 ∈ v t ∧ p.2 ∈ v t).card).card : ℕ) : ℝ) ≤ δ * 2 ^ t
  have up (i : ℕ) : J (i+1) = step (J i) := Function.iterate_succ_apply' _ _ _
  dsimp only [v]
  simp only [up (t+1), up t]
  let S := step (J t)
  let F := S \ J t
  let A := (step S \ S).filter fun z =>
    0 < ((pairs S z).filter fun p => p.1 ∈ F ∧ p.2 ∈ F).card
  let L : ℕ := 2 ^ (t / 4)
  let N : ℕ := 2 ^ (t+3-t/4)
  let W := fun j : ℕ => Ico (j * L) ((j+1) * L)
  have size : N * L = 2 ^ (t+3) := by
    unfold N L
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have cover (z : ℕ) (hz : z ∈ A) : z < N * L := by
    rw [size]
    -- The increasing pair makes the upper endpoint strict.
    obtain ⟨p,hp⟩ := card_pos.mp (mem_filter.mp hz).2
    obtain ⟨prod,lt,eq⟩ := mem_filter.mp (mem_filter.mp hp).1
    have upper := (mem_product.mp prod).2
    change p.2 ∈ S at upper
    have bound := support (t+1) p.2 (by change p.2 ∈ J (t+1); rw [up]; exact upper)
    change z < 2 ^ (t+1+1+1)
    rw [pow_succ, mul_two, ← eq]
    exact Nat.add_lt_add_of_lt_of_le (lt_of_lt_of_le lt bound) bound
  have ha (z : ℕ) (hz : z ∈ A) : 0 < (pairs F z).card ∧ (pairs S z).card = 1 := by
    obtain ⟨mem, good⟩ := mem_filter.mp hz
    obtain ⟨p,hp⟩ := card_pos.mp good
    obtain ⟨hs,hf⟩ := mem_filter.mp hp
    refine ⟨card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_product.mpr hf,(mem_filter.mp hs).2⟩⟩,?_⟩
    obtain ⟨added, outside⟩ := mem_sdiff.mp mem
    exact (mem_filter.mp ((mem_union.mp added).resolve_left outside)).2.2
  have bound := two_moment_bound cert A (fun z => (pairs F z).card) (fun z => (pairs S z).card)
    ha k L N (by unfold L; positivity) cover W (fun _ => rfl)
    (by rw [size]; exact hT t (by omega)) (hV t (by omega))
  rw [size, pow_add] at bound
  change (A.card : ℝ) ≤ δ * 2 ^ t
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by exact_mod_cast kp)
  calc
    (k : ℝ) * A.card ≤ 6 * (2 ^ t * 2 ^ 3) := by exact_mod_cast bound
    _ = (48 : ℝ) * 2 ^ t := by ring
    _ ≤ k * δ * 2 ^ t := mul_le_mul_of_nonneg_right ((div_lt_iff₀ pos).mp hk).le (by positivity)
    _ = _ := by ring

end OMA.R_mo_240196_R1_H1_R1_H2_R1

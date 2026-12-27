import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1
open scoped BigOperators

/-- The change in phase along the first k steps of the cycle through v. -/
def changeAt {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3) (v : V) (k : ℕ) : ZMod 3 :=
  ∑ i ∈ Finset.range k, (1 - y ((n ^ i) v))

/-- The matching label is zero for an unused edge, one at a leaf, and two at a center. -/
def permits (label phase : ZMod 3) : Prop :=
  (label = 1 → phase = 0) ∧ (label = 2 → phase ≠ 2)

/-- The number of vertices on the oriented cycle through v. -/
noncomputable def cycleLength {V : Type} (n : Equiv.Perm V) (v : V) : ℕ :=
  Function.minimalPeriod n v

/-- Checking one turn of each cycle suffices once its total change is zero. -/
def orbitTest {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3) : Prop :=
  ∀ v, changeAt n y v (cycleLength n v) = 0 ∧
    ∃ a : ZMod 3, ∀ k < cycleLength n v,
      permits (y ((n ^ k) v)) (a + changeAt n y v k)

private theorem powShift {V : Type} (n : Equiv.Perm V) (v : V) (i j : ℕ) :
    (n ^ (i + j)) v = (n ^ j) ((n ^ i) v) := by
  rw [Nat.add_comm, pow_add, Equiv.Perm.mul_apply]

private theorem changeAdd {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3)
    (v : V) (i j : ℕ) :
    changeAt n y v (i + j) = changeAt n y v i + changeAt n y ((n ^ i) v) j := by
  induction j with
  | zero => simp [changeAt]
  | succ j ih =>
    simp only [Nat.add_succ, changeAt, Finset.sum_range_succ] at ih ⊢
    rw [ih, powShift, add_assoc]

private theorem changeEq {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3)
    (closed : ∀ v k, (n ^ k) v = v → changeAt n y v k = 0)
    (v : V) (i j : ℕ) (h : (n ^ i) v = (n ^ j) v) :
    changeAt n y v i = changeAt n y v j := by
  have forward (k l : ℕ) (hk : k ≤ l) (e : (n ^ k) v = (n ^ l) v) :
      changeAt n y v k = changeAt n y v l := by
    have hkl : k + (l - k) = l := by omega
    have loop : (n ^ (l - k)) ((n ^ k) v) = (n ^ k) v := by
      rw [← powShift, hkl, ← e]
    have hAdd := changeAdd n y v k (l - k)
    rw [hkl, closed _ _ loop, add_zero] at hAdd
    exact hAdd.symm
  rcases le_total i j with hij | hji
  · exact forward i j hij h
  · exact (forward j i hji h.symm).symm

private theorem repeatOrbit {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3)
    (test : orbitTest n y) (v : V) (j : ℕ) :
    (n ^ (cycleLength n v * j)) v = v ∧ changeAt n y v (cycleLength n v * j) = 0 := by
  have period : (n ^ cycleLength n v) v = v := Function.iterate_minimalPeriod
  induction j with
  | zero => simp [changeAt]
  | succ j ih =>
    rw [Nat.mul_succ, powShift, changeAdd, ih.1, ih.2, period, (test v).1, add_zero]
    exact ⟨rfl, rfl⟩

private theorem modOrbit {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3)
    (test : orbitTest n y) (v : V) (k : ℕ) :
    (n ^ k) v = (n ^ (k % cycleLength n v)) v ∧
      changeAt n y v k = changeAt n y v (k % cycleLength n v) := by
  have turns := repeatOrbit n y test v (k / cycleLength n v)
  constructor
  · conv_lhs => rw [← Nat.div_add_mod k (cycleLength n v)]
    rw [powShift, turns.1]
  · conv_lhs => rw [← Nat.div_add_mod k (cycleLength n v)]
    rw [changeAdd, turns.1, turns.2, zero_add]

theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  classical
  intro V _ n y
  change orbitTest n y → _
  intro test
  have closed (v : V) (k : ℕ) (h : (n ^ k) v = v) : changeAt n y v k = 0 := by
    have hper : Function.IsPeriodicPt n k v := h
    obtain ⟨j, rfl⟩ := hper.minimalPeriod_dvd
    exact (repeatOrbit n y test v j).2
  have locallyPermitted (v : V) :
      ∃ a : ZMod 3, ∀ k : ℕ, permits (y ((n ^ k) v)) (a + changeAt n y v k) := by
    obtain ⟨a, ha⟩ := (test v).2
    refine ⟨a, fun k => ?_⟩
    obtain ⟨sameVertex, sameChange⟩ := modOrbit n y test v k
    rw [sameVertex, sameChange]
    exact ha _ (Nat.mod_lt k (Function.minimalPeriod_pos_of_mem_periodicPts
      (n.injective.mem_periodicPts v)))
  -- The representative makes one phase choice serve the entire cycle.
  let orbit (v : V) : Quotient (Equiv.Perm.SameCycle.setoid n) := Quotient.mk _ v
  let base (v : V) : V := (orbit v).out
  have baseStep (v : V) : base (n v) = base v :=
    have eq : orbit (n v) = orbit v :=
      Quotient.sound (n.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl n v))
    congrArg Quotient.out eq
  have reached (v : V) : ∃ k : ℕ, (n ^ k) (base v) = v := by
    have same : n.SameCycle (base v) v :=
      Quotient.exact (Quotient.out_eq' (orbit v))
    exact same.exists_nat_pow_eq
  choose index hIndex using reached
  choose phase hPhase using locallyPermitted
  let a (v : V) : ZMod 3 := phase (base v) + changeAt n y (base v) (index v)
  refine ⟨a, fun v => ⟨?_, ?_⟩⟩
  · simpa only [a, hIndex, permits] using hPhase (base v) (index v)
  · have nextIndex : (n ^ (index v + 1)) (base v) = n v := by
      rw [powShift, hIndex, pow_one]
    have same : (n ^ index (n v)) (base v) = (n ^ (index v + 1)) (base v) := by
      rw [nextIndex, ← baseStep v, hIndex]
    have stepChange : changeAt n y (base v) (index v + 1) =
        changeAt n y (base v) (index v) + (1 - y v) := by
      simp only [changeAt, Finset.sum_range_succ, hIndex]
    simp only [a, baseStep, changeEq n y closed (base v) _ _ same, stepChange, add_assoc]

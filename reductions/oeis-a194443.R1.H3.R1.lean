import OMAReductions.R_oeis_a194443_R1

-- Credit: @thematthewdunlop-cpu
-- Source: https://lefttosolve.com/r/59279#reductions/oeis-a194443.R1.lean
-- Related global depth estimate proposed in upstream PR 263293.
-- This induction needs only the strict middle at the last pre-birth time.

namespace OMA.R_oeis_a194443_R1_H3_R1

open OMA.S_oeis_a194443

/-- Exclude deep fresh tips just before the end of each double block.
This is the final time slice of the remaining estimate for R1.H4. -/
def H1 : Prop :=
  ∀ h : ℕ, (∃ k : ℕ, h = 2^k) → 4 ≤ h →
  let n := 2*(2*h)-1
  ∀ p u : Point, (2*p.2-p.1 < 3*(h:ℤ) ∧ 2*p.1-p.2 < 3*(h:ℤ)) →
    ((p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1) ∧ neighbors (structureAt n) p = {u}) ∧
      neighbors (structureAt (n-1)) p = ∅ →
    3*(n:ℤ) ≤ 2*(p.1+p.2)+4

/-- Induction step for the last row. Any exception to the leading
line is deep inside the gap. This includes the two small scales. -/
def H2 : Prop :=
  ∀ h : ℕ, (∃ k : ℕ, h = 2^k) →
  (∀ p u : Point,
    ((p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1) ∧ neighbors (structureAt (2*h-1)) p = {u}) ∧
      neighbors (structureAt (2*h-1-1)) p = ∅ →
    p.1+p.2=3*(h:ℤ)-1) →
  let n := 2*(2*h)-1
  ∀ p u : Point,
    ((p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1) ∧ neighbors (structureAt n) p = {u}) ∧
      neighbors (structureAt (n-1)) p = ∅ →
    p.1+p.2 = 3*(↑(2*h:ℕ):ℤ)-1 ∨
      (4 ≤ h ∧ (2*p.2-p.1 < 3*(h:ℤ) ∧ 2*p.1-p.2 < 3*(h:ℤ)) ∧
        ¬3*(n:ℤ) ≤ 2*(p.1+p.2)+4)

/-- Six local transitions from a full leading row. At h = 4 the
conclusion stops after four transitions, before the sides meet. -/
def H3 : Prop :=
  ∀ h : ℕ, (∃ k : ℕ, h = 2^k) → 4 ≤ h →
  (∀ p u : Point,
    ((p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1) ∧ neighbors (structureAt (2*h-1)) p = {u}) ∧
      neighbors (structureAt (2*h-1-1)) p = ∅ →
    p.1+p.2=3*(h:ℤ)-1) →
  ∀ j : ℕ, 1 ≤ j → j ≤ 6 → (j ≤ 4 ∨ 8 ≤ h) →
    ((structureAt (2*h+j) \ structureAt (2*h+j-1)).filter (fun e : Edge =>
      ((e.1.1-h,e.1.2-2*(h:ℤ)),(e.2.1-h,e.2.2-2*(h:ℤ))) ∉ structureAt (2*h) ∧
      ((e.1.1-2*(h:ℤ),e.1.2-h),(e.2.1-2*(h:ℤ),e.2.2-h)) ∉ structureAt (2*h))).card =
      if j = 1 then 2 else if j = 4 then 4 else if 5 ≤ j then 8 else 0

lemma last_row (depth : H1) (advance : H2) (k : ℕ) :
    let h := (2:ℕ)^k
    ∀ p u : Point,
      ((p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1) ∧ neighbors (structureAt (2*h-1)) p = {u}) ∧
        neighbors (structureAt (2*h-1-1)) p = ∅ →
      p.1+p.2=3*(h:ℤ)-1 := by
  induction k with
  | zero =>
    intro h p u ht
    have ha := ht.1.1.1
    have hu : u ∈ neighbors (structureAt 1) p := by
      have he : neighbors (structureAt 1) p = {u} := ht.1.2
      rw [he]; simp
    simp [structureAt,seed,neighbors,mkEdge,ptLe,show ((0,0):Point)≠p from Ne.symm ha] at hu
    rw [← hu.1]
    norm_num [h]
  | succ k ih =>
    rw [pow_succ,mul_comm]
    intro h p u ht
    have hh : ∃ r : ℕ, 2^k=2^r := ⟨k,rfl⟩
    rcases advance _ hh ih p u ht with he|⟨hl,hp,hn⟩
    · exact he
    · exact (hn (depth _ hh hl p u hp ht)).elim

theorem main : H1 → H2 → H3 → OMA.R_oeis_a194443_R1.H3 := by
  intro depth advance births k j hk hj hm hr
  let h : ℕ := 2^(k-1)
  have hd : 2^k = 2*h := by
    calc
      (2:ℕ)^k = 2^((k-1)+1) := by rw [Nat.sub_add_cancel (by omega : 1≤k)]
      _ = 2*h := by rw [pow_succ,mul_comm]
  have hl : 4 ≤ h := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (by omega : 2 ≤ k-1)
  have hr' : j ≤ 4 ∨ 8 ≤ h := by
    rcases hr with hr|hr
    · exact .inl hr
    · exact .inr (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : 3≤k-1))
  have hd' : (2:ℤ)^k = 2*(h:ℤ) := by exact_mod_cast hd
  have hl' : (2:ℤ)^(k-1) = h := by simp [h]
  rw [hd,hd',hl']
  exact births h ⟨k-1,rfl⟩ hl (last_row depth advance (k-1)) j hj hm hr'

end OMA.R_oeis_a194443_R1_H3_R1

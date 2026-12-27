import OMAReductions.R_oeis_a194443_R1

-- Reduction oeis-a194443.R1.H4.R1 of step oeis-a194443.R1.H4
-- Credit: @thematthewdunlop-cpu
-- Source: https://lefttosolve.com/r/59279#reductions/oeis-a194443.R1.lean
-- Related global depth estimate proposed in upstream PR 263293, R2.H2.R1.H1.
-- We only need it strictly between the two translated wedges.

namespace OMA.R_oeis_a194443_R1_H4_R1

open OMA.S_oeis_a194443

/-- Depth bound in the middle. With M = 2h and n the time just before
the birth, each fresh middle tip is at most two units behind the leading
line. No condition is imposed on the tips inside the two copies. -/
def H1 : Prop :=
  ∀ h n : ℕ, (∃ k : ℕ, h = 2^k) → 4 ≤ h → 4*h ≤ n+7 → n < 4*h →
  ∀ p u : Point, (2*p.2-p.1 < 3*(h:ℤ) ∧ 2*p.1-p.2 < 3*(h:ℤ)) →
    ((p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1) ∧ neighbors (structureAt n) p = {u}) ∧
      neighbors (structureAt (n-1)) p = ∅ →
    3*(n:ℤ) ≤ 2*(p.1+p.2)+4

/-- Localization for the whole block after its first birth. Any new
edge missed by both copies was offered by a fresh middle tip. -/
def H2 : Prop :=
  ∀ h n : ℕ, (∃ k : ℕ, h = 2^k) → 2*h < n → n < 4*h →
  ∀ e : Edge, e ∈ structureAt (n+1) ∧ e ∉ structureAt n ∧
    ((e.1.1-h,e.1.2-2*(h:ℤ)),(e.2.1-h,e.2.2-2*(h:ℤ))) ∉ structureAt (2*h) ∧
    ((e.1.1-2*(h:ℤ),e.1.2-h),(e.2.1-2*(h:ℤ),e.2.2-h)) ∉ structureAt (2*h) →
  ∃ p q u : Point, e = mkEdge p q ∧
    (2*p.2-p.1 < 3*(h:ℤ) ∧ 2*p.1-p.2 < 3*(h:ℤ)) ∧
    (((p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1) ∧ neighbors (structureAt n) p = {u}) ∧
      neighbors (structureAt (n-1)) p = ∅) ∧
    ∃ d ∈ branchDirs (p.1-u.1,p.2-u.2), q = (p.1+d.1,p.2+d.2)

/-- Independent census restricted to the leading two layers. Edges
without a qualifying parent are left out of A. The four counted
edges form the boundary of a unit square. -/
def H3 : Prop :=
  ∀ h n : ℕ, (∃ k : ℕ, h = 2^k) → 4 ≤ h → 4*h ≤ n+7 → n < 4*h →
  ∀ A : Finset Edge, (∀ e, e ∈ A ↔
    (e ∈ structureAt (n+1) ∧ e ∉ structureAt n ∧
      ((e.1.1-h,e.1.2-2*(h:ℤ)),(e.2.1-h,e.2.2-2*(h:ℤ))) ∉ structureAt (2*h) ∧
      ((e.1.1-2*(h:ℤ),e.1.2-h),(e.2.1-2*(h:ℤ),e.2.2-h)) ∉ structureAt (2*h)) ∧
    ∃ p q u : Point, e = mkEdge p q ∧
      (2*p.2-p.1 < 3*(h:ℤ) ∧ 2*p.1-p.2 < 3*(h:ℤ)) ∧
      (((p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1) ∧ neighbors (structureAt n) p = {u}) ∧
        neighbors (structureAt (n-1)) p = ∅) ∧
      (∃ d ∈ branchDirs (p.1-u.1,p.2-u.2), q = (p.1+d.1,p.2+d.2)) ∧
      3*(n:ℤ) ≤ 2*(p.1+p.2)+4) →
    A.card = if n+5 = 4*h then 4 else 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a194443_R1.H4 := by
  intro depth locate count k i hk hi
  let h : ℕ := 2^(k-1)
  let n := 4*h-i-1
  have hd : 2^k = 2*h := by
    calc
      (2:ℕ)^k = 2^((k-1)+1) := by rw [Nat.sub_add_cancel (by omega : 1≤k)]
      _ = 2*h := by rw [pow_succ,mul_comm]
  have hl : 4 ≤ h := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (by omega : 2 ≤ k-1)
  have hh : ∃ r : ℕ, h=2^r := ⟨k-1,rfl⟩
  have hn : 4*h ≤ n+7 := by unfold n; omega
  have hn' : n < 4*h := by unfold n; omega
  have hx : 2^k+(2^k-i) = n+1 := by unfold n; omega
  have hd' : (2:ℤ)^k = 2*(h:ℤ) := by exact_mod_cast hd
  have hl' : (2:ℤ)^(k-1) = h := by simp [h]
  rw [hx, Nat.add_sub_cancel, hd, hd', hl',
    show (if i=4 then (4:ℕ) else 0) = (if n+5=4*h then 4 else 0) by split_ifs <;> omega]
  apply count h n hh hl hn hn'
  intro e
  rw [Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨he,ho⟩,hm⟩
    obtain ⟨p,q,u,hpq,hp,ht,hd⟩ :=
      locate h n hh (by omega) hn' e ⟨he,ho,hm⟩
    exact ⟨⟨he,ho,hm⟩,p,q,u,hpq,hp,ht,hd,depth h n hh hl hn hn' p u hp ht⟩
  · rintro ⟨⟨he,ho,hm⟩,_⟩
    exact ⟨⟨he,ho⟩,hm⟩

end OMA.R_oeis_a194443_R1_H4_R1

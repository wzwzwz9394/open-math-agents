import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2

-- Credit: @emirhanbakir
-- Credit: @JasonZhu314
-- Check each D separately to limit the kernel's working set.
-- Once the two quotients are integral and both discriminants are
-- squares, the smaller component is always below six in this range.
private def checkTuple (D k q p : Nat) : Bool :=
  let A := 2*D
  let c := A^2-p*q*k^2
  let u := p*(A+k*q)
  let v := q*(A+k*p)
  let X := u/c
  let Y := v/c
  let s := D*X
  let t := D*Y
  let n := 2*D*k*X*Y-1
  let R := (s^2-n).sqrt
  let T := (t^2-n).sqrt
  decide (q < p → 0 < c → v % c = 0 → u % c = 0 →
    T^2+n = t^2 → R^2+n = s^2 → s-R < 6)

private def checkRow (D k q : Nat) : Bool :=
  if k%2 = 1 ∧ 2 ≤ q ∧ k*q < 2*D then
    (List.range ((2*D)^2/(q*k^2)+1)).all (checkTuple D k q)
  else true

private def checkD (D : Nat) : Bool :=
  (List.range D).all fun k =>
    (List.range (2*D)).all (checkRow D k)

set_option maxHeartbeats 6000000 in
private theorem checked (D : Nat) (hle : D ≤ 32) : checkD D = true := by
  interval_cases D <;> decide +kernel

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro D k p q _ hD hk hq hp hkq hdet bad
  have hkpos : 0 < k := by omega
  have hkD : k < D := by
    have := Nat.mul_le_mul_left k hq
    omega
  have hqD : q < 2*D := Nat.lt_of_le_of_lt
    (Nat.le_mul_of_pos_left q hkpos) hkq
  have hpos : 0 < q*k^2 := Nat.mul_pos (by omega) (Nat.pow_pos hkpos)
  have hbound : p ≤ (2*D)^2/(q*k^2) :=
    (Nat.le_div_iff_mul_le hpos).mpr (by rw [← Nat.mul_assoc]; exact Nat.le_of_lt hdet)
  have hd := checked D hD
  unfold checkD at hd
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp hd k
    (List.mem_range.mpr hkD)) q (List.mem_range.mpr hqD)
  rw [checkRow, if_pos ⟨hk,hq,hkq⟩] at hrow
  have h := List.all_eq_true.mp hrow p (List.mem_range.mpr (Nat.lt_succ_of_le hbound))
  unfold checkTuple at h
  obtain ⟨hc,hu,hv,_,hr,ht,hg,ha,_⟩ := bad
  have hsmall := (of_decide_eq_true h) hp hc hv hu ht hr
  omega

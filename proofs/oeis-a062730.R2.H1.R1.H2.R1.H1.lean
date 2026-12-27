import OMAReductions.R_oeis_a062730_R2_H1_R1_H2_R1

-- Step oeis-a062730.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a062730.R2.H1.R1.H2.R1
-- Credit: @meat-daemon-404
-- H1 := ∀ r i d : ℕ, r ≤ 300 → 24 ≤ r → 7 ≤ d → Odd d → 2*(i+2*d) ≤ r →     d*(r-(i+d)-(i+2*d)) < i+2*d →     2*r.choose (i+d) = r.choose i + r.choose (i+2*d) →     IsSquare (r+2) ∨ IsSquare (r+4)

-- Count the places from the last index to the centre in half-steps.
-- If t = r - 2*(i + 2*d), the product in the hypothesis is d*(d+t).
namespace PascalOddGap

-- Evaluate only the three entries of a row that are needed.
private def binom (r k : ℕ) : ℕ :=
  r.factorial / (k.factorial * (r-k).factorial)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem check :
    ∀ d ∈ [7, 9, 11], ∀ t ∈ List.range 15, ∀ i ∈ List.range 151,
      d * (d+t) < i+2*d → 2*(i+2*d)+t ≤ 300 →
      let r := 2*(i+2*d)+t
      2 * binom r (i+d) ≠ binom r i + binom r (i+2*d) := by
  decide +kernel

theorem exclude (r i d : ℕ) (hr : r ≤ 300) (hd : 7 ≤ d) (ho : Odd d)
    (hc : 2*(i+2*d) ≤ r) (hb : d*(r-(i+d)-(i+2*d)) < i+2*d) :
    2 * r.choose (i+d) ≠ r.choose i + r.choose (i+2*d) := by
  let t := r - 2*(i+2*d)
  have er : 2*(i+2*d)+t = r := by omega
  have eg : r-(i+d)-(i+2*d) = d+t := by omega
  rw [eg] at hb
  have hmax : d ≤ 12 := by
    by_contra h
    have := Nat.mul_le_mul (show 13 ≤ d by omega) (show 13 ≤ d+t by omega)
    omega
  have ht : t < 15 := by
    have := Nat.mul_le_mul_right (d+t) hd
    omega
  have hlist : d ∈ [7,9,11] := by
    obtain ⟨u, hu⟩ := ho
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have h := check d hlist t (List.mem_range.mpr ht) i (List.mem_range.mpr (by omega))
    hb (by omega)
  dsimp only at h
  rw [er] at h
  rw [Nat.choose_eq_factorial_div_factorial (show i+d ≤ r by omega),
    Nat.choose_eq_factorial_div_factorial (show i ≤ r by omega),
    Nat.choose_eq_factorial_div_factorial (show i+2*d ≤ r by omega)]
  exact h

end PascalOddGap

theorem OMA.solution : OMA.R_oeis_a062730_R2_H1_R1_H2_R1.H1 := by
  intro r i d hr _ hd ho hc hb he
  exact (PascalOddGap.exclude r i d hr hd ho hc hb he).elim

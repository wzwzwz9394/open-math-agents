import OMAStatements.S_perrin_padovan_perfect_powers

-- Credit: @micmor624

/-!
Any square Perrin number at an even index would yield a zero of the reversed
sequence, up to finitely many small cases. A dyadic lifting argument rules
out such zeros. This works for unbounded bases.
-/

namespace OMA.R_perrin_padovan_perfect_powers_R1

open OMA.S_perrin_padovan_perfect_powers

def H1 : Prop :=
  ∀ n y : ℕ, 2 ≤ y → perrin (2*n+1) ≠ y^2

def H2 : Prop :=
  ∀ n y p : ℕ, 2 ≤ y → p.Prime → 2 < p → perrin n ≠ y^p

def H3 : Prop :=
  ∀ n y : ℕ, 2 ≤ y → padovan n = y^2 → n = 6 ∨ n = 9 ∨ n = 11 ∨ n = 15

def H4 : Prop :=
  ∀ n y p : ℕ, 2 ≤ y → p.Prime → 2 < p → padovan n ≠ y^p

/-- The shift by 28 acts by I+8B on every reverse recurrence. -/
theorem startShift (f : ℕ → ℤ) (hf : ∀ n, f (n+3) = f n - f (n+2)) :
    ∃ g : ℕ → ℤ, (∀ n, g (n+3) = g n - g (n+2)) ∧
    (∀ n, f (n+28) = f n + 4*2*g n) ∧
    (f 0 = 0 → f 1 = 3 → f 2 = -1 → ∃ z : ℤ, g 0 = 1+2*z) := by
  have mid : ∀ n, f (n+14) = -3*f n + 4*f (n+1) := by
    intro n
    have h0 : f (n+3) = f n - f (n+2) := hf n
    have h1 : f (n+4) = f (n+1) - f (n+3) := hf (n+1)
    have h2 : f (n+5) = f (n+2) - f (n+4) := hf (n+2)
    have h3 : f (n+6) = f (n+3) - f (n+5) := hf (n+3)
    have h4 : f (n+7) = f (n+4) - f (n+6) := hf (n+4)
    have h5 : f (n+8) = f (n+5) - f (n+7) := hf (n+5)
    have h6 : f (n+9) = f (n+6) - f (n+8) := hf (n+6)
    have h7 : f (n+10) = f (n+7) - f (n+9) := hf (n+7)
    have h8 : f (n+11) = f (n+8) - f (n+10) := hf (n+8)
    have h9 : f (n+12) = f (n+9) - f (n+11) := hf (n+9)
    have h10 : f (n+13) = f (n+10) - f (n+12) := hf (n+10)
    have h11 : f (n+14) = f (n+11) - f (n+13) := hf (n+11)
    omega
  refine ⟨fun n => f n - 3*f (n+1) + 2*f (n+2), ?_, ?_, ?_⟩
  · intro n
    have a := hf n
    have b := hf (n+1)
    have c := hf (n+2)
    dsimp
    norm_num [Nat.add_assoc] at *
    omega
  · intro n
    have a := mid n
    have b := mid (n+1)
    have c := mid (n+14)
    dsimp
    norm_num [Nat.add_assoc] at *
    omega
  · intro a b c
    exact ⟨-6, by dsimp; omega⟩

/-- Doubling the shift doubles the scale and retains the leading odd bit. -/
theorem twiceShift (s : ℕ) (m : ℤ)
    (h : ∀ f : ℕ → ℤ, (∀ n, f (n+3) = f n - f (n+2)) →
      ∃ g : ℕ → ℤ, (∀ n, g (n+3) = g n - g (n+2)) ∧
        (∀ n, f (n+s) = f n + 4*m*g n) ∧
        (f 0 = 0 → f 1 = 3 → f 2 = -1 → ∃ z : ℤ, g 0 = 1+2*z)) :
    ∀ f : ℕ → ℤ, (∀ n, f (n+3) = f n - f (n+2)) →
      ∃ g : ℕ → ℤ, (∀ n, g (n+3) = g n - g (n+2)) ∧
        (∀ n, f (n+(2*s)) = f n + 4*(2*m)*g n) ∧
        (f 0 = 0 → f 1 = 3 → f 2 = -1 → ∃ z : ℤ, g 0 = 1+2*z) := by
  intro f hf
  obtain ⟨g,hg,sg,og⟩ := h f hf
  obtain ⟨v,hv,sv,_⟩ := h g hg
  refine ⟨fun n => g n + 2*m*v n, ?_, ?_, ?_⟩
  · intro n
    dsimp
    rw [hg n, hv n]
    ring
  · intro n
    dsimp
    rw [show n + 2*s = n+s+s by omega, sg (n+s), sg n, sv n]
    ring
  · intro h0 h1 h2
    obtain ⟨z,hz⟩ := og h0 h1 h2
    exact ⟨z+m*v 0, by dsimp; rw [hz]; ring⟩

theorem atMultiple (s k r : ℕ) (m : ℤ)
    (f g : ℕ → ℤ) (shift : ∀ n, f (n+s) = f n + 4*m*g n) :
    ∃ z : ℤ, f (r+s*k) = f r + 4*m*z := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+g (r+s*k), ?_⟩
    rw [Nat.mul_succ, ← Nat.add_assoc, shift, hz]
    ring

set_option maxHeartbeats 1500000 in
theorem zeroResidue (f : ℕ → ℤ) (hf : ∀ n, f (n+3) = f n - f (n+2))
    (v0 : f 0 = 0) (v1 : f 1 = 3) (v2 : f 2 = -1)
    (r : ℕ) (hr : r < 28) (z : ℤ) (hz : f r + 8*z = 0) : r = 0 := by
  have v3 : f 3 = 1 := by have h : f 3 = f 0 - f 2 := hf 0; omega
  have v4 : f 4 = 2 := by have h : f 4 = f 1 - f 3 := hf 1; omega
  have v5 : f 5 = -3 := by have h : f 5 = f 2 - f 4 := hf 2; omega
  have v6 : f 6 = 4 := by have h : f 6 = f 3 - f 5 := hf 3; omega
  have v7 : f 7 = -2 := by have h : f 7 = f 4 - f 6 := hf 4; omega
  have v8 : f 8 = -1 := by have h : f 8 = f 5 - f 7 := hf 5; omega
  have v9 : f 9 = 5 := by have h : f 9 = f 6 - f 8 := hf 6; omega
  have v10 : f 10 = -7 := by have h : f 10 = f 7 - f 9 := hf 7; omega
  have v11 : f 11 = 6 := by have h : f 11 = f 8 - f 10 := hf 8; omega
  have v12 : f 12 = -1 := by have h : f 12 = f 9 - f 11 := hf 9; omega
  have v13 : f 13 = -6 := by have h : f 13 = f 10 - f 12 := hf 10; omega
  have v14 : f 14 = 12 := by have h : f 14 = f 11 - f 13 := hf 11; omega
  have v15 : f 15 = -13 := by have h : f 15 = f 12 - f 14 := hf 12; omega
  have v16 : f 16 = 7 := by have h : f 16 = f 13 - f 15 := hf 13; omega
  have v17 : f 17 = 5 := by have h : f 17 = f 14 - f 16 := hf 14; omega
  have v18 : f 18 = -18 := by have h : f 18 = f 15 - f 17 := hf 15; omega
  have v19 : f 19 = 25 := by have h : f 19 = f 16 - f 18 := hf 16; omega
  have v20 : f 20 = -20 := by have h : f 20 = f 17 - f 19 := hf 17; omega
  have v21 : f 21 = 2 := by have h : f 21 = f 18 - f 20 := hf 18; omega
  have v22 : f 22 = 23 := by have h : f 22 = f 19 - f 21 := hf 19; omega
  have v23 : f 23 = -43 := by have h : f 23 = f 20 - f 22 := hf 20; omega
  have v24 : f 24 = 45 := by have h : f 24 = f 21 - f 23 := hf 21; omega
  have v25 : f 25 = -22 := by have h : f 25 = f 22 - f 24 := hf 22; omega
  have v26 : f 26 = -21 := by have h : f 26 = f 23 - f 25 := hf 23; omega
  have v27 : f 27 = 66 := by have h : f 27 = f 24 - f 26 := hf 24; omega
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Lifting a zero at a multiple of s produces one at a multiple of 2s. -/
theorem descend (f : ℕ → ℤ) (hf : ∀ n, f (n+3) = f n - f (n+2))
    (v0 : f 0 = 0) (v1 : f 1 = 3) (v2 : f 2 = -1)
    (k s : ℕ) (m : ℤ) (hm : 0 < m) (hz : f (s*k) = 0)
    (h : ∀ F : ℕ → ℤ, (∀ n, F (n+3) = F n - F (n+2)) →
      ∃ g : ℕ → ℤ, (∀ n, g (n+3) = g n - g (n+2)) ∧
        (∀ n, F (n+s) = F n + 4*m*g n) ∧
        (F 0 = 0 → F 1 = 3 → F 2 = -1 → ∃ z : ℤ, g 0 = 1+2*z)) : k = 0 := by
  induction k using Nat.strong_induction_on generalizing s m with
  | h k ih =>
    by_cases hk : k = 0
    · exact hk
    obtain ⟨g,hg,sg,og⟩ := h f hf
    obtain ⟨v,_,sv,_⟩ := h g hg
    obtain ⟨z,hz'⟩ := og v0 v1 v2
    have val : ∀ j : ℕ, ∃ a : ℤ, f (s*j) = 4*m*(j+2*a) := by
      intro j
      induction j with
      | zero => exact ⟨0, by simp [v0]⟩
      | succ j hj =>
        obtain ⟨a,ha⟩ := hj
        obtain ⟨b,hb⟩ := atMultiple s j 0 m g v sv
        rw [Nat.zero_add, hz'] at hb
        refine ⟨a+z+2*m*b, ?_⟩
        rw [Nat.mul_succ, sg, ha, hb, Nat.cast_succ]
        ring
    obtain ⟨a,ha⟩ := val k
    have even : (k : ℤ) + 2*a = 0 :=
      (mul_eq_zero.mp (ha.symm.trans hz)).resolve_left (by positivity)
    have de : k = 2*(k/2) := by omega
    have hn : f (2*s * (k/2)) = 0 := by
      rw [show 2*s*(k/2) = s*k by rw [mul_comm 2 s, mul_assoc, ← de]]
      exact hz
    have := ih (k/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide)) (2*s) (2*m) (by positivity) hn (twiceShift s m h)
    omega

theorem onlyZero (f : ℕ → ℤ) (hf : ∀ n, f (n+3) = f n - f (n+2))
    (v0 : f 0 = 0) (v1 : f 1 = 3) (v2 : f 2 = -1)
    (n : ℕ) (hz : f n = 0) : n = 0 := by
  obtain ⟨g,_,sg,_⟩ := startShift f hf
  obtain ⟨z,he⟩ := atMultiple 28 (n/28) (n%28) 2 f g sg
  rw [Nat.mod_add_div, hz] at he
  have hr := zeroResidue f hf v0 v1 v2 (n%28) (by omega) z (by omega)
  have hm : 28 * (n/28) = n := by omega
  have := descend f hf v0 v1 v2 (n/28) 28 2 (by decide) (hm.symm ▸ hz) startShift
  omega

/-- Construct the negative-index extension R(1-n) by a three-coordinate recursion. -/
theorem reverseExists : ∃ f : ℕ → ℤ, (∀ n, f (n+3) = f n - f (n+2)) ∧
    f 0 = 0 ∧ f 1 = 3 ∧ f 2 = -1 := by
  let v : ℕ → ℤ × ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ × ℤ) (0, 3, -1)
    (fun _ t => (t.2.1, t.2.2, t.1 - t.2.2))
  exact ⟨fun n => (v n).1, fun n => rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
/-- Three quadratic forms for the consecutive terms starting at 2n.
The factor 23 clears the discriminant denominator. -/
theorem quadratic (r : ℕ → ℤ) (hr : ∀ n, r (n+3) = r (n+1) + r n)
    (r0 : r 0 = 3) (r1 : r 1 = 0) (r2 : r 2 = 2) (n : ℕ) :
    let x := r n
    let y := r (n+1)
    let z := r (n+2)
    23*r (2*n) = 5*x^2 - 2*y^2 - 6*z^2 - 12*x*y + 18*y*z + 8*z*x ∧
    23*r (2*n+1) = 4*x^2 + 3*y^2 + 9*z^2 + 18*x*y - 4*y*z - 12*z*x ∧
    23*r (2*n+2) = -6*x^2 + 7*y^2 - 2*z^2 - 4*x*y + 6*y*z + 18*z*x := by
  induction n with
  | zero => norm_num [r0,r1,r2]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    dsimp only
    rw [show 2 * (n+1) = 2*n+2 by omega]
    change 23*r (2*n+2) = 5*r (n+1)^2 - 2*r (n+2)^2 - 6*r (n+3)^2 -
      12*r (n+1)*r (n+2) + 18*r (n+2)*r (n+3) + 8*r (n+3)*r (n+1) ∧ _
    norm_num [Nat.add_assoc]
    rw [hr n, hr (2*n)]
    have e : r (2*n+4) = r (2*n+2) + r (2*n+1) := hr (2*n+1)
    rw [e]
    exact ⟨by linarith only [c], by linarith only [a,b], by linarith only [b,c]⟩

set_option maxHeartbeats 1100000 in
/-- The defect in doubling an index is twice the reversed term. -/
theorem doubling (r : ℕ → ℤ) (hr : ∀ n, r (n+3) = r (n+1) + r n)
    (r0 : r 0 = 3) (r1 : r 1 = 0) (r2 : r 2 = 2)
    (f : ℕ → ℤ) (hf : ∀ n, f (n+3) = f n - f (n+2))
    (v0 : f 0 = 0) (v1 : f 1 = 3) (v2 : f 2 = -1) (n : ℕ) :
    r n ^ 2 - r (2*n) = 2*f (n+1) := by
  have id : ∀ m, let x := r m; let y := r (m+1); let z := r (m+2)
    23*f (m+1) = 9*x^2 + y^2 + 3*z^2 + 6*x*y - 9*y*z - 4*z*x := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have r3 : r 3 = 3 := by rw [hr 0, r1, r0]; decide
      have r4 : r 4 = 2 := by rw [hr 1, r2, r1]; decide
      have f3 : f 3 = 1 := by rw [hf 0, v0, v2]; decide
      match m with
      | 0 => norm_num [v1,r0,r1,r2]
      | 1 => norm_num [v2,r1,r2,r3]
      | 2 => norm_num [f3,r2,r3,r4]
      | m+3 =>
        have h1 := ih m (by omega)
        have h2 := ih (m+2) (by omega)
        have a3 := hr m
        have a4 := hr (m+1)
        have a5 := hr (m+2)
        have d := hf (m+1)
        norm_num [Nat.add_assoc] at h1 h2 a4 a5 d ⊢
        rw [d, a5, a4, a3]
        rw [a4, a3] at h2
        linarith only [h1,h2]
  have hx := id n
  have hy := (quadratic r hr r0 r1 r2 n).1
  dsimp only at hx hy
  linarith only [hx,hy]

set_option maxHeartbeats 600000 in
/-- A short real bound from f(t+5) = f(t)-f(t+1), with no root estimates needed. -/
theorem smallDefect (r : ℕ → ℤ) (hr : ∀ n, r (n+3) = r (n+1) + r n)
    (r0 : r 0 = 3) (r1 : r 1 = 0) (r2 : r 2 = 2) (nn : ∀ n, 0 ≤ r n)
    (f : ℕ → ℤ) (hf : ∀ n, f (n+3) = f n - f (n+2))
    (v0 : f 0 = 0) (v1 : f 1 = 3) (v2 : f 2 = -1) (n : ℕ) (hn : 10 ≤ n) :
    -r n < 2*f (n+1) ∧ 2*f (n+1) < r n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 15
    · have cases : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
      have a0 : r 3 = r 1 + r 0 := hr 0
      have a1 : r 4 = r 2 + r 1 := hr 1
      have a2 : r 5 = r 3 + r 2 := hr 2
      have a3 : r 6 = r 4 + r 3 := hr 3
      have a4 : r 7 = r 5 + r 4 := hr 4
      have a5 : r 8 = r 6 + r 5 := hr 5
      have a6 : r 9 = r 7 + r 6 := hr 6
      have a7 : r 10 = r 8 + r 7 := hr 7
      have a8 : r 11 = r 9 + r 8 := hr 8
      have a9 : r 12 = r 10 + r 9 := hr 9
      have a10 : r 13 = r 11 + r 10 := hr 10
      have a11 : r 14 = r 12 + r 11 := hr 11
      have b0 : f 3 = f 0 - f 2 := hf 0
      have b1 : f 4 = f 1 - f 3 := hf 1
      have b2 : f 5 = f 2 - f 4 := hf 2
      have b3 : f 6 = f 3 - f 5 := hf 3
      have b4 : f 7 = f 4 - f 6 := hf 4
      have b5 : f 8 = f 5 - f 7 := hf 5
      have b6 : f 9 = f 6 - f 8 := hf 6
      have b7 : f 10 = f 7 - f 9 := hf 7
      have b8 : f 11 = f 8 - f 10 := hf 8
      have b9 : f 12 = f 9 - f 11 := hf 9
      have b10 : f 13 = f 10 - f 12 := hf 10
      have b11 : f 14 = f 11 - f 13 := hf 11
      have b12 : f 15 = f 12 - f 14 := hf 12
      rcases cases with rfl|rfl|rfl|rfl|rfl <;> norm_num <;> omega
    obtain ⟨a,rfl⟩ : ∃ a, n = a+5 := ⟨n-5, by omega⟩
    have i0 := ih a (by omega) (by omega)
    have i1 := ih (a+1) (by omega) (by omega)
    have a3 := hr a
    have a5 := hr (a+2)
    have b4 := hf (a+1)
    have b5 := hf (a+2)
    have b6 := hf (a+3)
    have p := nn (a+2)
    norm_num [Nat.add_assoc] at i1 a5 b4 b5 b6 ⊢
    omega

set_option maxHeartbeats 1000000 in
theorem smallNoSquare (n y : ℕ) (hn : n < 10) : perrin (2*n) ≠ y^2 := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  have h : ∃ d : ℕ, d^2 < perrin (2*n) ∧ perrin (2*n) < (d+1)^2 := by
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨9, by decide⟩
    · exact ⟨12, by decide⟩
  obtain ⟨d,lo,hi⟩ := h
  intro e
  rw [e] at lo hi
  rcases Nat.lt_or_ge d y with l|l
  · exact (not_le_of_gt hi) (Nat.pow_le_pow_left l 2)
  · exact (not_le_of_gt lo) (Nat.pow_le_pow_left l 2)

/-- All bases, no upper bound on the index. -/
theorem noEvenIndexSquare (n y : ℕ) : perrin (2*n) ≠ y ^ 2 := by
  by_cases h : n < 10
  · exact smallNoSquare n y h
  obtain ⟨f,hf,f0,f1,f2⟩ := reverseExists
  let r := fun j => (perrin j : ℤ)
  have hr : ∀ m, r (m+3) = r (m+1) + r m := by
    intro m
    simp only [r,perrin, Nat.cast_add]
  have r0 : r 0 = 3 := by decide
  have r1 : r 1 = 0 := by decide
  have r2 : r 2 = 2 := by decide
  have nn : ∀ m, 0 ≤ r m := fun m => Int.natCast_nonneg _
  obtain ⟨lo,hi⟩ := smallDefect r hr r0 r1 r2 nn f hf f0 f1 f2 n (by omega)
  have de := doubling r hr r0 r1 r2 f hf f0 f1 f2 n
  intro e
  have ey : r (2*n) = (y : ℤ)^2 := by simp only [r,e,Nat.cast_pow]
  rw [ey] at de
  have eq : r n = y := by
    rcases lt_trichotomy (r n) (y : ℤ) with l|l|l
    · have l' : r n + 1 ≤ (y : ℤ) := by omega
      nlinarith [nn n]
    · exact l
    · have l' : (y : ℤ) + 1 ≤ r n := by omega
      nlinarith [Int.natCast_nonneg y]
  rw [eq] at de
  have := onlyZero f hf f0 f1 f2 (n+1) (by omega)
  omega

/-- Taking a prime divisor of the exponent preserves the lower bound on the base. -/
theorem primePower (y k : ℕ) (hy : 2 ≤ y) (hk : 2 ≤ k) :
    ∃ z p : ℕ, 2 ≤ z ∧ p.Prime ∧ y^k = z^p := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  obtain ⟨a,rfl⟩ := d
  have ha : 1 ≤ a := by
    by_contra! h
    have : a = 0 := by omega
    simp [this] at hk
  exact ⟨y^a,p,hy.trans (by simpa using (Nat.pow_le_pow_right (show 0 < y by omega) ha)),hp,
    by rw [mul_comm p a,pow_mul]⟩

set_option maxHeartbeats 1000000 in
theorem classify (y k : ℕ) (hy : 2 ≤ y) (hk : 2 ≤ k) (hv : y^k ≤ 49) :
    (y^k = 4 → y = 2 ∧ k = 2) ∧
    (y^k = 9 → y = 3 ∧ k = 2) ∧
    (y^k = 16 → (y = 2 ∧ k = 4) ∨ (y = 4 ∧ k = 2)) ∧
    (y^k = 49 → y = 7 ∧ k = 2) := by
  have byy : y < 8 := by
    by_contra! h
    have b := (Nat.pow_le_pow_left h 2).trans
      ((Nat.pow_le_pow_right (show 0 < y by omega) hk).trans hv)
    exact (by decide : ¬ (8:ℕ)^2 ≤ 49) b
  have bkk : k < 6 := by
    by_contra! h
    have b := (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) h).trans
      ((Nat.pow_le_pow_left hy k).trans hv)
    exact (by decide : ¬ (2:ℕ)^6 ≤ 49) b
  have test : ∀ a : Fin 8, ∀ b : Fin 6, 2 ≤ a.val → 2 ≤ b.val →
      (a.val^b.val = 4 → a.val = 2 ∧ b.val = 2) ∧
      (a.val^b.val = 9 → a.val = 3 ∧ b.val = 2) ∧
      (a.val^b.val = 16 → (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2)) ∧
      (a.val^b.val = 49 → a.val = 7 ∧ b.val = 2) := by decide
  exact test ⟨y,byy⟩ ⟨k,bkk⟩ hy hk

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_perrin_padovan_perfect_powers.main := by
  intro h1 h2 h3 h4
  constructor
  · intro n y k hy hk e
    obtain ⟨z,p,hz,hp,r⟩ := primePower y k hy hk
    rw [r] at e
    rcases hp.two_le.eq_or_lt with ep|lp
    · subst p
      by_cases hn : n % 2 = 0
      · rw [show n = 2*(n/2) by omega] at e
        exact noEvenIndexSquare (n/2) z e
      · rw [show n = 2*(n/2)+1 by omega] at e
        exact h1 (n/2) z hz e
    · exact h2 n z p hz hp lp e
  · intro n y k hy hk
    constructor
    · intro e
      obtain ⟨z,p,hz,hp,r⟩ := primePower y k hy hk
      have ez := e.trans r
      rcases hp.two_le.eq_or_lt with ep|lp
      · subst p
        rcases h3 n z hz ez with rfl|rfl|rfl|rfl
        · have q : y^k = 4 := e.symm.trans (by decide)
          obtain ⟨rfl,rfl⟩ := (classify y k hy hk (by omega)).1 q
          decide
        · have q : y^k = 9 := e.symm.trans (by decide)
          obtain ⟨rfl,rfl⟩ := (classify y k hy hk (by omega)).2.1 q
          decide
        · have q : y^k = 16 := e.symm.trans (by decide)
          rcases (classify y k hy hk (by omega)).2.2.1 q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
        · have q : y^k = 49 := e.symm.trans (by decide)
          obtain ⟨rfl,rfl⟩ := (classify y k hy hk (by omega)).2.2.2 q
          decide
      · exact (h4 n z p hz hp lp ez).elim
    · intro h
      simp only [Finset.mem_insert,Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

end OMA.R_perrin_padovan_perfect_powers_R1

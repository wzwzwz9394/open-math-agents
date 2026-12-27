import OMAReductions.R_mo_207565_R2_H2_R1

-- Reduction mo-207565.R2.H2.R1.H2.R1 of step mo-207565.R2.H2.R1.H2
-- Credit: @V16-git

/-!
# Testing two full differences at a time

Use the two full differences at k+1 and k+2. Their signed and unsigned
combinations are proportional to the slope and the sum of the two
successive alternating binomial means of prime gaps. The target uses three
truncated differences. We pay for truncation and the error reserves with
the factor 3 in T. Overlapping pairs supply a strict surplus.

At a change of sign of the alternating profile test the slope. Within a
run of one sign test the level only at a local minimum of G (including
the initial boundary). The normalization G ≥ -1/(k-1) prevents a negative
minimum from escaping to infinity. Neither hypothesis involves central
sums or presupposes a sign pattern.
-/
namespace OMA.R_mo_207565_R2_H2_R1_H2_R1

open Finset Filter OMA.S_mo_207565

/-- Transversality when the alternating profile crosses zero. -/
def H1 : Prop :=
  let E := fun n : ℕ =>
    ((n+1 : ℕ) : ℤ) * ((n.choose (n/4) : ℤ) * (Nat.nth Nat.Prime n : ℤ))
  let T := fun k : ℕ => (2:ℤ)^(k+2) + 3*((k:ℤ)-1)*(2*E (k+1)+E (k+2))
  ∀ k : ℕ, 100 < k → 0 ≤ d (k+1)*d (k+2) →
    T k ≤ ((k:ℤ)-1)*|2*d (k+1)+d (k+2)|

/-- A level estimate at troughs on edges of constant sign. -/
def H2 : Prop :=
  let E := fun n : ℕ =>
    ((n+1 : ℕ) : ℤ) * ((n.choose (n/4) : ℤ) * (Nat.nth Nat.Prime n : ℤ))
  let T := fun k : ℕ => (2:ℤ)^(k+2) + 3*((k:ℤ)-1)*(2*E (k+1)+E (k+2))
  let G := fun k : ℕ =>
    ((2*|d (k+1)|+|d (k+2)| : ℤ) : ℝ)/(T k:ℝ) - 1/((k:ℝ)-1)
  ∀ k : ℕ, 100 < k → d (k+1)*d (k+2) < 0 →
    (k = 101 ∨ (G k < G (k-1) ∧ G k ≤ G (k+1))) →
    T k ≤ ((k:ℤ)-1)*|2*d (k+1)-d (k+2)|

lemma troughs (g : ℕ → ℝ) (floorBound : ∀ k : ℕ, 100 < k → -1/((k:ℝ)-1) ≤ g k)
    (test : ∀ k, 100 < k → (k = 101 ∨ (g k < g (k-1) ∧ g k ≤ g (k+1))) → 0 ≤ g k) :
    ∀ k, 100 < k → 0 ≤ g k := by
  have down (k : ℕ) (hk : 101 ≤ k) (hh : g k < 0) : g (k+1) < g k := by
    induction k,hk using Nat.le_induction with
    | base => exact (hh.not_ge (test 101 (by decide) (Or.inl rfl))).elim
    | succ m hm ih =>
      have hleft : g (m+1) < g m := by
        rcases lt_or_ge (g m) 0 with h|h
        · exact ih h
        · exact hh.trans_le h
      exact lt_of_not_ge (fun h => hh.not_ge (test (m+1) (by omega) (Or.inr ⟨hleft,h⟩)))
  intro k hk
  by_contra! h
  have mono (n : ℕ) (hn : k ≤ n) : g n ≤ g k := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (down m (by omega) (ih.trans_lt h)).le.trans ih
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (-1)
  obtain ⟨n,hn,ht⟩ := ((eventually_ge_atTop k).and (hlim.eventually (lt_mem_nhds h))).exists
  have hmin := (floorBound (n+1) (by omega)).trans (mono (n+1) (by omega))
  rw [Nat.cast_succ,add_sub_cancel_right] at hmin
  exact (not_le_of_gt ht) hmin

lemma pair_bound (E : ℕ → ℤ) (hE : ∀ n, 0 ≤ E n) :
    let T := fun k : ℕ => (2:ℤ)^(k+2) + 3*((k:ℤ)-1)*(2*E (k+1)+E (k+2))
    let G := fun k : ℕ =>
      ((2*|d (k+1)|+|d (k+2)| : ℤ) : ℝ)/(T k:ℝ) - 1/((k:ℝ)-1)
    (∀ k : ℕ, 100 < k → 0 ≤ d (k+1)*d (k+2) →
      T k ≤ ((k:ℤ)-1)*|2*d (k+1)+d (k+2)|) →
    (∀ k : ℕ, 100 < k → d (k+1)*d (k+2) < 0 →
      (k = 101 ∨ (G k < G (k-1) ∧ G k ≤ G (k+1))) →
      T k ≤ ((k:ℤ)-1)*|2*d (k+1)-d (k+2)|) →
    ∀ k : ℕ, 100 < k →
      2^(k+2) ≤ ((k:ℤ)-1)*(2*(|d (k+1)|-3*E (k+1))+(|d (k+2)|-3*E (k+2))) := by
  intro T G hd hs
  have hp (k : ℕ) (hk : 100 < k) : (0:ℝ) < T k := by
    have ht : 0 < T k := by
      have h₁ := hE (k+1)
      have h₂ := hE (k+2)
      have h₃ : 0 < (k:ℤ)-1 := by omega
      unfold T; positivity
    exact_mod_cast ht
  have iffG (k : ℕ) (hk : 100 < k) :
      0 ≤ G k ↔ T k ≤ ((k:ℤ)-1)*(2*|d (k+1)|+|d (k+2)|) := by
    have h : 0 < (k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
    unfold G
    rw [sub_nonneg,div_le_div_iff₀ h (hp k hk),one_mul,mul_comm]
    norm_cast
  have hg : ∀ k, 100 < k → 0 ≤ G k := by
    apply troughs
    · intro k hk
      unfold G
      rw [neg_div]
      have ht := div_nonneg (show (0:ℝ) ≤ ((2*|d (k+1)|+|d (k+2)|:ℤ):ℝ) by positivity)
          (hp k hk).le
      linarith only [ht]
    · intro k hk h
      rw [iffG k hk]
      have hf : 0 ≤ (k:ℤ)-1 := by omega
      rcases le_or_gt 0 (d (k+1)*d (k+2)) with hc|hc
      · refine (hd k hk hc).trans (mul_le_mul_of_nonneg_left ?_ hf)
        simpa only [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] using
          abs_add_le (2*d (k+1)) (d (k+2))
      · refine (hs k hk hc h).trans (mul_le_mul_of_nonneg_left ?_ hf)
        simpa only [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] using
          abs_sub (2*d (k+1)) (d (k+2))
  intro k hk
  have he := (iffG k hk).mp (hg k hk)
  unfold T at he
  linarith only [he]

lemma overlap (k : ℕ) (hk : 100 < k) (a b c : ℤ)
    (h₁ : 2^(k+2) ≤ ((k:ℤ)-1)*(2*a+b))
    (h₂ : 2^(k+3) ≤ (k:ℤ)*(2*b+c)) :
    2^(k+4) < (k:ℤ)*(4*a+4*b+c) := by
  have h : 0 < 2*a+b :=
    pos_of_mul_pos_right ((by positivity : (0:ℤ) < 2^(k+2)).trans_le h₁) (by omega)
  rw [pow_succ _ (k+2)] at h₂
  rw [pow_succ _ (k+3),pow_succ _ (k+2)]
  linarith only [h₁,h₂,h]

theorem main : H1 → H2 → OMA.R_mo_207565_R2_H2_R1.H2 := by
  intro hd hs
  let C := fun n : ℕ => ∑ i ∈ range (n+1),
    if n/4 ≤ i ∧ n/4 ≤ n-i then
      (-1 : ℤ)^i * (n.choose i : ℤ) * (Nat.nth Nat.Prime (n-i) : ℤ) else 0
  let E := fun n : ℕ =>
    ((n+1 : ℕ) : ℤ) * ((n.choose (n/4) : ℤ) * (Nat.nth Nat.Prime n : ℤ))
  have hp := pair_bound E (fun n => by unfold E; positivity) hd hs
  have cut (n : ℕ) : |d n|-3*E n ≤ |C n|-2*E n := by
    have ht : |d n-C n| ≤ E n := OMA.R_mo_207565_R2_H2_R1.truncate_bound n
    linarith only [ht,abs_sub_abs_le_abs_sub (d n) (C n)]
  let y := fun n => |C n|-2*E n
  have hy (k : ℕ) (hk : 100 < k) : 2^(k+2) ≤ ((k:ℤ)-1)*(2*y (k+1)+y (k+2)) := by
    refine (hp k hk).trans (mul_le_mul_of_nonneg_left ?_ (by omega))
    exact add_le_add (mul_le_mul_of_nonneg_left (cut _) (by decide)) (cut _)
  intro k hk
  refine overlap k hk (y (k+1)) (y (k+2)) (y (k+3)) (hy k hk) ?_
  have h := hy (k+1) (by omega)
  rw [Nat.cast_succ,add_sub_cancel_right] at h
  exact h

end OMA.R_mo_207565_R2_H2_R1_H2_R1

import OMAReductions.R_oeis_a258429_R1
import Mathlib

/-! Following @perturbedmuffin's sparse Fermat reduction. Two disjoint
binary windows of a modular power suffice. Both estimates concern all
large indices, with no primality tests. -/
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a258429_R1_H1_R1
open Finset
open scoped Classical
noncomputable section

private def base (j : ℕ) := 2 ^ (2 ^ (2 ^ j - 3))
private def digitWord (B : ℕ) :=
  ((3 : ZMod (B^8+1)) ^ (B^8 / 8 : ℕ)).val % B^8

private lemma splitRoots {K : Type} [Field K] (x b : K)
    (hb : b^8 = -1) (hx : x^8 = 1) :
    ∃ m : ℕ, m ≤ 6 ∧ (x = b^m ∨ x = -(b^m)) := by
  have a : (x^4)^2 = (1 : K)^2 := by rw [← pow_mul, one_pow]; exact hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with p|p
  · have c : (x^2)^2 = (1 : K)^2 := by rw [← pow_mul, one_pow]; exact p
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp c with q|q
    · exact ⟨0, by decide, sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using q)⟩
    · exact ⟨4, by decide, sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [q, ← pow_mul]; exact hb.symm)⟩
  · have c : (x^2)^2 = (b^4)^2 := by rw [← pow_mul, ← pow_mul]; exact p.trans hb.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp c with q|q
    · exact ⟨2, by decide, sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [q, ← pow_mul])⟩
    · refine ⟨6, by decide, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
      rw [q, show (b^6)^2 = b^8*b^4 by ring, hb, neg_one_mul]

private lemma obstruction (B : ℕ) (h : 2 ≤ B) (he : 8 ∣ B^8)
    (hp : Nat.Prime (B^8+1)) :
    digitWord B / B^7 = 0 ∨ (digitWord B / B^6) % B = B-1 := by
  have : Fact (B^8+1).Prime := ⟨hp⟩
  let x := (3 : ZMod (B^8+1)) ^ (B^8 / 8 : ℕ)
  have hb : (B : ZMod (B^8+1))^8 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_self (B^8+1))
  have hlarge : 3 < B^8+1 := by have := Nat.pow_le_pow_left h 8; omega
  have h3 : (3 : ZMod (B^8+1)) ≠ 0 := by
    have hh := ZMod.val_natCast_of_lt hlarge
    norm_num at hh
    intro hh'
    rw [hh', ZMod.val_zero] at hh
    contradiction
  have hx : x^8 = 1 := by
    unfold x
    rw [← pow_mul, Nat.div_mul_cancel he]
    simpa using ZMod.pow_card_sub_one_eq_one h3
  obtain ⟨m, hm, hr⟩ := splitRoots x B hb hx
  have ht : B^m ≤ B^6 := Nat.pow_le_pow_right (by omega) hm
  have hl : B^6 < B^7 := pow_lt_pow_right₀ (by omega) (by decide)
  have hu : B^7 < B^8 := pow_lt_pow_right₀ (by omega) (by decide)
  have hv : ((B : ZMod (B^8+1))^m).val = B^m := by
    rw [← Nat.cast_pow, ZMod.val_natCast_of_lt (by omega)]
  change (x.val % B^8) / B^7 = 0 ∨ (x.val % B^8 / B^6) % B = B-1
  rcases hr with hr|hr
  · left
    rw [hr, hv, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  · have hn : 0 < B^m := pow_pos (by omega) _
    have : NeZero ((B : ZMod (B^8+1))^m) :=
      ⟨fun e => by rw [e, ZMod.val_zero] at hv; omega⟩
    rw [hr, ZMod.val_neg_of_ne_zero, hv]
    by_cases ho : B^m = 1
    · left; simp [ho]
    right
    rw [Nat.mod_eq_of_lt (show B^8+1-B^m < B^8 from by omega)]
    have hq : (B^8+1-B^m) / B^6 = B*(B-1)+(B-1) := by
      apply Nat.div_eq_of_lt_le
      · have e : (B*(B-1)+(B-1))*B^6+B^6 = B^8 := by
          have eb : B-1+1 = B := by omega
          calc
            _ = B*(B-1+1)*B^6 := by
              linear_combination B^6 * eb
            _ = _ := by rw [eb]; ring
        omega
      · have e : B*(B-1)+(B-1)+1 = B^2 := by
          nlinarith [show B-1+1 = B by omega]
        rw [e, ← pow_add, show 2+6 = (8:ℕ) by decide]; omega
    rw [hq, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- The leading block of the word grows away from zero. -/
def H1 : Prop := ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
  j ≤ digitWord (base j) / base j ^ 7

/-- The next block stays away from saturation. -/
def H2 : Prop := ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
  (digitWord (base j) / base j ^ 6) % base j + j ≤ base j

theorem main : H1 → H2 → OMA.R_oeis_a258429_R1.H1 := by
  rintro ⟨a, ha⟩ ⟨c, hc⟩
  apply (Set.finite_Iic (a+c+2)).subset
  intro j hp
  change (Nat.fermatNumber (2^j)).Prime at hp
  change j ≤ a+c+2
  by_contra! hj
  have hj' : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ j)
  have hb : 2 ≤ base j := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2^(2^j-3) from pow_pos (by decide : 0 < (2:ℕ)) _)
  have eq : base j ^ 8 = 2 ^ (2 ^ (2 ^ j)) := by
    unfold base
    rw [← pow_mul, show 8 = (2:ℕ)^3 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hd : 8 ∣ base j^8 := by
    rw [eq]
    exact pow_dvd_pow 2 (show 3 ≤ 2^(2^j) from by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hj'; omega)
  have hfp : (base j ^ 8 + 1).Prime := by rw [eq]; exact hp
  have ha' := ha j (by omega)
  have hc' := hc j (by omega)
  rcases obstruction (base j) hb hd hfp with e|e <;> omega

end
end OMA.R_oeis_a258429_R1_H1_R1


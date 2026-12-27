import OMAStatements.S_mo_348186

-- Source: https://mathoverflow.net/questions/348186
-- Credit: @witeg4 (original solution), @AxorusMT (previous proof).
-- Credit: @micmor624, shorter proof by unit permutations and halving.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d251d3ebfaff40a3fd2bb33ad1fcd9b262644fe/proofs/mo-348186.lean
-- Instead of prime-power tests use *all* units modulo the odd length, in
-- particular -1 (as in Gerhard Paseman's MO comment) and 2.
open Finset

/-- For an even exponent and even length L, the sum loses one power of 2
relative to L. We only need the upper bound. -/
private lemma halving {a L m t : ℕ} (hl : 0 < L) (he : Even L)
    (hm : 0 < m) (em : Even m) (le : L ≤ 2 ^ t) :
    ¬ 2 ^ t ∣ ∑ i ∈ range L, (a + i) ^ m := by
  obtain ⟨l, rfl⟩ := he
  obtain ⟨k, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show l ≠ 0 by omega)
  have bp : 0 < b := by obtain ⟨_, _⟩ := hb; omega
  have ht : k + 1 ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (by rw [pow_succ]; have := Nat.le_mul_of_pos_right (2 ^ k) bp; omega)
  intro hd
  replace hd := dvd_trans (pow_dvd_pow 2 ht) hd
  clear le hl ht
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, sum_range_add, ← sum_add_distrib] at hd
    have h (x : ℕ) : x ^ m ≡ x [MOD 2] := by
      change x ^ m % 2 = x % 2
      rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
        simp [h, zero_pow hm.ne']
    have e : (∑ i ∈ range b, ((a + i) ^ m + (a + (b + i)) ^ m)) ≡ ∑ _i ∈ range b, 1 [MOD 2] :=
      Nat.ModEq.sum fun i _ => ((h _).add (h _)).trans (by
        obtain ⟨_, _⟩ := hb; unfold Nat.ModEq; omega)
    have := (Nat.modEq_zero_iff_dvd.mpr hd).symm.trans e
    simp [Nat.ModEq, Nat.odd_iff.mp hb] at this
  | succ k ih =>
    -- Shifting by d leaves every square unchanged modulo twice the 2-part of d.
    let d := 2 ^ (k + 1) * b
    have e (x : ℕ) : (x + d) ^ m ≡ x ^ m [MOD 2 ^ (k + 1 + 1)] := by
      obtain ⟨j, hj⟩ := em
      rw [show m = 2 * j by omega, pow_mul, pow_mul]
      apply Nat.ModEq.pow
      rw [show (x + d) ^ 2 = x ^ 2 + (x * b + 2 ^ k * b ^ 2) * 2 ^ (k + 1 + 1) by
        unfold d; ring]
      exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
    rw [sum_range_add] at hd
    have h := Nat.ModEq.sum (s := range d) (fun i _ => e (a + i))
    simp only [add_right_comm a _ d, add_assoc a d] at h
    have H := ((Nat.ModEq.refl _).add h).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
    rw [← two_mul, pow_succ', Nat.modEq_zero_iff_dvd, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at H
    apply ih
    rw [show 2 ^ (k + 1) * b = 2 ^ k * b + 2 ^ k * b by ring] at H
    exact H

theorem OMA.solution : type_of% @OMA.S_mo_348186.main := by
  intro a u m t ha hu hm _ eq
  rcases Nat.even_or_odd (u + 1) with he | ho
  · rcases Nat.even_or_odd m with em | om
    · exact halving (by omega) he hm em (by
        rw [← eq]
        simpa using sum_le_sum (s := range (u + 1)) (f := fun _ => 1)
          (g := fun i => (a + i) ^ m) fun i _ => Nat.one_le_pow _ _ (by omega)) (by rw [eq])
    -- For an odd exponent, opposite terms cancel modulo the sum of the endpoints.
    let q := 2 * a + u
    have hq : Odd q := by obtain ⟨_, _⟩ := he; rw [Nat.odd_iff]; unfold q; omega
    have h0 : ((2 * ∑ i ∈ range (u + 1), (a + i) ^ m : ℕ) : ZMod q) = 0 := by
      push_cast
      rw [two_mul]
      conv_lhs => lhs; rw [← sum_range_reflect]
      have H : (2 : ZMod q) * a + u = 0 := by
        simpa only [q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self q
      rw [← sum_add_distrib]
      apply sum_eq_zero
      intro i hi
      have hi' : i ≤ u := by simpa using mem_range.mp hi
      rw [show (a : ZMod q) + ((u + 1 - 1 - i : ℕ) : ZMod q) = -(a + i : ZMod q) by
        simp only [Nat.add_sub_cancel, Nat.cast_sub hi']; linear_combination H, om.neg_pow, neg_add_cancel]
    rw [ZMod.natCast_eq_zero_iff, eq, ← pow_succ'] at h0
    have := (hq.coprime_two_right.pow_right _).eq_one_of_dvd h0
    unfold q at this; omega
  -- The full residue sum is a unit, so every unit has m-th power 1.
  have cop := ho.coprime_two_left
  have unit (v : (ZMod (u + 1))ˣ) : (v : ZMod (u + 1)) ^ m = 1 := by
    have E : (2 : ZMod (u + 1)) ^ t = ∑ x : ZMod (u + 1), x ^ m := by
      have h := congrArg (Nat.cast : ℕ → ZMod (u + 1)) eq.symm
      push_cast at h
      rw [h, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (Equiv.addLeft (a : ZMod (u + 1))) (fun x => x ^ m),
        ← (ZMod.finEquiv (u + 1)).toEquiv.sum_comp]
      exact sum_congr rfl fun i _ => by congr 2; exact ZMod.natCast_zmod_val (n := u + 1) i
    have h : IsUnit (2 : ZMod (u + 1)) := by simpa using (ZMod.isUnit_iff_coprime _ _).mpr cop
    apply (h.pow t).mul_right_cancel
    rw [one_mul, E, mul_sum]
    simp_rw [← mul_pow]
    exact Equiv.sum_comp (Units.mulLeft v) (fun x => x ^ m)
  rcases Nat.even_or_odd m with em | om
  · have e : 1 ≡ 2 ^ m [MOD u + 1] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      simpa using (unit (ZMod.unitOfCoprime 2 cop)).symm)
    have lt := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hm.ne'
    have le := Nat.le_of_dvd (by omega) e.dvd'
    have ht : m ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (eq ▸
      (Nat.pow_le_pow_left (by omega : 2 ≤ a + 1) m).trans
        (single_le_sum (f := fun i => (a + i) ^ m) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : 1 < u + 1))))
    have hd := dvd_trans (pow_dvd_pow 2 ht) (dvd_refl (2 ^ t))
    rw [← eq] at hd
    -- Delete or adjoin one even endpoint. The new block has length at most 2^m.
    obtain ⟨j, hj⟩ := ho
    rcases Nat.even_or_odd a with ea | oa
    · rw [sum_range_succ'] at hd
      simp only [add_zero, add_comm _ 1, ← add_assoc] at hd
      exact halving hu ⟨j, by omega⟩ hm em (by omega)
        ((Nat.dvd_add_iff_left (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp ea) m)).mpr hd)
    · apply halving (a := a) (L := u + 2) (t := m) (by omega) ⟨j + 1, by omega⟩ hm em (by omega)
      rw [sum_range_succ]
      exact dvd_add hd (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp (oa.add_odd ⟨j, hj⟩)) m)
  · have h := unit (-1)
    simp only [Units.val_neg, Units.val_one, om.neg_pow, one_pow] at h
    have h0 : ((2 : ℕ) : ZMod (u + 1)) = 0 := by push_cast; linear_combination -h
    have := cop.symm.eq_one_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    omega

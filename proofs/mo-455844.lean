import OMAStatements.S_mo_455844
open Nat OMA.S_mo_455844
theorem OMA.solution : type_of% @OMA.S_mo_455844.main := by
  intro n hn
  have z : blue 0 = 0 := rfl
  have A b x : blue (bit b x) = blue x ^^^ bit b (blue x) := by
    unfold blue; rw [binaryRec_eq b x (.inl rfl)]; simp [bit_val, add_comm]
  have B m x : blue (m ^^^ x) = blue m ^^^ blue x := by
    induction m using binaryRec generalizing x with
    | zero => simp [z]
    | bit a m ih => cases x using bitCasesOn with | bit b x => rw [xor_bit, A, ih, A, A, ← xor_bit]; ac_rfl
  have C x : blue (blue x) = x := by
    induction x using binaryRec with
    | zero => rfl
    | bit b x ih => rw [A, B, A, ih, ← Nat.xor_assoc, Nat.xor_self, zero_xor]
  have D k x (h : x < 2 ^ k) : blue x < 2 ^ k := by
    induction k generalizing x with
    | zero => simp [show x = 0 by omega, z]
    | succ k ih =>
      cases x using bitCasesOn with
      | bit b x =>
        have := ih x (by rw [pow_succ, bit_val] at h; omega)
        rw [A]; apply xor_lt_two_pow (by rw [pow_succ]; omega)
        rw [pow_succ, bit_val]; cases b <;> simp <;> omega
  have E k : 2 ^ (k + 1) = bit false (2 ^ k) := by simp [pow_succ, bit_val, mul_comm]
  have F k : blue (2 ^ k) = bit true (blue (2 ^ k - 1)) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [E,A,← E,show 2 ^ (k + 1) - 1 = bit true (2 ^ k - 1) by
        rw [pow_succ, bit_val]; have := Nat.two_pow_pos k; simp; omega, A, ih, xor_bit]; rfl
  have G k r (h : r < 2 ^ k) : 2 ^ k ^^^ r = 2 ^ k + r := by
    simpa [xor_div_two_pow,xor_mod_two_pow,div_eq_of_lt h,mod_eq_of_lt h,Nat.div_self (Nat.two_pow_pos k)] using
      (div_add_mod (2^k ^^^ r) (2^k)).symm
  let k := n.log2
  let f := 2 ^ k
  have a : f ≤ n := log2_self_le (by omega)
  have b : n < 2^(k+1) := lt_log2_self
  have h := D _ _ b
  rw [pow_succ] at b h
  have c : f ≤ blue n := by by_contra! l; have := D k _ l; rw [C] at this; omega
  have H x (u : f ≤ x) (v : x < f * 2) : f ^^^ x = x - f := by
    conv_lhs => rw [show x = f + (x-f) by omega]
    rw [← G k _ (by omega),xor_xor_cancel_left]
  have t := H _ c h
  have gF x (u : leadingPower x = f) : g x = f + (blue f ^^^ x) := by
    unfold g; rw [u]; unfold f; rw [F]
    cases x using bitCasesOn with
    | bit e m => rw [xor_bit, bit_div_two, mod_two_of_bodd, bodd_bit, bit_val]; cases e <;> simp [add_comm]
  rw [show leadingPower n=f from rfl]
  refine ⟨by rw [gF n rfl, Nat.add_sub_cancel_left, B, C, t]; omega, ?_⟩
  let y := blue (n - f) + f
  have u : blue (n - f) < f := D k _ (by omega)
  have v : leadingPower y = f :=
    congrArg (2 ^ ·) ((log2_eq_iff (by omega)).mpr ⟨by omega, by rw [pow_succ]; omega⟩)
  rw [gF y v, show y = f ^^^ blue (n - f) by rw [G k _ u, add_comm],
    ← H n a b, B, ← Nat.xor_assoc, Nat.xor_comm _ f, Nat.xor_assoc, xor_xor_cancel_left, t]
  omega

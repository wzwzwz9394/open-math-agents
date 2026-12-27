import OMAReductions.R_OeisA108866_conjecture_R1_H1_R2_H2_R1

-- Credit: @mjkang-estrella
-- https://oeis.org/A108866 and the Formal Conjectures authors
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/OEIS/108866.lean
-- Ordowski's question, reductions by @marcusbuffett, @pRizz and @walterreade
-- https://lefttosolve.com/p/OeisA108866.conjecture.R1.H1.R2.H2.R1.H1
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA108866.conjecture.R1.H1.R2.lean
--
-- For each prime p from 19 to 300 the square already has valuation
-- below three. Compute the weighted harmonic sum multiplied by n = p².
-- Each block represents a fraction, with powers of two starting afresh
-- at the left end. Joining two blocks is exact cross multiplication
-- and a shift. The balanced computation keeps the intermediate products
-- small. The pair (A,B) at the root satisfies A - 2B = B p² R(p²).
-- Thus one noncongruence modulo p^5 suffices, without assuming that the
-- rational is in lowest terms. Python supplied the list of primes, and
-- Lean checks completeness and all the arithmetic.

open Finset OeisA108866

namespace SquareHarmonic

private def merge (t : ℕ) (L R : ℕ × ℕ) : ℕ × ℕ :=
  (L.1 * R.2 + (R.1 * L.2 <<< t), L.2 * R.2)

private def piece (n i : ℕ) : ℕ × ℕ :=
  let g := Nat.gcd n (i+1)
  (2*(n/g),(i+1)/g)

private def pack (n : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,i => if Nat.ble n i then (0,1) else piece n i
  | h+1,i => if Nat.ble n i then (0,1) else
    let t := 2^h
    merge t (pack n h i) (pack n h (i+t))

private def check (p : ℕ) : Bool :=
  let ab := pack (p*p) 17 0
  !Nat.beq (ab.1 % p^5) ((2*ab.2) % p^5)

private noncomputable def part (n i t : ℕ) : ℚ :=
  ∑ j ∈ range t, if i+j < n then (2:ℚ)^(j+1) * n / (↑(i+j+1 : ℕ) : ℚ) else 0

private lemma zero_part {n i : ℕ} (h : n ≤ i) (t : ℕ) : part n i t = 0 :=
  sum_eq_zero fun j _ => if_neg (by omega)

private lemma add_part (n i t : ℕ) :
    part n i (t+t) = part n i t + (2:ℚ)^t * part n (i+t) t := by
  unfold part
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← Nat.add_assoc i t j]
  split
  · rw [Nat.add_assoc t j 1, pow_add]
    ring
  simp

private lemma single_part (n i : ℕ) (h : i < n) :
    ((piece n i).1 : ℚ) = (piece n i).2 * part n i 1 := by
  simp only [piece,part,sum_range_one,Nat.add_zero,if_pos h]
  let g := Nat.gcd n (i+1)
  have h₁ : (↑(n/g) : ℚ) * g = n := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left n (i+1))
  have h₂ : (↑((i+1)/g) : ℚ) * g = ↑(i+1 : ℕ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right n (i+1))
  have h₃ : (↑(i+1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [← mul_div_assoc,eq_div_iff h₃]
  push_cast at *
  change 2 * (↑(n/g) : ℚ) * (↑i + 1) = ↑((i+1)/g) * (2 * ↑n)
  linear_combination 2 * (↑((i+1)/g) : ℚ) * h₁ - 2 * (↑(n/g) : ℚ) * h₂

private lemma sound (n h i : ℕ) :
    ((pack n h i).1 : ℚ) = (pack n h i).2 * part n i (2^h) := by
  induction h generalizing i with
  | zero =>
    rw [pack,pow_zero]
    split
    next he => simp [zero_part (Nat.ble_eq.mp he)]
    next he => exact single_part n i (lt_of_not_ge (fun v => he (Nat.ble_eq.mpr v)))
  | succ h ih =>
    rw [pack]
    split
    next he => simp [zero_part (Nat.ble_eq.mp he)]
    simp only [merge,Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [ih i,ih (i+2^h),pow_succ,mul_two,add_part]
    ring

private lemma all_part {n t : ℕ} (hn : 0 < n) (h : n ≤ t) :
    part n 0 t = n * ratExpression n + 2 := by
  rw [show t = n + (t-n) by omega]
  unfold part ratExpression
  rw [sum_range_add,if_pos hn,mul_add,mul_sum]
  have hz : (↑n : ℚ) ≠ 0 := by positivity
  have hh : (↑n : ℚ) * (-2 / ↑n) = -2 := by field_simp
  rw [hh,add_right_comm,neg_add_cancel,zero_add]
  have tail : (∑ j ∈ range (t-n), if 0 + (n+j) < n then
      (2:ℚ)^(n+j+1)*n/(↑(0+(n+j)+1:ℕ):ℚ) else 0) = 0 :=
    sum_eq_zero fun _ _ => if_neg (by omega)
  rw [tail, add_zero]
  apply sum_congr rfl
  intro j hj
  rw [Nat.zero_add,if_pos (mem_range.mp hj)]
  push_cast
  ring

private lemma low {p : ℕ} (hp : p.Prime) (hm : p ≤ 300) (hc : check p)
    (hh : 3 ≤ padicValRat p (ratExpression (p^2))) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  let ab := pack (p*p) 17 0
  let z : ℤ := (ab.1:ℤ) - (↑(2*ab.2 : ℕ) : ℤ)
  have hn : ¬ (↑(p^5 : ℕ) : ℤ) ∣ z := by
    intro hd
    have h : (2*ab.2) ≡ ab.1 [MOD p^5] := Nat.modEq_iff_dvd.mpr hd
    have ht := Nat.beq_refl (ab.1 % p^5)
    change (2*ab.2) % p^5 = ab.1 % p^5 at h
    change (!Nat.beq (ab.1 % p^5) ((2*ab.2) % p^5)) = true at hc
    rw [h,ht] at hc
    contradiction
  have hz : z ≠ 0 := fun ht => hn (ht.symm ▸ dvd_zero _)
  have he : (z:ℚ) = ((p:ℚ)^2 * ratExpression (p^2)) * ab.2 := by
    have ha := sound (p*p) 17 0
    rw [all_part (Nat.mul_pos hp.pos hp.pos) (by
      have := Nat.mul_le_mul hm hm
      exact this.trans (by decide))] at ha
    change (ab.1 : ℚ) = ab.2 * (↑(p*p : ℕ) * ratExpression (p*p) + 2) at ha
    unfold z
    push_cast at ha ⊢
    rw [ha, pow_two p]
    ring
  have hne : (z:ℚ) ≠ 0 := by exact_mod_cast hz
  rw [he,mul_ne_zero_iff,mul_ne_zero_iff] at hne
  have hval : 5 ≤ padicValRat p (z : ℚ) := by
    rw [he,padicValRat.mul (mul_ne_zero hne.1.1 hne.1.2) hne.2,
      padicValRat.mul hne.1.1 hne.1.2,padicValRat.pow,padicValRat.self hp.one_lt,
      padicValRat.of_nat]
    omega
  rw [padicValRat.of_int] at hval
  change 5 ≤ (↑(padicValNat p z.natAbs) : ℤ) at hval
  exact hn (Int.natCast_dvd.mpr ((padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hz)).mpr
    (by omega)))
set_option maxHeartbeats 24000000 in
private lemma checked19 : check 19 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked23 : check 23 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked29 : check 29 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked31 : check 31 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked37 : check 37 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked41 : check 41 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked43 : check 43 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked47 : check 47 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked53 : check 53 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked59 : check 59 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked61 : check 61 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked67 : check 67 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked71 : check 71 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked73 : check 73 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked79 : check 79 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked83 : check 83 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked89 : check 89 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked97 : check 97 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked101 : check 101 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked103 : check 103 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked107 : check 107 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked109 : check 109 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked113 : check 113 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked127 : check 127 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked131 : check 131 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked137 : check 137 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked139 : check 139 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked149 : check 149 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked151 : check 151 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked157 : check 157 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked163 : check 163 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked167 : check 167 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked173 : check 173 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked179 : check 179 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked181 : check 181 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked191 : check 191 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked193 : check 193 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked197 : check 197 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked199 : check 199 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked211 : check 211 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked223 : check 223 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked227 : check 227 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked229 : check 229 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked233 : check 233 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked239 : check 239 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked241 : check 241 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked251 : check 251 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked257 : check 257 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked263 : check 263 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked269 : check 269 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked271 : check 271 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked277 : check 277 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked281 : check 281 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked283 : check 283 := by decide +kernel
set_option maxHeartbeats 24000000 in
private lemma checked293 : check 293 := by decide +kernel

private lemma all_checked (p : ℕ) (hp : p.Prime) (hl : 17 < p) (hu : p ≤ 300) :
    check p := by
  have ht : (List.range 301).all (fun i =>
      decide (i.Prime → 17 < i → i ∈ [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293])) = true := by decide +kernel
  have hm := of_decide_eq_true (List.all_eq_true.mp ht p (List.mem_range.mpr (by omega))) hp hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked19
  · exact checked23
  · exact checked29
  · exact checked31
  · exact checked37
  · exact checked41
  · exact checked43
  · exact checked47
  · exact checked53
  · exact checked59
  · exact checked61
  · exact checked67
  · exact checked71
  · exact checked73
  · exact checked79
  · exact checked83
  · exact checked89
  · exact checked97
  · exact checked101
  · exact checked103
  · exact checked107
  · exact checked109
  · exact checked113
  · exact checked127
  · exact checked131
  · exact checked137
  · exact checked139
  · exact checked149
  · exact checked151
  · exact checked157
  · exact checked163
  · exact checked167
  · exact checked173
  · exact checked179
  · exact checked181
  · exact checked191
  · exact checked193
  · exact checked197
  · exact checked199
  · exact checked211
  · exact checked223
  · exact checked227
  · exact checked229
  · exact checked233
  · exact checked239
  · exact checked241
  · exact checked251
  · exact checked257
  · exact checked263
  · exact checked269
  · exact checked271
  · exact checked277
  · exact checked281
  · exact checked283
  · exact checked293

end SquareHarmonic
open SquareHarmonic in
theorem OMA.solution : OMA.R_OeisA108866_conjecture_R1_H1_R2_H2_R1.H1 := by
  intro p e hm hp hl _ hh
  exact (low hp hm (all_checked p hp hl hm) hh).elim

import OMAReductions.R_oeis_a265196_R1_H1_R1

-- Credit: @SultanovIlnur

namespace A265196K
open Polynomial Finset OMA.S_oeis_a265196

theorem rA (a b : ℕ) : Nat.add a b = a + b := rfl
theorem rM (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem rS (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem rP (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem rD (a b : ℕ) : Nat.div a b = a / b := rfl
theorem rL (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
theorem land_tb (x y i : ℕ) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

def Qw (w j : ℕ) : ℕ := Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.mul w (3*j+1))) 1)
  (Nat.sub (Nat.shiftLeft 1 (Nat.mul w (3*j+2))) 1)

def PT (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len = 0 then 1 else Qw w lo
  | f+1, lo, len => if len = 0 then 1 else if len = 1 then Qw w lo else
      Nat.mul (PT w f lo (len/2)) (PT w f (lo + len/2) (len - len/2))

def G (b L : ℕ) : ℕ := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul b L)) 1) (Nat.sub (Nat.shiftLeft 1 b) 1)

def chkv (w n v : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.add v (Nat.mul (G w (3*(n+1)^2+1)) (Nat.sub (Nat.pow 2 (w-1)) 1)))
    (Nat.shiftLeft (G (3*w) (((n+1)^2-1)/2+1)) (2*w-1))) 0

def run (w : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c+1, n, v => chkv w n v && run w c (n+1) (Nat.mul v (Qw w (n+1)))

theorem PT_eq (w : ℕ) : ∀ f lo len, len ≤ 2 ^ f → PT w f lo len = ∏ j ∈ range len, Qw w (lo + j) := by
  intro f
  induction f with
  | zero =>
    intro lo len h
    rcases (show len = 0 ∨ len = 1 by simp at h; omega) with rfl | rfl <;> simp [PT]
  | succ f ih =>
    intro lo len h
    by_cases h0 : len = 0
    · subst h0; simp [PT]
    by_cases h1 : len = 1
    · subst h1; simp [PT]
    have e : len = len / 2 + (len - len / 2) := by omega
    have hsplit : ∏ j ∈ range len, Qw w (lo + j) =
        (∏ j ∈ range (len / 2), Qw w (lo + j)) * ∏ j ∈ range (len - len / 2), Qw w (lo + len / 2 + j) := by
      conv_lhs => rw [e]
      rw [prod_range_add]
      simp only [Nat.add_assoc]
    rw [PT, if_neg h0, if_neg h1, rM, ih _ _ (by rw [pow_succ] at h; omega),
      ih _ _ (by rw [pow_succ] at h; omega), hsplit]

theorem run_spec (w : ℕ) : ∀ c n, run w c n (∏ j ∈ range (n+1), Qw w j) = true →
    ∀ i < c, chkv w (n+i) (∏ j ∈ range (n+i+1), Qw w j) = true := by
  intro c
  induction c with
  | zero => intro n _ i hi; omega
  | succ c ih =>
    intro n h i hi
    simp only [run, Bool.and_eq_true, rM] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (n+1) (by rw [prod_range_succ _ (n+1)]; exact h.2) i (by omega)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

theorem eval_P (w n : ℕ) : (P n).eval ((2:ℤ)^w) = ((∏ j ∈ range (n+1), Qw w j : ℕ) : ℤ) := by
  unfold P
  rw [eval_prod, Nat.cast_prod]
  refine prod_congr rfl fun j _ => ?_
  have h1 : ∀ m : ℕ, ((2 ^ m - 1 : ℕ) : ℤ) = (2:ℤ) ^ m - 1 := fun m => by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  simp only [Qw, rM, rS, rL, one_mul]
  rw [Nat.cast_mul, h1, h1]
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, ← pow_mul]
  ring

theorem bnd (p : ℤ[X]) (a : ℕ) (B : ℤ) (h : ∀ k, |p.coeff k| ≤ B) (k : ℕ) :
    |(p * (1 - X ^ a)).coeff k| ≤ 2 * B := by
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
  have h1 := abs_le.mp (h k)
  have h2 := abs_le.mp (h (k - a))
  rw [abs_le]
  split_ifs <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem bndP (n k : ℕ) : |(P n).coeff k| ≤ 4 ^ (n + 1) := by
  have : ∀ m k, |(∏ j ∈ range m, (1 - (X : ℤ[X]) ^ (3 * j + 1)) * (1 - X ^ (3 * j + 2))).coeff k|
      ≤ 4 ^ m := by
    intro m
    induction m with
    | zero => intro k; rw [prod_range_zero, coeff_one]; split_ifs <;> simp
    | succ m ih =>
      intro k
      rw [prod_range_succ, ← mul_assoc]
      have := bnd _ (3 * m + 2) _ (bnd _ (3 * m + 1) _ ih) k
      have h4 : (4 : ℤ) ^ (m + 1) = 4 * 4 ^ m := by ring
      linarith
  exact this (n + 1) k

theorem degP (n : ℕ) : (P n).natDegree ≤ 3 * (n + 1) ^ 2 := by
  have d1 : ∀ (p : ℤ[X]) (a : ℕ), (p * (1 - X ^ a)).natDegree ≤ p.natDegree + a := fun p a =>
    natDegree_mul_le.trans (Nat.add_le_add_left ((natDegree_sub_le _ _).trans (by simp)) _)
  have : ∀ m, (∏ j ∈ range m, (1 - (X : ℤ[X]) ^ (3 * j + 1)) * (1 - X ^ (3 * j + 2))).natDegree
      ≤ 3 * m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, ← mul_assoc]
      have e : 3 * m ^ 2 + (3 * m + 1) + (3 * m + 2) = 3 * (m + 1) ^ 2 := by ring
      have := (d1 (_ * (1 - X ^ (3 * m + 1))) (3 * m + 2)).trans
        (Nat.add_le_add_right (d1 (∏ j ∈ range m, (1 - (X : ℤ[X]) ^ (3 * j + 1)) * (1 - X ^ (3 * j + 2)))
          (3 * m + 1)) (3 * m + 2))
      omega
  exact this (n + 1)

theorem lo_lt (b : ℕ) (e : ℕ → ℕ) (he : ∀ k, e k < 2 ^ b) :
    ∀ m, ∑ k ∈ range m, e k * 2 ^ (b * k) < 2 ^ (b * m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.mul_succ, pow_add]
    have h1 := he m
    have h2 : 0 < 2 ^ (b * m) := Nat.two_pow_pos _
    nlinarith

theorem digit_testBit (b L : ℕ) (e : ℕ → ℕ) (he : ∀ k, e k < 2 ^ b) (k0 j : ℕ)
    (hk : k0 < L) (hj : j < b) :
    (∑ k ∈ range L, e k * 2 ^ (b * k)).testBit (b * k0 + j) = (e k0).testBit j := by
  obtain ⟨r, rfl⟩ : ∃ r, L = k0 + 1 + r := ⟨L - (k0 + 1), by omega⟩
  rw [sum_range_add, sum_range_succ]
  set H := ∑ x ∈ range r, e (k0 + 1 + x) * 2 ^ (b * x)
  have hs : ∑ x ∈ range r, e (k0 + 1 + x) * 2 ^ (b * (k0 + 1 + x)) = 2 ^ (b * k0) * (2 ^ b * H) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Nat.mul_add, Nat.mul_add, pow_add, pow_add, Nat.mul_one]
    ring
  set lo := ∑ x ∈ range k0, e x * 2 ^ (b * x)
  rw [hs, show lo + e k0 * 2 ^ (b * k0) + 2 ^ (b * k0) * (2 ^ b * H) =
      2 ^ (b * k0) * (2 ^ b * H + e k0) + lo by ring,
    Nat.testBit_two_pow_mul_add _ (lo_lt b e he k0), if_neg (by omega),
    show b * k0 + j - b * k0 = j by omega, Nat.testBit_two_pow_mul_add _ (he k0), if_pos hj]

theorem mask_bit (b K c k j : ℕ) (hc : c < 2 ^ b) (hk : k < K) (hj : j < b) :
    (∑ i ∈ range K, c * 2 ^ (b * i)).testBit (b * k + j) = c.testBit j :=
  digit_testBit b K (fun _ => c) (fun _ => hc) k j hk hj

theorem geom (b L : ℕ) (hb : 0 < b) : G b L = ∑ k ∈ range L, 2 ^ (b * k) := by
  simp only [G, rM, rS, rD, rL, one_mul]
  have h2 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  rw [pow_mul, ← Nat.geomSum_eq h2]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_mul]

theorem top_bit (u x : ℕ) (hx : x < 2 ^ (u + 1)) (h : x.testBit u = false) : x < 2 ^ u := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · exact h
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))

noncomputable def dig (u n k : ℕ) : ℕ := ((P n).coeff k + 2 ^ u - 1).toNat

theorem key (u n : ℕ) (hw : 2 * (n + 1) + 1 ≤ u)
    (h : chkv (u + 1) n (∏ j ∈ range (n+1), Qw (u + 1) j) = true)
    (k : ℕ) (hk : 2 * k ≤ (n + 1) ^ 2 - 1) : T n (3 * k + 1) ≤ 0 := by
  have h2u : (2 : ℤ) ^ (u + 1) = 2 * 2 ^ u := by rw [pow_succ']
  have hB : ∀ k, |(P n).coeff k| ≤ 2 ^ u - 1 := by
    intro k
    have h4 : (4 : ℤ) ^ (n + 1) ≤ 2 ^ u - 1 := by
      obtain ⟨t, ht⟩ : ∃ t, u = 2 * (n + 1) + 1 + t := ⟨u - (2 * (n + 1) + 1), by omega⟩
      have e4 : (4 : ℤ) ^ (n + 1) = 2 ^ (2 * (n + 1)) := by rw [pow_mul]; norm_num
      have e5 : (2 : ℤ) ^ u = 2 ^ (2 * (n + 1)) * 2 ^ t * 2 := by rw [ht]; ring
      have h6 : (1 : ℤ) ≤ 2 ^ (2 * (n + 1)) := one_le_pow₀ (by norm_num)
      have h7 : (1 : ℤ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
      rw [e4, e5]; nlinarith
    exact (bndP n k).trans h4
  have he0 : ∀ k, ((dig u n k : ℕ) : ℤ) = (P n).coeff k + 2 ^ u - 1 := by
    intro k
    have := abs_le.mp (hB k)
    rw [dig]
    exact Int.toNat_of_nonneg (by linarith [this.1])
  have heW : ∀ k, dig u n k < 2 ^ (u + 1) := by
    intro k
    have := abs_le.mp (hB k)
    have : ((dig u n k : ℕ) : ℤ) < 2 ^ (u + 1) := by rw [he0, h2u]; linarith [this.2]
    exact_mod_cast this
  have hdeg : (P n).natDegree < 3 * (n + 1) ^ 2 + 1 := by have := degP n; omega
  have hEs : (∏ j ∈ range (n+1), Qw (u + 1) j) + G (u + 1) (3 * (n + 1) ^ 2 + 1) * (2 ^ u - 1) =
      ∑ k ∈ range (3 * (n + 1) ^ 2 + 1), dig u n k * 2 ^ ((u + 1) * k) := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add, ← eval_P, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow, geom _ _ (by omega),
      eval_eq_sum_range' hdeg]
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [he0, ← pow_mul]
    ring
  have hMs : G (3 * (u + 1)) (((n + 1) ^ 2 - 1) / 2 + 1) * 2 ^ (2 * (u + 1) - 1) =
      ∑ k ∈ range (((n + 1) ^ 2 - 1) / 2 + 1), 2 ^ (2 * (u + 1) - 1) * 2 ^ (3 * (u + 1) * k) := by
    rw [geom _ _ (by omega), sum_mul]
    exact sum_congr rfl fun k _ => mul_comm _ _
  unfold chkv at h
  have hl := Nat.eq_of_beq_eq_true h
  rw [rA, rM, rS, rP, Nat.add_sub_cancel, rL, hEs, hMs] at hl
  have hx : 0 < (n + 1) ^ 2 := by positivity
  have hkK : k < ((n + 1) ^ 2 - 1) / 2 + 1 := by omega
  have hL3 : 3 * k + 1 < 3 * (n + 1) ^ 2 + 1 := by omega
  have hpos : 3 * (u + 1) * k + (2 * (u + 1) - 1) = (u + 1) * (3 * k + 1) + u := by
    rw [show 2 * (u + 1) - 1 = 2 * u + 1 by omega]; ring
  have hb := congrArg (fun x => Nat.testBit x ((u + 1) * (3 * k + 1) + u)) hl
  simp only [Nat.zero_testBit] at hb
  rw [land_tb, digit_testBit (u + 1) _ (dig u n) heW (3 * k + 1) u hL3 (by omega), ← hpos,
    mask_bit (3 * (u + 1)) _ _ k _ (Nat.pow_lt_pow_right (by norm_num) (by omega)) hkK (by omega),
    Nat.testBit_two_pow_self, Bool.and_true] at hb
  have h5 : ((dig u n (3 * k + 1) : ℕ) : ℤ) < 2 ^ u := by exact_mod_cast top_bit u _ (heW _) hb
  rw [he0] at h5
  show (P n).coeff (3 * k + 1) ≤ 0
  linarith

set_option maxHeartbeats 0 in
theorem c0 : run 624 7 5 (PT 624 9 0 6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c1 : run 624 7 12 (PT 624 9 0 13) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c2 : run 624 7 19 (PT 624 9 0 20) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c3 : run 624 7 26 (PT 624 9 0 27) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c4 : run 624 7 33 (PT 624 9 0 34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c5 : run 624 7 40 (PT 624 9 0 41) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c6 : run 624 7 47 (PT 624 9 0 48) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c7 : run 624 7 54 (PT 624 9 0 55) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c8 : run 624 7 61 (PT 624 9 0 62) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c9 : run 624 7 68 (PT 624 9 0 69) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c10 : run 624 7 75 (PT 624 9 0 76) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c11 : run 624 7 82 (PT 624 9 0 83) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c12 : run 624 7 89 (PT 624 9 0 90) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c13 : run 624 7 96 (PT 624 9 0 97) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14 : run 624 7 103 (PT 624 9 0 104) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c15 : run 624 7 110 (PT 624 9 0 111) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c16 : run 624 7 117 (PT 624 9 0 118) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c17 : run 624 7 124 (PT 624 9 0 125) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c18 : run 624 7 131 (PT 624 9 0 132) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c19 : run 624 7 138 (PT 624 9 0 139) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c20 : run 624 7 145 (PT 624 9 0 146) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c21 : run 624 7 152 (PT 624 9 0 153) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c22 : run 624 7 159 (PT 624 9 0 160) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c23 : run 624 7 166 (PT 624 9 0 167) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c24 : run 624 7 173 (PT 624 9 0 174) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c25 : run 624 7 180 (PT 624 9 0 181) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c26 : run 624 7 187 (PT 624 9 0 188) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c27 : run 624 7 194 (PT 624 9 0 195) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c28 : run 624 7 201 (PT 624 9 0 202) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c29 : run 624 7 208 (PT 624 9 0 209) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c30 : run 624 7 215 (PT 624 9 0 216) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c31 : run 624 7 222 (PT 624 9 0 223) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c32 : run 624 7 229 (PT 624 9 0 230) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c33 : run 624 7 236 (PT 624 9 0 237) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c34 : run 624 7 243 (PT 624 9 0 244) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c35 : run 624 7 250 (PT 624 9 0 251) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c36 : run 624 7 257 (PT 624 9 0 258) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c37 : run 624 7 264 (PT 624 9 0 265) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c38 : run 624 7 271 (PT 624 9 0 272) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c39 : run 624 7 278 (PT 624 9 0 279) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c40 : run 624 7 285 (PT 624 9 0 286) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c41 : run 624 7 292 (PT 624 9 0 293) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem c42 : run 624 7 299 (PT 624 9 0 300) = true := by decide +kernel

theorem allc (a : ℕ) (ha : a < 43) : run 624 7 (5 + 7 * a) (PT 624 9 0 (6 + 7 * a)) = true := by
  interval_cases a
  exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42]

end A265196K

open A265196K in
theorem OMA.solution : OMA.R_oeis_a265196_R1_H1_R1.H1 := by
  intro n h5 h305 k hk
  have hc := allc ((n - 5) / 7) (by omega)
  rw [PT_eq 624 9 0 _ (le_trans (show 6 + 7 * ((n - 5) / 7) ≤ 512 by omega) (by norm_num))] at hc
  simp only [Nat.zero_add, show 6 + 7 * ((n - 5) / 7) = 5 + 7 * ((n - 5) / 7) + 1 by omega] at hc
  have := run_spec 624 7 _ hc ((n - 5) % 7) (Nat.mod_lt _ (by norm_num))
  rw [show 5 + 7 * ((n - 5) / 7) + (n - 5) % 7 = n by omega] at this
  exact key 623 n (by omega) this k hk

import FormalConjectures.OEIS.«228304»

/-!
A Hankel determinant congruence from OEIS A228304, formalized in OEIS Open
(Adamczewski, arXiv:2608.11941).

The first proof is recorded in Left to Solve PR #960. The Lucas cancellation
argument comes from PR #16033, and the reversal sign calculation follows the
companion A228304 proof in PR #64041. A single digit-splitting
identity handles both halves of the shifted sum. On the diagonal, the
descending factorial evaluates the binomial coefficient as a product of
negated factors, allowing a single cancellation of the invertible factorial.
-/

open Finset OeisA228304

theorem OMA.solution : type_of% @OeisA228304.conjecture_2 := by
  intro p hp hodd
  letI : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two hodd
  have hm : p % 2 = 1 := Nat.odd_iff.mp ho
  have digits {k : ℕ} (hk : k < p) (n a b : ℕ) :
      ((n + p * a).choose (k + p * b) : ZMod p) =
        ((n % p).choose k : ZMod p) * ((n / p + a).choose b : ZMod p) := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    simpa [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp.pos, Nat.mod_eq_of_lt hk,
      Nat.div_eq_of_lt hk] using
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n + p * a) (k := k + p * b))
  let cent (k : ℕ) : ZMod p := (2 * k).choose k
  let summand (n k : ℕ) : ZMod p :=
    (-1) ^ k * (n.choose k : ZMod p) ^ 2 * cent k * cent (n - k)
  have cast_c (n : ℕ) : (c n : ZMod p) = ∑ k ∈ range (n + 1), summand n k := by
    simp [c, summand, cent]
  have cent_low {k : ℕ} (hk : k < p) :
      cent k = ((2 * k % p).choose k : ZMod p) := by
    simpa [cent] using digits hk (2 * k) 0 0
  have cent_zero {k : ℕ} (hk : k < p) (h : p ≤ 2 * k) :
      cent k = 0 := by
    rw [cent_low hk, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have cent_shift {k : ℕ} (hk : k < p) :
      cent (p + k) = 2 * cent k := by
    change ((2 * (p + k)).choose (p + k) : ZMod p) = _
    rw [show 2 * (p + k) = 2 * k + p * 2 by omega, show p + k = k + p * 1 by omega,
      digits hk, ← cent_low hk, Nat.choose_one_right]
    by_cases h : 2 * k < p
    · have hk' : k * 2 < p := by omega
      simp [Nat.div_eq_of_lt hk', mul_comm]
    · simp [cent_zero hk (by omega : p ≤ 2 * k)]
  have cast_c_shift {d : ℕ} (hd : d < p) :
      (c (p + d) : ZMod p) = 0 := by
    have hlo {k : ℕ} (hk : k < p) : ((p + d).choose k : ZMod p) = (d.choose k : ZMod p) := by
      simpa [Nat.add_comm, Nat.mod_eq_of_lt hd] using digits hk d 1 0
    rw [cast_c, Nat.add_assoc, sum_range_add,
      ← sum_subset (range_mono (show d+1 ≤ p by omega))
        (f := summand (p+d)) (fun k hk hn => by
          simp only [mem_range, not_lt] at hk hn
          simp [summand, hlo hk, Nat.choose_eq_zero_of_lt (by omega : d < k)]),
      ← sum_add_distrib]
    apply sum_eq_zero
    intro k hk
    have := mem_range.mp hk
    have hk' : k < p := by omega
    have hhi := digits hk' d 1 1
    simp [Nat.mod_eq_of_lt hd,Nat.div_eq_of_lt hd] at hhi
    unfold summand
    rw [hlo hk', Nat.add_comm p d, Nat.add_comm p k, hhi, Nat.add_sub_add_right,
      show d + p - k = p + (d - k) by omega, cent_shift (by omega),
      Nat.add_comm k p, cent_shift hk', pow_add, ho.neg_one_pow]
    ring
  have choose_last {k : ℕ} (hk : k < p) :
      ((p - 1).choose k : ZMod p) = (-1) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_succ' (p - 1) k)
      rw [Nat.sub_add_cancel hp.one_le, (ZMod.natCast_eq_zero_iff _ _).2
        (hp.dvd_choose_self (by omega) hk), Nat.cast_add, ih (by omega)] at h
      rw [pow_succ]
      linear_combination -h
  let C : Matrix (Fin p) (Fin p) ℤ := fun i j => c (i.val + j.val)
  let D := C.map (Int.castRingHom (ZMod p))
  let T := D.submatrix id Fin.revPerm
  let a : ZMod p := (-1) ^ ((p - 1) / 2)
  have htri : T.IsUpperTriangular := fun i j hij => by
    change j.val < i.val at hij
    change (c (i.val + (Fin.rev j).val) : ZMod p) = 0
    rw [Fin.val_rev, show i.val + (p - (j.val + 1)) = p + (i.val - (j.val + 1)) by omega]
    exact cast_c_shift (by omega)
  have hdiag (i : Fin p) : T i i = a := by
    change (c (i.val + (Fin.rev i).val) : ZMod p) = a
    rw [Fin.val_rev, show i.val + (p - (i.val + 1)) = p - 1 by omega]
    let m := (p - 1) / 2
    have hm : 2 * m = p - 1 := by dsimp [m]; omega
    have hs : ((-1 : ZMod p) ^ m) ^ 2 = 1 := by rw [pow_right_comm]; simp
    unfold a
    rw [cast_c, sum_eq_single_of_mem m (mem_range.mpr (by omega))]
    · simp only [summand, show p - 1 - m = m by omega, cent, hm, choose_last (show m < p by omega), hs, mul_one]
      rw [mul_assoc, ← pow_two, hs, mul_one]
    · intro k hk hkm
      have := mem_range.mp hk
      unfold summand
      rcases lt_or_gt_of_ne hkm with h | h
      · rw [cent_zero (by omega : p - 1 - k < p) (by omega), mul_zero]
      · rw [cent_zero (by omega : k < p) (by omega), mul_zero, zero_mul]
  have hdet : T.det = a := by
    simp [Matrix.det_of_isUpperTriangular htri, hdiag, a]
  have hrev : (↑((Fin.revPerm : Equiv.Perm (Fin p)).sign : ℤ) : ZMod p) = a := by
    have hfix : Function.fixedPoints (Fin.revPerm (n := p)) = {(⟨p / 2, by omega⟩ : Fin p)} := by
      ext i
      change Fin.rev i = i ↔ i = _
      rw [← Fin.val_inj, ← Fin.val_inj, Fin.val_rev]
      dsimp only
      omega
    rw [Equiv.Perm.sign_of_pow_two_eq_one (by ext; simp [pow_two]), Fintype.card_fin,
      ← Nat.card_eq_fintype_card, hfix]
    simp [a]
  change C.det ≡ 1 [ZMOD p]
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  change D.det = 1
  rw [show T.det = _ from D.det_permute' _, hrev] at hdet
  exact mul_left_cancel₀ (show a ≠ 0 by simp [a]) (by simpa using hdet)

import OMAStatements.S_oeis_a217501

-- Reduction oeis-a217501.R2 of A217501: Primes of the form 2*n^2 + 78*n + 37.
-- Credit: @teamwong111

/-!
Write p = f n, M = 2^p - 1 and x = 3^((M-1)/p) modulo M.
If M is prime, 2 has order p, and x is also a p-th root of unity.
But the rectangle (2n+4) by (n+37) contains p+111 points. Two
products 2^i x^j must coincide. Distinct powers of 2 within a row
force a nonzero row difference a. Thus x^a is a short forward or
backward binary shift of 1. The two remaining questions concern the
size and the divisibility by powers of 2 of ordinary integer residues.
These bounds are sufficient conditions. No converse is assumed.
-/

namespace OMA.R_oeis_a217501_R2

open OMA.S_oeis_a217501 (f)

theorem short_relation {K : Type} [Field K] {p w h : ℕ} {u x : K}
    (hp : 0 < p) (hu : IsPrimitiveRoot u p) (hx : x ^ p = 1)
    (hw : w ≤ p) (hbox : p < w * h) :
    ∃ a b : ℕ, 0 < a ∧ a < h ∧ b < w ∧ (x ^ a = u ^ b ∨ x ^ a * u ^ b = 1) := by
  classical
  have u0 := hu.ne_zero hp.ne'
  have x0 : x ≠ 0 := by
    intro e
    rw [e, zero_pow hp.ne'] at hx
    exact zero_ne_one hx
  let g : Fin w × Fin h → ↥(Polynomial.nthRootsFinset p (1 : K)) :=
    fun ij => ⟨u ^ ij.1.val * x ^ ij.2.val, by
      apply (Polynomial.mem_nthRootsFinset hp _).2
      rw [mul_pow, pow_right_comm u, pow_right_comm x, hu.pow_eq_one, hx, one_pow,
        one_pow, one_mul]⟩
  obtain ⟨⟨i,j⟩, ⟨k,l⟩, hd, he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    rw [Fintype.card_coe, hu.card_nthRootsFinset, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    exact hbox)
  have eq : u ^ i.val * x ^ j.val = u ^ k.val * x ^ l.val := congrArg Subtype.val he
  have hjl : j.val ≠ l.val := by
    intro hval
    rw [hval] at eq
    have hik := hu.pow_inj (i.isLt.trans_le hw) (k.isLt.trans_le hw)
      (mul_right_cancel₀ (pow_ne_zero _ x0) eq)
    exact hd (Prod.ext (Fin.ext hik) (Fin.ext hval))
  clear he hd g
  wlog hj : l.val < j.val generalizing i j k l
  · exact this k l i j eq.symm (Ne.symm hjl) (by omega)
  have e : u ^ i.val * x ^ (j.val - l.val) = u ^ k.val := by
    apply mul_right_cancel₀ (pow_ne_zero l.val x0)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj.le, eq]
  rcases le_or_gt i.val k.val with hik | hki
  · refine ⟨j.val - l.val, k.val - i.val, by omega, by omega, by omega, Or.inl ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero i.val u0)
    rw [e, ← pow_add, Nat.add_sub_of_le hik]
  · refine ⟨j.val - l.val, i.val - k.val, by omega, by omega, by omega, Or.inr ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero k.val u0)
    rw [mul_comm (x ^ _), ← mul_assoc, ← pow_add, Nat.add_sub_of_le hki.le, e, mul_one]

/-- The integer residue exceeds the largest possible forward shift. -/
def H1 : Prop := ∀ n p : ℕ, p = f n → p.Prime → ∀ a : ℕ, 0 < a → a < n + 37 →
  let M := 2 ^ p - 1
  let x := (3 : ZMod M) ^ ((M - 1) / p)
  2 ^ (2 * n + 3) < (x ^ a).val

/-- The integer residue has a nonzero bit below the highest 2n+3 places. -/
def H2 : Prop := ∀ n p : ℕ, p = f n → p.Prime → ∀ a : ℕ, 0 < a → a < n + 37 →
  let M := 2 ^ p - 1
  let x := (3 : ZMod M) ^ ((M - 1) / p)
  ¬ 2 ^ (p - (2 * n + 3)) ∣ (x ^ a).val

theorem binary_val {p b : ℕ} (hp : 2 ≤ p) (hb : b < p) :
    ((2 : ZMod (2 ^ p - 1)) ^ b).val = 2 ^ b := by
  have lt : 2 ^ b < 2 ^ p - 1 := by
    by_cases h : b = 0
    · subst b
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hp
      norm_num at this ⊢
      omega
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ b by omega)
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show b + 1 ≤ p by omega)
    rw [pow_succ] at h₂
    omega
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.val_natCast_of_lt lt

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217501.main := by
  intro size bits n hp hm
  generalize hpn : f n = p at hp hm
  let M : ℕ := 2 ^ p - 1
  have hp3 : 3 ≤ p := by rw [← hpn]; unfold f; omega
  have hM : 3 < M := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hp3
    unfold M
    omega
  let : Fact p.Prime := ⟨hp⟩
  let : Fact M.Prime := ⟨hm⟩
  have nz (a : ℕ) (ha : 0 < a) (hlt : a < M) : (a : ZMod M) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.le_of_dvd ha h).not_gt hlt
  have h2 : (2 : ZMod M) ^ p = 1 := by
    have e : M + 1 = 2 ^ p := by unfold M at hM ⊢; omega
    have t := congrArg (fun a : ℕ => (a : ZMod M)) e
    simpa only [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one, Nat.cast_pow,
      Nat.cast_ofNat] using t.symm
  have u0 : (2 : ZMod M) ≠ 0 := by simpa using nz 2 (by decide) (by omega)
  have u1 : (2 : ZMod M) ≠ 1 := by
    rw [show (2 : ZMod M) = 1 + 1 by exact one_add_one_eq_two.symm]
    exact fun e => one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))
  have ord := orderOf_eq_prime h2 u1
  have hu : IsPrimitiveRoot (2 : ZMod M) p :=
    ord ▸ IsPrimitiveRoot.orderOf (2 : ZMod M)
  have hd : p ∣ M - 1 := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one u0)
  let x := (3 : ZMod M) ^ ((M - 1) / p)
  have hx : x ^ p = 1 := by
    unfold x
    rw [← pow_mul, Nat.div_mul_cancel hd]
    apply ZMod.pow_card_sub_one_eq_one
    simpa using nz 3 (by decide) hM
  have hw : 2 * n + 4 ≤ p := by rw [← hpn]; unfold f; omega
  have hbox : p < (2 * n + 4) * (n + 37) := by rw [← hpn]; unfold f; nlinarith
  obtain ⟨a, b, ha, ha', hb, e⟩ := short_relation hp.pos hu hx hw hbox
  have lower : 2 ^ (2 * n + 3) < (x ^ a).val := size n p hpn.symm hp a ha ha'
  have no_small (eq : x ^ a = 2 ^ b) : False := by
    rw [eq, binary_val hp.two_le (hb.trans_le hw)] at lower
    exact lower.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
  rcases e with e | e
  · exact no_small e
  by_cases hb0 : b = 0
  · rw [hb0, pow_zero, mul_one] at e
    exact no_small (by rw [hb0, pow_zero, e])
  have high : x ^ a = 2 ^ (p - b) := by
    apply mul_right_cancel₀ (pow_ne_zero b u0)
    rw [e, ← pow_add, Nat.sub_add_cancel (by omega), h2]
  have hdvd : 2 ^ (p - (2 * n + 3)) ∣ (x ^ a).val := by
    rw [high, binary_val hp.two_le (by omega)]
    exact pow_dvd_pow 2 (by omega)
  exact bits n p hpn.symm hp a ha ha' hdvd

end OMA.R_oeis_a217501_R2

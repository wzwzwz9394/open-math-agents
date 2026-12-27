import OMAReductions.R_oeis_a338095_R1_H2_R1
import Mathlib

-- Step oeis-a338095.R1.H2.R1.H1: every R ≡ 1 (mod 6) is v^2 + 6*u^2 + 3*w^2
-- Credit: @chrisneeley
-- Reuses ThreeSquares.caseE (Legendre's three-square theorem for m ≡ 2 (mod 4))
-- from proofs/oeis-a003679.R2.H1.lean (commit 8f28ef159670fc0b6fca72fc12a84ca132752313).

namespace ThreeSquares

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

/-- The symbol in the odd case: `δ = 1, 3 mod 8`, `δ ∣ 2 p + 1`. -/
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

end ThreeSquares

namespace OMA.P_oeis_a338095_R1_H2_R1_H1

private lemma sq_mod_four (t : ℤ) :
    (t % 2 = 0 ∧ t ^ 2 % 4 = 0) ∨ (t % 2 = 1 ∧ t ^ 2 % 4 = 1) := by
  have h : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases h with h0 | h1
  · left
    refine ⟨h0, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, t = 2 * k := ⟨t / 2, by omega⟩
    rw [hk]
    have : (2 * k) ^ 2 = 4 * (k ^ 2) := by ring
    omega
  · right
    refine ⟨h1, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, t = 2 * k + 1 := ⟨t / 2, by omega⟩
    rw [hk]
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega

private lemma sq_mod_three (t : ℤ) :
    (t % 3 = 0 ∧ t ^ 2 % 3 = 0) ∨ ((t % 3 = 1 ∨ t % 3 = 2) ∧ t ^ 2 % 3 = 1) := by
  have h : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases h with h0 | h1 | h2
  · left
    refine ⟨h0, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, t = 3 * k := ⟨t / 3, by omega⟩
    rw [hk]
    have : (3 * k) ^ 2 = 3 * (3 * k ^ 2) := by ring
    omega
  · right
    refine ⟨Or.inl h1, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, t = 3 * k + 1 := ⟨t / 3, by omega⟩
    rw [hk]
    have : (3 * k + 1) ^ 2 = 3 * (3 * k ^ 2 + 2 * k) + 1 := by ring
    omega
  · right
    refine ⟨Or.inr h2, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, t = 3 * k + 2 := ⟨t / 3, by omega⟩
    rw [hk]
    have : (3 * k + 2) ^ 2 = 3 * (3 * k ^ 2 + 4 * k + 1) + 1 := by ring
    omega

private lemma align_parity {x y z : ℤ} {R : ℕ} (hR : R % 6 = 1)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 2 * (R : ℤ)) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 2 * (R : ℤ) ∧
      a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 0 := by
  rcases sq_mod_four x with ⟨hx, hx4⟩ | ⟨hx, hx4⟩ <;>
  rcases sq_mod_four y with ⟨hy, hy4⟩ | ⟨hy, hy4⟩ <;>
  rcases sq_mod_four z with ⟨hz, hz4⟩ | ⟨hz, hz4⟩
  · omega
  · omega
  · omega
  · exact ⟨y, z, x, by linarith, hy, hz, hx⟩
  · omega
  · exact ⟨x, z, y, by linarith, hx, hz, hy⟩
  · exact ⟨x, y, z, h, hx, hy, hz⟩
  · omega

private lemma align_mod3 {a b c : ℤ} {R : ℕ} (hR : R % 6 = 1)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 2 * (R : ℤ))
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 0) :
    ∃ a' b' c' : ℤ, a' ^ 2 + b' ^ 2 + c' ^ 2 = 2 * (R : ℤ) ∧
      a' % 2 = 1 ∧ b' % 2 = 1 ∧ c' % 2 = 0 ∧ (a' + b' + c') % 3 = 0 := by
  by_cases h0 : (a + b + c) % 3 = 0
  · exact ⟨a, b, c, h, ha, hb, hc, h0⟩
  by_cases h1 : (-a + b + c) % 3 = 0
  · exact ⟨-a, b, c, by linarith [show (-a) ^ 2 = a ^ 2 by ring], by omega, hb, hc, h1⟩
  by_cases h2 : (a + (-b) + c) % 3 = 0
  · exact ⟨a, -b, c, by linarith [show (-b) ^ 2 = b ^ 2 by ring], ha, by omega, hc, h2⟩
  exfalso
  rcases sq_mod_three a with ⟨ha3, ha3s⟩ | ⟨ha3 | ha3, ha3s⟩ <;>
  rcases sq_mod_three b with ⟨hb3, hb3s⟩ | ⟨hb3 | hb3, hb3s⟩ <;>
  rcases sq_mod_three c with ⟨hc3, hc3s⟩ | ⟨hc3 | hc3, hc3s⟩ <;> omega

theorem main : OMA.R_oeis_a338095_R1_H2_R1.H1 := by
  intro R hR
  have h2R : (2 * R) % 4 = 2 := by omega
  obtain ⟨x, y, z, hxyz⟩ := ThreeSquares.caseE (2 * R) h2R
  have hxyz' : x ^ 2 + y ^ 2 + z ^ 2 = 2 * (R : ℤ) := by
    push_cast at hxyz; linarith
  obtain ⟨a, b, c, habc, ha2, hb2, hc2⟩ := align_parity hR hxyz'
  obtain ⟨a', b', c', hsq, ha', hb', hc', hmod3⟩ := align_mod3 hR habc ha2 hb2 hc2
  let V : ℤ := (a' - b') / 2
  let U : ℤ := (a' + b' + c') / 6
  let W : ℤ := (a' + b' - 2 * c') / 6
  have hV : 2 * V = a' - b' := by dsimp [V]; omega
  have hU : 6 * U = a' + b' + c' := by dsimp [U]; omega
  have hW : 6 * W = a' + b' - 2 * c' := by dsimp [W]; omega
  have hid : V ^ 2 + 6 * U ^ 2 + 3 * W ^ 2 = (R : ℤ) := by
    have h36 : 36 * (V ^ 2 + 6 * U ^ 2 + 3 * W ^ 2) = 36 * (R : ℤ) := by
      calc 36 * (V ^ 2 + 6 * U ^ 2 + 3 * W ^ 2)
          = 9 * (2 * V) ^ 2 + 6 * (6 * U) ^ 2 + 3 * (6 * W) ^ 2 := by ring
        _ = 9 * (a' - b') ^ 2 + 6 * (a' + b' + c') ^ 2 + 3 * (a' + b' - 2 * c') ^ 2 := by
            rw [hV, hU, hW]
        _ = 18 * (a' ^ 2 + b' ^ 2 + c' ^ 2) := by ring
        _ = 18 * (2 * (R : ℤ)) := by rw [hsq]
        _ = 36 * (R : ℤ) := by ring
    linarith
  refine ⟨V.natAbs, U.natAbs, W.natAbs, ?_⟩
  apply Int.natCast_inj.mp
  push_cast [Int.natCast_natAbs, sq_abs]
  linarith

end OMA.P_oeis_a338095_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a338095_R1_H2_R1.H1 :=
  OMA.P_oeis_a338095_R1_H2_R1_H1.main

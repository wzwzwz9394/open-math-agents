import OMAStatements.S_oeis_a214016
import Mathlib

-- Reduction oeis-a214016.R2 of A214016: Poulet numbers (2-pseudoprimes) of the form 7200*n^2 + 8820*n + 2701.
-- Credit: @teamwong111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a214016_R2

open OMA.S_oeis_a214016

-- The Aurifeuillean pair in the problem notes (Pampasgras) can be used
-- with a two-parameter family of Novák exponents. Only the auxiliary
-- number p = 2j+1 needs to be prime. Neither factor of the output does.

/-- On arbitrarily large boxes, more than T/4 of the candidates
have no prime factor at most p^(2/5). -/
def H1 : Prop := ∀ B : ℕ, ∃ T : ℕ, B < T ∧
    T < 4 * (((Finset.Ico T (2*T)) ×ˢ (Finset.Ico T (2*T))).filter fun uv =>
      let p := 2 * (9 * 9^uv.1 * 19^(2*uv.2)) + 1
      p^2 < p.minFac^5).card

/-- Eventually at most T/4 candidates have their least prime factor
in the interval (p^(2/5), p^(1/2)]. -/
def H2 : Prop := ∃ B : ℕ, ∀ T : ℕ, B < T →
    4 * (((Finset.Ico T (2*T)) ×ˢ (Finset.Ico T (2*T))).filter fun uv =>
      let p := 2 * (9 * 9^uv.1 * 19^(2*uv.2)) + 1
      p^2 < p.minFac^5 ∧ p.minFac^2 ≤ p).card ≤ T

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/OeisA212844.conjecture.R1.lean#L594-L604 (via LTS Wiki)
theorem novak_extension (m d : ℕ) (hm : 0 < m) (hn : m ∣ 2^m+1) (hd : d ∣ 2^m+1) :
    m*d ∣ 2^(m*d)+1 := by
  have he : Even (2^m : ℕ) := even_two.pow_of_ne_zero hm.ne'
  have ho := (he.add_one).of_dvd_nat hd
  have hn' : (m : ℤ) ∣ (2:ℤ)^m-(-1) := by
    rw [sub_neg_eq_add]; exact_mod_cast hn
  have hd' : (d : ℤ) ∣ (2:ℤ)^m-(-1) := by
    rw [sub_neg_eq_add]; exact_mod_cast hd
  have hprod := mul_dvd_mul (dvd_geom_sum₂_self hd') hn'
  rw [geom_sum₂_mul,ho.neg_one_pow,sub_neg_eq_add,← pow_mul,mul_comm (d : ℤ)] at hprod
  exact_mod_cast hprod

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/OeisA212844.conjecture.R1.lean#L606-L619 (via LTS Wiki)
theorem novak_ray (m d : ℕ) (hm : 0 < m) (hn : m ∣ 2^m+1) (hd : d ∣ 2^m+1) (j : ℕ) :
    m*d^j ∣ 2^(m*d^j)+1 := by
  have ho : Odd d := ((even_two.pow_of_ne_zero hm.ne' : Even (2^m : ℕ)).add_one).of_dvd_nat hd
  have hdpos : 0 < d := by obtain ⟨k,hk⟩ := ho; omega
  induction j with
  | zero => simpa using hn
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    apply novak_extension _ _ (Nat.mul_pos hm (pow_pos hdpos _)) ih
    apply hd.trans
    rw [pow_mul]
    have he := (ho.pow (n := j)).add_dvd_pow_add_pow ((2:ℤ)^m) 1
    simp only [one_pow] at he
    exact_mod_cast he

lemma grid_novak (u v : ℕ) :
    9 * 9^u * 19^(2*v) ∣ 2^(9 * 9^u * 19^(2*v)) + 1 := by
  have h := novak_ray 9 9 (by decide) (by decide) (by decide) u
  apply novak_ray _ 19 (by positivity) h _ (2*v)
  have ho : Odd (9^u : ℕ) := (by decide : Odd (9:ℕ)).pow
  have hd := ho.add_dvd_pow_add_pow ((2:ℤ)^9) 1
  rw [one_pow, ← pow_mul] at hd
  exact (show 19 ∣ 2^9 + 1 by decide).trans (by exact_mod_cast hd)

lemma grid_mod (u v : ℕ) : (9 * 9^u * 19^(2*v)) % 4 = 1 := by
  have ha : 9 ≡ 1 [MOD 4] := by decide
  have hb : 19^2 ≡ 1 [MOD 4] := by decide
  rw [pow_mul]
  change 9 * 9^u * (19^2)^v ≡ 1 [MOD 4]
  simpa only [one_pow, one_mul] using (ha.mul (ha.pow u)).mul (hb.pow v)

lemma euler_neg (j : ℕ) (hj : j % 4 = 1) (hp : (2*j+1).Prime) :
    2*j+1 ∣ 2^j+1 := by
  let p := 2*j+1
  have hp8 : p % 8 = 3 := by dsimp [p]; omega
  have : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hneg := (ZMod.pow_div_two_eq_neg_one_or_one p hn).resolve_left (by
    rw [← ZMod.euler_criterion p hn, ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
    omega)
  rw [show p/2 = j by dsimp [p]; omega] at hneg
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  rw [hneg, neg_add_cancel]

lemma left_factor (j : ℕ) : 2^(3*j) ≡ 1 [MOD (2^j)^2 + 2^j + 1] := by
  rw [mul_comm 3 j, pow_mul, Nat.modEq_iff_dvd]
  push_cast
  exact ⟨1 - (2:ℤ)^j, by ring⟩

lemma right_factor (j : ℕ) :
    2^(4*(2*j+1)) ≡ 1 [MOD 2*(2^j)^2 + 2*2^j + 1] := by
  rw [show 4*(2*j+1) = j*8+4 by omega, pow_add, pow_mul, Nat.modEq_iff_dvd]
  push_cast
  let x := (2:ℤ)^j
  exact ⟨(2*x^2 - 2*x + 1) * (1 - 4*x^4), by dsimp [x]; ring⟩

lemma period_dvd {d e m : ℕ} (hd : 2^d ≡ 1 [MOD m]) (he : d ∣ e) :
    2^e ≡ 1 [MOD m] := by
  obtain ⟨k, rfl⟩ := he
  rw [pow_mul]
  simpa only [one_pow] using hd.pow k

lemma pow_residue (j : ℕ) (hj : 5 ≤ j) (hr : j % 4 = 1) :
    2^j ≡ 32 [MOD 60] := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = 5 + 4*k := ⟨(j-5)/4, by omega⟩
  rw [pow_add, pow_mul]
  have h := ((show 2^4 ≡ 1 [MOD 15] by decide).pow k).mul_left' (2^5)
  simpa only [one_pow, mul_one, show (2:ℕ)^5 = 32 by decide] using h.of_dvd (by decide : 60 ∣ 2^5 * 15)

/-- A sufficient test involving only the exponent and its double plus one.
The two divisibility assumptions permit composite moduli. -/
lemma construct (j : ℕ) (hj : 5 ≤ j) (hr : j % 4 = 1)
    (hjx : j ∣ 2^j + 1) (hpx : 2*j+1 ∣ 2^j + 1) :
    ∃ m : ℕ, (IsPoulet m ∧ ∃ n : ℕ, m = quadratic n) ∧ j < m := by
  let x := 2^j
  let a := x^2 + x + 1
  let b := 2*x^2 + 2*x + 1
  have hx : j < x := Nat.lt_two_pow_self
  have ha : x < a := by dsimp [a]; omega
  have hb : 2*a = b+1 := by dsimp [a,b]; ring
  have hx60 := pow_residue j hj hr
  have ha60 : a % 60 = 37 := by
    have h := ((hx60.pow 2).add hx60).add_right 1
    exact h.trans (by decide : 32^2 + 32 + 1 ≡ 37 [MOD 60])
  let n := a/60
  have han : a = 60*n + 37 := by dsimp [n]; omega
  have hbn : b = 120*n + 73 := by omega
  have hcop : Nat.Coprime a b := by
    apply Nat.coprime_of_mul_modEq_one 2
    rw [mul_comm, hb, Nat.modulus_add_modEq_iff]
  have hprod : a*b-1 = x*(x+1)*(2*a+1) := by
    apply Nat.sub_eq_of_eq_add
    dsimp [a,b]
    ring
  have h3 : 3 ∣ 2*a+1 := by omega
  have h4 : 4 ∣ x := pow_dvd_pow 2 (show 2 ≤ j by omega)
  have d₁ : 3*j ∣ a*b-1 := by
    rw [hprod, mul_comm 3 j]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right hjx x) h3
  have d₂ : 4*(2*j+1) ∣ a*b-1 := by
    rw [hprod]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul h4 hpx) _
  have hm : j < a*b := lt_of_lt_of_le (hx.trans ha) (Nat.le_mul_of_pos_right a (by omega))
  refine ⟨a*b, ⟨⟨by omega, Nat.not_prime_mul (by omega) (by omega), ?_⟩, n, ?_⟩, hm⟩
  · exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨period_dvd (left_factor j) d₁, period_dvd (right_factor j) d₂⟩
  · rw [han, hbn]
    unfold quadratic
    ring

lemma grid_prime (h₁ : H1) (h₂ : H2) (B : ℕ) :
    ∃ u v : ℕ, B < u ∧ (2 * (9 * 9^u * 19^(2*v)) + 1).Prime := by
  obtain ⟨M, hM⟩ := h₂
  obtain ⟨T, hT, hR⟩ := h₁ (B+M)
  have hS := hM T (by omega)
  let box := (Finset.Ico T (2*T)) ×ˢ (Finset.Ico T (2*T))
  let f := fun uv : ℕ × ℕ => 2 * (9 * 9^uv.1 * 19^(2*uv.2)) + 1
  let R := box.filter fun uv => (f uv)^2 < (f uv).minFac^5
  let S := box.filter fun uv => (f uv)^2 < (f uv).minFac^5 ∧ (f uv).minFac^2 ≤ f uv
  have hns : ¬ R ⊆ S := by
    intro h
    exact (not_le.mpr hR) ((Nat.mul_le_mul_left 4 (Finset.card_le_card h)).trans hS)
  obtain ⟨uv, hu, hv⟩ := Finset.not_subset.mp hns
  obtain ⟨hbox, hl⟩ := Finset.mem_filter.mp hu
  have hlo := (Finset.mem_Ico.mp (Finset.mem_product.mp hbox).1).1
  refine ⟨uv.1, uv.2, by omega, ?_⟩
  change (f uv).Prime
  by_contra hn
  exact hv (Finset.mem_filter.mpr ⟨hbox, hl, Nat.minFac_sq_le_self (by dsimp [f]; positivity) hn⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214016.main := by
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨u, v, hu, hp⟩ := grid_prime h₁ h₂ (B+5)
  let j := 9 * 9^u * 19^(2*v)
  have huj : u < j := by
    calc
      u < 2^u := Nat.lt_two_pow_self
      _ ≤ 9^u := Nat.pow_le_pow_left (by decide) u
      _ ≤ 9 * 9^u := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ j := Nat.le_mul_of_pos_right _ (by positivity)
  have hr := grid_mod u v
  obtain ⟨m, hm, hlarge⟩ := construct j (by omega) hr (grid_novak u v) (euler_neg j hr hp)
  exact ⟨m, hm, by omega⟩

end OMA.R_oeis_a214016_R2

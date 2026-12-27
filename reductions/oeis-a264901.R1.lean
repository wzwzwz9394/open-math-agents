import OMAStatements.S_oeis_a264901

-- Reduction oeis-a264901.R1 of A264901: Sorted powers C^z = A^x + B^y with all positive integers and x,y,z > 2, with multiplicity.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The statement is equivalent to Catalan's conjecture (Mihailescu's theorem) for exponents at least 3:
if `A ^ x + 1 = C ^ z` with `x, z > 2`, then `B = 1` and every `y > x` give infinitely many
representations of one value, and a monotone `a : ℕ+ → ℕ` cannot have an infinite fibre while
`2 ^ (n + 1) = 2 ^ n + 2 ^ n` gives representations of arbitrarily large values.

`main` proves everything else unconditionally:
* every `representations m` is finite once unit summands are excluded (all six coordinates are `≤ m`),
  and representations exist for arbitrarily large `m`;
* the sorted enumeration with multiplicity (invert the cumulative counts `S m = ∑ j < m, #reps j`;
  the fibre of `m` is the block `(S m, S (m + 1)]`);
* reduction of the exponents to `{4} ∪ {odd primes}` and the equal-exponent case `u ^ d + 1 ≠ v ^ d`;
* fourth power on the left: V. A. Lebesgue's theorem `X ^ 2 + 1 ≠ Y ^ p` (`X > 0`, `p` odd prime),
  proved in Gaussian integers (`X + i = z ^ p`, imaginary part, 2-adic valuation of the binomial sum);
* fourth power on the right, `u ^ p + 1 ≠ v ^ 4`: for `v` even the coprime factors `v ^ 2 ∓ 1` give
  Lebesgue again; for `v = 2a + 1`, `u ^ p = (a ^ 2 + (a + 1) ^ 2) * 8 a (a + 1)` with coprime factors,
  so `v ^ 2 + 1 = 2 c ^ p`, and Stormer's theorem (`x ^ 2 + 1 = 2 y ^ p`, `p` odd prime, forces `x = 1`;
  Gaussian integers, `z + i ^ p * conj z ∣ 1 + i`, then a 2-adic argument) gives `v = 1`.

What is left is the core of Catalan's conjecture, split as in its classical proof:
* `H1`: Cassels' divisibility theorem for `u ^ p + 1 = v ^ q` (distinct odd primes);
* `H2`: Mihailescu's theorem for distinct odd prime exponents, given the Cassels divisibilities.
-/

namespace OMA.R_oeis_a264901_R1

open OMA.S_oeis_a264901

/-- Cassels (1960): if `u ^ p + 1 = v ^ q` with distinct odd primes `p, q`, then `p ∣ v` and `q ∣ u`. -/
def H1 : Prop :=
  ∀ u v p q : ℕ, 2 ≤ u → p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
    u ^ p + 1 = v ^ q → p ∣ v ∧ q ∣ u

/-- Mihailescu (2002), given the Cassels divisibilities: two powers with distinct odd prime
exponents are never consecutive. -/
def H2 : Prop :=
  ∀ u v p q : ℕ, 2 ≤ u → p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
    p ∣ v → q ∣ u → u ^ p + 1 ≠ v ^ q

section Helpers

private theorem stm_two_pow_le (j k : ℕ) (h : 2^j ∣ (k+3)*(k+2)) : j ≤ k + 1 := by
  have hle : 2^j ≤ k + 3 := by
    rcases Nat.even_or_odd (k+2) with he | ho
    · have ho3 : Odd (k+3) := by
        obtain ⟨r, hr⟩ := he; exact ⟨r, by omega⟩
      have hc : Nat.Coprime (2^j) (k+3) := Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr ho3)
      have := hc.dvd_of_dvd_mul_left h
      have := Nat.le_of_dvd (by omega) this
      omega
    · have hc : Nat.Coprime (2^j) (k+2) := Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr ho)
      have := hc.dvd_of_dvd_mul_right h
      exact Nat.le_of_dvd (by omega) this
  have h2 : k + 3 < 2^(k+2) := by
    have := (Nat.lt_two_pow_self (n := k))
    rw [pow_add]; omega
  have : 2^j < 2^(k+2) := lt_of_le_of_lt hle h2
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
  omega

private theorem stm_term_dvd (n K k D : ℕ) (hC : (n+2).choose 2 = 2^K * D) :
    2^(K+1) ∣ (n+2).choose (k+3) * 2^(k+1) := by
  have h1 : (n+1+1) * (n+1).choose (k+2) = (n+1+1).choose (k+2+1) * (k+2+1) :=
    Nat.add_one_mul_choose_eq (n+1) (k+2)
  have h2 : (n+1) * n.choose (k+1) = (n+1).choose (k+1+1) * (k+1+1) :=
    Nat.add_one_mul_choose_eq n (k+1)
  have h3 : (n+1+1) * (n+1).choose 1 = (n+1+1).choose (1+1) * (1+1) :=
    Nat.add_one_mul_choose_eq (n+1) 1
  rw [Nat.choose_one_right] at h3
  have key : (n+2).choose (k+3) * ((k+3)*(k+2)) = 2^(K+1) * (D * n.choose (k+1)) := by
    calc (n+2).choose (k+3) * ((k+3)*(k+2))
        = ((n+1+1).choose (k+2+1) * (k+2+1)) * (k+2) := by ring
      _ = (n+2) * ((n+1).choose (k+1+1) * (k+1+1)) := by rw [← h1]; ring
      _ = ((n+1+1) * (n+1)) * n.choose (k+1) := by rw [← h2]; ring
      _ = 2^(K+1) * (D * n.choose (k+1)) := by
          rw [h3, show 1 + 1 = 2 by rfl, hC, pow_succ]; ring
  obtain ⟨j, o, ho, hjo⟩ := Nat.exists_eq_two_pow_mul_odd (n := (k+3)*(k+2)) (by positivity)
  have hj : j ≤ k + 1 := stm_two_pow_le j k ⟨o, hjo⟩
  rw [hjo] at key
  have e : 2^j * (o * ((n+2).choose (k+3) * 2^(k+1)))
      = 2^j * (2^(K+1) * (2^(k+1-j) * (D * n.choose (k+1)))) := by
    have : (2:ℕ)^(k+1) = 2^j * 2^(k+1-j) := by rw [← pow_add]; congr 1; omega
    calc 2^j * (o * ((n+2).choose (k+3) * 2^(k+1)))
        = ((n+2).choose (k+3) * (2^j * o)) * 2^(k+1) := by ring
      _ = 2^(K+1) * (D * n.choose (k+1)) * (2^j * 2^(k+1-j)) := by rw [key, this]
      _ = _ := by ring
  have e2 := Nat.eq_of_mul_eq_mul_left (by positivity) e
  have hd : 2^(K+1) ∣ o * ((n+2).choose (k+3) * 2^(k+1)) := ⟨_, e2⟩
  exact (Nat.Coprime.pow_left (K+1) (Nat.coprime_two_left.mpr ho)).dvd_of_dvd_mul_left hd

private theorem stm_int_core (P d c2 D N L1 ε σ : ℤ) (K : ℕ) (hP : Odd P) (hD : Odd D)
    (hc : c2 = 2^K * D) (hε : ε = 1 ∨ ε = -1) (hL : L1 = 0 ∨ L1 = 2 ∨ L1 = -2)
    (hσ : σ = 1 ∨ σ = -1)
    (h : ε + 2*P*d*L1 + 8*d^2*(σ*c2 + 2^(K+1)*N) = 1) : d = 0 := by
  set M := σ*c2 + 2^(K+1)*N with hMdef
  have hM : M ≠ 0 := by
    have : M = 2^K * (σ*D + 2*N) := by rw [hMdef, hc, pow_succ]; ring
    rw [this]
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    obtain ⟨r, hr⟩ := hD
    rcases hσ with rfl | rfl <;> omega
  obtain ⟨r, hr⟩ := hP
  rcases hε with rfl | rfl
  · rcases hL with rfl | rfl | rfl
    · have : 8 * (d^2 * M) = 0 := by linear_combination h
      have : d^2 * M = 0 := by omega
      rcases mul_eq_zero.mp this with h0 | h0
      · exact pow_eq_zero_iff (by norm_num) |>.mp h0
      · exact absurd h0 hM
    · have : 4 * (d * (P + 2 * d * M)) = 0 := by linear_combination h
      have : d * (P + 2 * d * M) = 0 := by omega
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · exfalso
        have : P = -2 * (d * M) := by linear_combination h0
        generalize d * M = X at this
        omega
    · have : 4 * (d * (-P + 2 * d * M)) = 0 := by linear_combination h
      have : d * (-P + 2 * d * M) = 0 := by omega
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · exfalso
        have : P = 2 * (d * M) := by linear_combination -h0
        generalize d * M = X at this
        omega
  · exfalso
    rcases hL with rfl | rfl | rfl
    · have : 4 * (2 * (d^2 * M)) = 2 := by linear_combination h
      generalize d^2 * M = X at this
      omega
    · have : 4 * (P * d + 2 * (d^2 * M)) = 2 := by linear_combination h
      generalize d^2 * M = X at this
      generalize P * d = X' at this
      omega
    · have : 4 * (-(P * d) + 2 * (d^2 * M)) = 2 := by linear_combination h
      generalize d^2 * M = X at this
      generalize P * d = X' at this
      omega

private theorem stm_one_add_pow {R : Type*} [CommRing R] (Y : R) (n : ℕ) :
    (1 + Y)^(n+2) = 1 + ((n+2 : ℕ) : R) * Y + Y^2 * (((n+2).choose 2 : ℕ)
      + ∑ k ∈ Finset.range n, ((n+2).choose (k+3) : R) * Y^(k+1)) := by
  rw [add_comm (1:R) Y, add_pow]
  simp only [one_pow, mul_one]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have hs : ∑ k ∈ Finset.range n, Y ^ (k + 1 + 1 + 1) * ((n+2).choose (k + 1 + 1 + 1) : R)
      = Y^2 * ∑ k ∈ Finset.range n, ((n+2).choose (k+3) : R) * Y^(k+1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hs]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, zero_add]
  push_cast
  ring

private theorem stm_unit_cases (a b : ℤ) (h : a*a + b*b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg (a - 1), mul_self_nonneg (a + 1), mul_self_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg (b - 1), mul_self_nonneg (b + 1), mul_self_nonneg a]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> simp_all

private theorem stm_two_cases (e f : ℤ) (h : e*e + f*f = 2) : (e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) := by
  have he : -1 ≤ e ∧ e ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg (e - 1), mul_self_nonneg (e + 1), mul_self_nonneg f]
  have hf : -1 ≤ f ∧ f ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg (f - 1), mul_self_nonneg (f + 1), mul_self_nonneg e]
  obtain ⟨ha1, ha2⟩ := he
  obtain ⟨hb1, hb2⟩ := hf
  interval_cases e <;> interval_cases f <;> simp_all

private theorem stm_core (n : ℕ) (hn : Odd n) (v η : GaussianInt) (hv : v.norm = 1) (hη : η.norm = 2)
    (d : ℤ) (h : (v * (1 + 2*(d:GaussianInt)*η)^(n+2)).re
      + (v * (1 + 2*(d:GaussianInt)*η)^(n+2)).im = 1) : d = 0 := by
  obtain ⟨K, D, hDodd, hC⟩ := Nat.exists_eq_two_pow_mul_odd (n := (n+2).choose 2)
    (Nat.choose_pos (by omega)).ne'
  have hdiv : (((2^(K+1) : ℤ)) : GaussianInt) ∣
      ∑ k ∈ Finset.range n, ((n+2).choose (k+3) : GaussianInt) * (2*(d:GaussianInt)*η)^(k+1) := by
    apply Finset.dvd_sum
    intro k _
    obtain ⟨c, hc⟩ := stm_term_dvd n K k D hC
    refine ⟨(c:GaussianInt) * ((d:GaussianInt)*η)^(k+1), ?_⟩
    have hc' : ((n+2).choose (k+3) : GaussianInt) * 2^(k+1)
        = (((2^(K+1) : ℤ)) : GaussianInt) * c := by
      have := congrArg (Nat.cast : ℕ → GaussianInt) hc
      push_cast at this ⊢
      exact this
    calc ((n+2).choose (k+3) : GaussianInt) * (2*(d:GaussianInt)*η)^(k+1)
        = (((n+2).choose (k+3) : GaussianInt) * 2^(k+1)) * ((d:GaussianInt)*η)^(k+1) := by ring
      _ = _ := by rw [hc']; ring
  obtain ⟨G, hG⟩ := hdiv
  have hm : v * (1 + 2*(d:GaussianInt)*η)^(n+2)
      = v + ((2*((n:ℤ)+2)*d : ℤ) : GaussianInt) * (v*η)
      + ((4*d^2 : ℤ) : GaussianInt) * (v*η^2*((((n+2).choose 2 : ℤ) : GaussianInt)
        + (((2^(K+1) : ℤ)) : GaussianInt) * G)) := by
    rw [stm_one_add_pow, hG]
    push_cast
    ring
  rw [hm] at h
  obtain ⟨a, b⟩ := v
  obtain ⟨e, f⟩ := η
  obtain ⟨g1, g2⟩ := G
  rw [Zsqrtd.norm_def] at hv hη
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast,
    Zsqrtd.im_intCast, pow_two] at h hv hη
  have key : ∀ ε L1 σ N : ℤ, (ε = 1 ∨ ε = -1) ∧ (L1 = 0 ∨ L1 = 2 ∨ L1 = -2) ∧ (σ = 1 ∨ σ = -1) ∧
      ε + 2*((n:ℤ)+2)*d*L1 + 8*d^2*(σ*((n+2).choose 2 : ℤ) + 2^(K+1)*N) = 1 → d = 0 := by
    intro ε L1 σ N ⟨h1, h2, h3, h4⟩
    refine stm_int_core ((n:ℤ)+2) d ((n+2).choose 2 : ℤ) D N L1 ε σ K ?_ ?_ ?_ h1 h2 h3 h4
    · obtain ⟨r, hr⟩ := hn; exact ⟨r+1, by push_cast [hr]; ring⟩
    · exact_mod_cast hDodd
    · exact_mod_cast hC
  apply key (a + b) (a*(e+f) + b*(e-f)) (e*f*(a-b)) (e*f*((a-b)*g1 - (a+b)*g2))
  have hv' : a * a + b * b = 1 := by linarith
  have hη' : e * e + f * f = 2 := by linarith
  have hab := stm_unit_cases a b hv'
  have hef := stm_two_cases e f hη'
  have he1 : e * e = 1 := by rcases hef.1 with rfl | rfl <;> norm_num
  have hf1 : f * f = 1 := by rcases hef.2 with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hef with ⟨rfl | rfl, rfl | rfl⟩ <;> norm_num
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hef with ⟨rfl | rfl, rfl | rfl⟩ <;> norm_num
  · set c2 : ℤ := ((n+2).choose 2 : ℤ)
    set T : ℤ := 2^(K+1)
    linear_combination h - 4*d^2*(a*(c2 + T*g1) - b*(T*g2) + a*(T*g2) + b*(c2 + T*g1)) * (he1 - hf1)

private theorem stm_norm_pow (z : GaussianInt) (n : ℕ) : (z^n).norm = z.norm^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

private theorem stm_unit_pow_four (W : GaussianInt) (hW : IsUnit W) : W^4 = 1 := by
  have h := Zsqrtd.norm_eq_one_iff.mpr hW
  rw [Zsqrtd.norm_def] at h
  obtain ⟨r, s⟩ := W
  simp only at h
  have h1 : r * r + s * s = 1 := by
    have : 0 ≤ r * r + s * s := by nlinarith [mul_self_nonneg r, mul_self_nonneg s]
    have h' : (r * r + s * s).natAbs = 1 := by rw [← h]; ring_nf
    rcases Int.natAbs_eq_iff.mp h' with h2 | h2 <;> push_cast at h2 <;> linarith
  rcases stm_unit_cases r s h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem stm_finish (m u : ℕ) (hu : 1 ≤ u) (z u0 η : GaussianInt) (d : ℤ)
    (hzp : z^(2*u+1) = ⟨(m:ℤ)+1, -(m:ℤ)⟩) (hz : z = u0 * (1 + 2*(d:GaussianInt)*η))
    (hu0 : u0.norm = 1) (hη : η.norm = 2) : m = 0 := by
  have hd : d = 0 := by
    apply stm_core (2*u-1) ⟨u-1, by omega⟩ (u0^(2*u+1)) η (by rw [stm_norm_pow, hu0, one_pow]) hη d
    rw [show 2*u-1+2 = 2*u+1 by omega, ← mul_pow, ← hz, hzp]
    simp
  subst hd
  have hz1 : z = u0 := by rw [hz]; simp
  have hn := congrArg Zsqrtd.norm hzp
  rw [stm_norm_pow, hz1, hu0, one_pow, Zsqrtd.norm_def] at hn
  simp only at hn
  have : (m:ℤ) * m = 0 := by nlinarith
  have : (m:ℤ) = 0 := by simpa using this
  exact_mod_cast this

private theorem stormer (x y p : ℕ) (hp : p.Prime) (hodd : Odd p) (h : x ^ 2 + 1 = 2 * y ^ p) : x = 1 := by
  obtain ⟨u, rfl⟩ := hodd
  have hu : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · subst h0; exact absurd hp (by norm_num)
    · exact h0
  have hxo : Odd x := by
    rcases Nat.even_or_odd x with ⟨k, rfl⟩ | hx
    · exfalso
      have e : (k+k)^2 + 1 = 4*(k*k) + 1 := by ring
      rw [e] at h
      generalize y^(2*u+1) = Y at h
      generalize k*k = Q at h
      omega
    · exact hx
  obtain ⟨m, rfl⟩ := hxo
  suffices hm : m = 0 by omega
  have hv : ((m:ℤ)+1)^2 + (m:ℤ)^2 = (y:ℤ)^(2*u+1) := by
    have h' : ((2*m+1 : ℕ) : ℤ)^2 + 1 = 2 * (y:ℤ)^(2*u+1) := by exact_mod_cast h
    push_cast at h'
    linarith
  set β : GaussianInt := ⟨(m:ℤ)+1, -(m:ℤ)⟩ with hβdef
  have hβ : β * star β = (y : GaussianInt)^(2*u+1) := by
    have hv3 : (y : GaussianInt) ^ (2*u+1) = ((y ^ (2*u+1) : ℕ) : GaussianInt) := by push_cast; ring
    rw [hv3]
    ext <;> simp only [hβdef, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star,
      Zsqrtd.re_natCast, Zsqrtd.im_natCast] <;> push_cast <;>
      first | linear_combination hv | linear_combination -hv | ring
  have hcop : IsCoprime β (star β) := by
    refine ⟨⟨(m : ℤ) + 1 - m * (m + 1), (m : ℤ) + m * (m + 1)⟩,
      ⟨-(m * (m + 1) : ℤ), -(m * (m + 1) : ℤ)⟩, ?_⟩
    ext <;> simp [hβdef, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  obtain ⟨d0, w, hw⟩ := exists_associated_pow_of_mul_eq_pow' hcop hβ
  set W : GaussianInt := (w : GaussianInt)
  have hW4 : W^4 = 1 := stm_unit_pow_four W w.isUnit
  set z : GaussianInt := d0 * W^(2*u+1) with hz
  have hzp : z^(2*u+1) = β := by
    rw [hz, mul_pow, ← pow_mul W, show (2*u+1)*(2*u+1) = 4*(u^2+u) + 1 by ring, pow_succ W,
      pow_mul W, hW4, one_pow, one_mul, hw]
  have hstar : star z ^ (2*u+1) = star β := by rw [← star_pow, hzp]
  have hi4 : (⟨0,1⟩ : GaussianInt)^4 = 1 := by rfl
  set J : GaussianInt := (⟨0,1⟩ : GaussianInt)^(2*u+1) with hJ
  have hJp : J^(2*u+1) = ⟨0,1⟩ := by
    rw [hJ, ← pow_mul, show (2*u+1)*(2*u+1) = 4*(u^2+u)+1 by ring, pow_succ, pow_mul, hi4,
      one_pow, one_mul]
  have hdvd := Odd.add_dvd_pow_add_pow z (J * star z) (n := 2*u+1) ⟨u, rfl⟩
  rw [hzp, mul_pow J (star z), hJp, hstar] at hdvd
  have hsum : β + ⟨0,1⟩ * star β = ⟨1,1⟩ := by ext <;> simp [hβdef]
  rw [hsum] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hJζ : ∃ ζ : ℤ, (ζ = 1 ∨ ζ = -1) ∧ J = ⟨0, ζ⟩ := by
    rcases Nat.even_or_odd u with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hJ, show 2*u+1 = 4*r+1 by omega, pow_succ, pow_mul, hi4, one_pow, one_mul]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [hJ, show 2*u+1 = 4*r+3 by omega, pow_add, pow_mul, hi4, one_pow, one_mul]
      rfl
  obtain ⟨ζ, hζ, hJe⟩ := hJζ
  set s := z.re with hs
  set t := z.im with ht
  have hzst : z = ⟨s, t⟩ := rfl
  rw [hJe] at hq
  have hn := congrArg Zsqrtd.norm hq
  rw [Zsqrtd.norm_mul] at hn
  have hr2 : (s + ζ*t)^2 = 1 := by
    have e1 : Zsqrtd.norm (⟨1,1⟩ : GaussianInt) = 2 := by rw [Zsqrtd.norm_def]; norm_num
    have e2 : Zsqrtd.norm (z + ⟨0,ζ⟩ * star z) = 2*(s+ζ*t)^2 := by
      rw [Zsqrtd.norm_def]
      simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star,
        Zsqrtd.im_star]
      rcases hζ with rfl | rfl <;> ring
    have e3 : q.norm = q.re*q.re + q.im*q.im := by rw [Zsqrtd.norm_def]; ring
    rw [e1, e2, e3] at hn
    have : (s+ζ*t)^2 * (q.re*q.re + q.im*q.im) = 1 := by linarith
    exact Int.eq_one_of_mul_eq_one_right (sq_nonneg _) this
  obtain ⟨r, hr', hr⟩ : ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ s + ζ*t = r := by
    have : (s + ζ*t - 1) * (s + ζ*t + 1) = 0 := by linear_combination hr2
    rcases mul_eq_zero.mp this with h0 | h0
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  rcases Int.even_or_odd s with ⟨d, hd⟩ | hso
  · refine stm_finish m u hu z ⟨0, ζ*r⟩ ⟨-r, -ζ*r⟩ d hzp ?_ ?_ ?_
    · rw [hzst]
      ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add,
        Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_intCast, Zsqrtd.im_intCast, Zsqrtd.re_ofNat,
        Zsqrtd.im_ofNat, Nat.cast_ofNat] <;>
        rcases hζ with rfl | rfl <;> rcases hr' with rfl | rfl <;> linarith
    · rw [Zsqrtd.norm_def]
      rcases hζ with rfl | rfl <;> rcases hr' with rfl | rfl <;> norm_num
    · rw [Zsqrtd.norm_def]
      rcases hζ with rfl | rfl <;> rcases hr' with rfl | rfl <;> norm_num
  · obtain ⟨d, hd⟩ : Even t := by
      rcases Int.even_or_odd t with he | hto
      · exact he
      · exfalso
        obtain ⟨a1, ha1⟩ := hso
        obtain ⟨a2, ha2⟩ := hto
        rcases hζ with rfl | rfl <;> rcases hr' with rfl | rfl <;> omega
    refine stm_finish m u hu z ⟨r, 0⟩ ⟨-ζ*r, r⟩ d hzp ?_ ?_ ?_
    · rw [hzst]
      ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add,
        Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_intCast, Zsqrtd.im_intCast, Zsqrtd.re_ofNat,
        Zsqrtd.im_ofNat, Nat.cast_ofNat] <;>
        rcases hζ with rfl | rfl <;> rcases hr' with rfl | rfl <;> linarith
    · rw [Zsqrtd.norm_def]
      rcases hζ with rfl | rfl <;> rcases hr' with rfl | rfl <;> norm_num
    · rw [Zsqrtd.norm_def]
      rcases hζ with rfl | rfl <;> rcases hr' with rfl | rfl <;> norm_num

private theorem leb_choose_two_mul (n : ℕ) : (2*n).choose 2 = n * (2*n-1) := by
  rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]

private theorem leb_isCoprime_two_pow_odd (k : ℕ) (w : ℤ) (hw : Odd w) : IsCoprime ((2:ℤ)^k) w := by
  apply IsCoprime.pow_left
  obtain ⟨t, rfl⟩ := hw
  exact ⟨-t, 1, by ring⟩

private theorem leb_term_dvd (u K : ℕ) (c D' : ℤ)
    (hDdef : (2:ℤ)^K * D' = ((2*u+1).choose 2 : ℤ) * (2*c)^2) (m : ℕ) :
    (2:ℤ)^(K+1) ∣ ((2*u+1).choose (2*(m+2)) : ℤ) * (-(2*c)^2)^(m+2) := by
  have hch : (2*u+1).choose (2*(m+2)) * ((m+2)*(2*m+3))
      = (2*u+1).choose 2 * (2*u+1-2).choose (2*(m+2)-2) := by
    have := leb_choose_two_mul (m+2)
    rw [show 2*(m+2)-1 = 2*m+3 by omega] at this
    rw [← this, Nat.choose_mul (by omega)]
  have hcast : ((2*u+1).choose (2*(m+2)) : ℤ) * (((m:ℤ)+2)*(2*(m:ℤ)+3))
      = ((2*u+1).choose 2 : ℤ) * ((2*u+1-2).choose (2*(m+2)-2) : ℤ) := by
    exact_mod_cast hch
  set T : ℤ := ((2*u+1).choose (2*(m+2)) : ℤ) * (-(2*c)^2)^(m+2) with hT
  set C' : ℤ := ((2*u+1-2).choose (2*(m+2)-2) : ℤ)
  have hY : (-(2*c)^2)^(m+2) = -(2*c)^2 * (4^(m+1) * (-c^2)^(m+1)) := by
    rw [show (-(2*c)^2) = 4 * (-c^2) by ring, mul_pow]; ring
  have hA : (((m:ℤ)+2)*(2*(m:ℤ)+3)) * T = 2^(K + (2*m+2)) * (-(D' * C' * (-c^2)^(m+1))) := by
    rw [hT, hY, pow_add (2:ℤ) K (2*m+2),
      show (2:ℤ)^(2*m+2) = 4^(m+1) by rw [show 2*m+2 = 2*(m+1) by ring, pow_mul]; norm_num]
    linear_combination (-(2*c)^2 * (4^(m+1) * (-c^2)^(m+1))) * hcast
      + (C' * 4^(m+1) * (-c^2)^(m+1)) * hDdef
  obtain ⟨j, o, ho, hno⟩ := Nat.exists_eq_two_pow_mul_odd (n := m+2) (by omega)
  have hj : j ≤ m + 1 := by
    have h1 : 2^j ≤ m+2 := by rw [hno]; exact Nat.le_mul_of_pos_right _ ho.pos
    have h2 : m+2 < 2^(m+2) := Nat.lt_two_pow_self
    have : j < m+2 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h1 h2)
    omega
  have hnoZ : ((m:ℤ)+2) = 2^j * (o:ℤ) := by exact_mod_cast hno
  obtain ⟨e, he⟩ : ∃ e, K + (2*m+2) = j + e := ⟨K + (2*m+2) - j, by omega⟩
  have hB : (2:ℤ)^j * (((o:ℤ) * (2*(m:ℤ)+3)) * T)
      = (2:ℤ)^j * (2^e * (-(D' * C' * (-c^2)^(m+1)))) := by
    rw [show ∀ X : ℤ, (2:ℤ)^j * (2^e * X) = 2^(j+e) * X from fun X => by ring, ← he, ← hA, hnoZ]
    ring
  have hB' := mul_left_cancel₀ (pow_ne_zero j (by norm_num : (2:ℤ) ≠ 0)) hB
  have hdv : (2:ℤ)^(K+1) ∣ ((o:ℤ) * (2*(m:ℤ)+3)) * T := by
    rw [hB']
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
  have hodd : Odd ((o:ℤ) * (2*(m:ℤ)+3)) := by
    apply Odd.mul
    · exact_mod_cast ho
    · exact ⟨m+1, by ring⟩
  exact (leb_isCoprime_two_pow_odd (K+1) _ hodd).dvd_of_dvd_mul_left hdv

private theorem leb_sum_sq_ne_one (u : ℕ) (hu : 1 ≤ u) (a : ℤ) (ha : Even a) (ha0 : a ≠ 0) :
    (∑ m ∈ Finset.range (u+1), ((2*u+1).choose (2*m) : ℤ) * (-a^2)^m) ^ 2 ≠ 1 := by
  obtain ⟨c, rfl⟩ := ha
  rw [show c + c = 2 * c by ring] at ha0 ⊢
  have hc0 : c ≠ 0 := by rintro rfl; simp at ha0
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u-1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, mul_one, pow_one, mul_zero, Nat.choose_zero_right, pow_zero, Nat.cast_one]
  set E := ∑ m ∈ Finset.range v, ((2*(v+1)+1).choose (2*(m+1+1)) : ℤ) * (-(2*c)^2)^(m+1+1)
  set D : ℤ := ((2*(v+1)+1).choose 2 : ℤ) * (2*c)^2 with hD
  have hD0 : D ≠ 0 := by
    have : 0 < (2*(v+1)+1).choose 2 := Nat.choose_pos (by omega)
    have : (0:ℤ) < ((2*(v+1)+1).choose 2 : ℤ) := by exact_mod_cast this
    positivity
  obtain ⟨K, r, hr, hDr⟩ := Nat.exists_eq_two_pow_mul_odd (n := D.natAbs) (by simpa using hD0)
  have hKD : ((2^K : ℕ) : ℤ) ∣ D := by
    rw [Int.natCast_dvd]; rw [hDr]; exact Dvd.intro _ rfl
  obtain ⟨D', hD'⟩ := hKD
  push_cast at hD'
  have hE : (2:ℤ)^(K+1) ∣ E := by
    apply Finset.dvd_sum
    intro m _
    exact leb_term_dvd (v+1) K c D' (by rw [← hD', hD]) m
  have h4E : (4:ℤ) ∣ E := by
    apply Finset.dvd_sum
    intro m _
    apply Dvd.dvd.mul_left
    rw [pow_succ]
    exact Dvd.dvd.mul_left ⟨-c^2, by ring⟩ _
  have h4D : (4:ℤ) ∣ D := ⟨((2*(v+1)+1).choose 2 : ℤ) * c^2, by rw [hD]; ring⟩
  have hm1 : ((2*(v+1)+1).choose 2 : ℤ) * (-(2*c)^2) = -D := by rw [hD]; ring
  rw [hm1]
  intro hsq
  rcases mul_self_eq_one_iff.mp (show (E + -D + 1) * (E + -D + 1) = 1 by rw [← sq]; exact hsq) with h | h
  · have hED : E = D := by linarith
    rw [hED] at hE
    have h2 : 2^(K+1) ∣ D.natAbs := by
      have := Int.natCast_dvd.mp (show ((2^(K+1) : ℕ) : ℤ) ∣ D by exact_mod_cast hE)
      exact this
    rw [hDr, pow_succ] at h2
    have := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^K)).mp h2
    exact (Nat.not_even_iff_odd.mpr hr) (even_iff_two_dvd.mpr this)
  · obtain ⟨e1, he1⟩ := h4E
    obtain ⟨d1, hd1⟩ := h4D
    omega

private theorem leb_sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (2*n), f k = ∑ m ∈ Finset.range n, (f (2*m) + f (2*m+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

private theorem leb_one_add_pow {R : Type*} [CommRing R] (y : R) (c : ℤ) (hy : y^2 = (c:R)) (u : ℕ) :
    (1 + y)^(2*u+1) = (((∑ m ∈ Finset.range (u+1), ((2*u+1).choose (2*m) : ℤ) * c^m : ℤ)) : R)
      + y * (((∑ m ∈ Finset.range (u+1), ((2*u+1).choose (2*m+1) : ℤ) * c^m : ℤ)) : R) := by
  rw [add_comm (1:R) y, add_pow, show 2*u+1+1 = 2*(u+1) by ring, leb_sum_range_two_mul]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [pow_succ, pow_mul, hy]
  simp only [one_pow, mul_one]
  ring

private theorem leb_norm_pow {d : ℤ} (z : ℤ√d) (n : ℕ) : (z^n).norm = z.norm^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

private theorem leb_unit_pow_four (W : GaussianInt) (hW : IsUnit W) : W^4 = 1 := by
  have h := Zsqrtd.norm_eq_one_iff.mpr hW
  rw [Zsqrtd.norm_def] at h
  obtain ⟨r, s⟩ := W
  simp only at h
  have h1 : r * r + s * s = 1 := by
    have : 0 ≤ r * r + s * s := by nlinarith [mul_self_nonneg r, mul_self_nonneg s]
    have h' : (r * r + s * s).natAbs = 1 := by rw [← h]; ring_nf
    rcases Int.natAbs_eq_iff.mp h' with h2 | h2 <;> push_cast at h2 <;> linarith
  have hr : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith
  have hs : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hs1, hs2⟩ := hs
  interval_cases r <;> interval_cases s <;> simp at h1 <;> rfl

private theorem lebesgue_sq_add_one (X Y p : ℕ) (hp : p.Prime) (hodd : Odd p) (hX : 0 < X) :
    X ^ 2 + 1 ≠ Y ^ p := by
  intro hXY
  obtain ⟨u, rfl⟩ := hodd
  have hu : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h; exact absurd hp (by norm_num)
    · exact h
  -- Step 1: X even
  have hXe : Even X := by
    by_contra hXo
    rw [Nat.not_even_iff_odd] at hXo
    obtain ⟨k, rfl⟩ := hXo
    have hYe : Even Y := by
      have : Even (Y^(2*u+1)) := by rw [← hXY]; exact ⟨2*k^2+2*k+1, by ring⟩
      exact (Nat.even_pow.mp this).1
    obtain ⟨y, rfl⟩ := hYe
    have h4 : 4 ∣ (y+y)^(2*u+1) := by
      rw [show y + y = 2*y by ring, mul_pow]
      exact Dvd.dvd.mul_right (by
        rw [show 2*u+1 = 2 + (2*u-1) by omega, pow_add]; exact Dvd.intro _ rfl) _
    rw [← hXY] at h4
    obtain ⟨t, ht⟩ := h4
    have : (2*k+1)^2+1 = 4*(k^2+k)+2 := by ring
    omega
  obtain ⟨k, hk⟩ := hXe
  subst hk
  set x : GaussianInt := ⟨((k + k : ℕ) : ℤ), 1⟩ with hx
  set xb : GaussianInt := ⟨((k + k : ℕ) : ℤ), -1⟩ with hxb
  have hXYZ : (((k + k : ℕ) : ℤ))^2 + 1 = (Y:ℤ)^(2*u+1) := by exact_mod_cast hXY
  have hprod : x * xb = ((Y:ℤ) : GaussianInt)^(2*u+1) := by
    rw [← Int.cast_pow, ← hXYZ, Zsqrtd.intCast_val]
    ext <;> simp [x, xb] <;> ring
  have hcop : IsCoprime x xb :=
    ⟨xb + ⟨0, 2*(k:ℤ)^2⟩, ⟨0, -2*(k:ℤ)^2⟩, by ext <;> simp [x, xb] <;> ring⟩
  obtain ⟨d, w, hw⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  set W : GaussianInt := (w : GaussianInt)
  have hW4 : W^4 = 1 := leb_unit_pow_four W w.isUnit
  set z : GaussianInt := d * W^(2*u+1) with hz
  have hzp : z^(2*u+1) = x := by
    rw [hz, mul_pow, ← pow_mul W, show (2*u+1)*(2*u+1) = 4*(u^2+u) + 1 by ring, pow_succ W,
      pow_mul W, hW4, one_pow, one_mul, hw]
  have hstar : star z ^ (2*u+1) = xb := by
    rw [← star_pow, hzp]; ext <;> simp [x, xb]
  set a := z.re with ha
  set b := z.im with hb
  -- b^2 = 1
  have hdvd := sub_dvd_pow_sub_pow z (star z) (2*u+1)
  rw [hzp, hstar] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hn := congrArg Zsqrtd.norm hq
  rw [Zsqrtd.norm_mul] at hn
  have hxx : x - xb = ⟨0, 2⟩ := by ext <;> simp [x, xb]
  have hzz : z - star z = ⟨0, 2*b⟩ := by ext <;> simp [b]; ring
  rw [hxx, hzz] at hn
  have e1 : Zsqrtd.norm (⟨0,2⟩ : GaussianInt) = 4 := by rw [Zsqrtd.norm_def]; norm_num
  have e2 : Zsqrtd.norm (⟨0, 2*b⟩ : GaussianInt) = 4*b^2 := by rw [Zsqrtd.norm_def]; ring
  have e3 : q.norm = q.re*q.re + q.im*q.im := by rw [Zsqrtd.norm_def]; ring
  rw [e1, e2, e3] at hn
  have hb2 : b^2 = 1 := by
    have : b^2 * (q.re*q.re + q.im*q.im) = 1 := by linarith
    exact Int.eq_one_of_mul_eq_one_right (sq_nonneg b) this
  -- a even
  have hNx : x.norm = (((k+k : ℕ) : ℤ))^2 + 1 := by rw [Zsqrtd.norm_def]; simp [x]; ring
  have hNz : z.norm = a*a + b*b := by rw [Zsqrtd.norm_def]; ring
  have hNodd : Odd (z.norm ^ (2*u+1)) := by
    rw [← leb_norm_pow, hzp, hNx]
    exact ⟨2*(k:ℤ)^2, by push_cast; ring⟩
  have hzodd : Odd z.norm := by
    rcases Int.odd_pow.mp hNodd with h | h
    · exact h
    · omega
  have haeven : Even a := by
    rw [hNz] at hzodd
    have hbb : b * b = 1 := by rw [← sq]; exact hb2
    rw [hbb] at hzodd
    have : Even (a*a) := by
      obtain ⟨t, ht⟩ := hzodd
      exact ⟨t, by linarith⟩
    rcases Int.even_mul.mp this with h | h <;> exact h
  -- binomial expansion
  set y : GaussianInt := ⟨0, -a*b⟩ with hy
  have hy2 : y^2 = ((-a^2 : ℤ) : GaussianInt) := by
    rw [Zsqrtd.intCast_val, sq]
    ext <;> simp [y]
    linear_combination (a^2) * hb2
  have hzdec : z = ⟨0, b⟩ * (1 + y) := by
    ext
    · simp [y]; linear_combination (-a) * hb2
    · simp [y]; rfl
  have hsq_ib : (⟨0, b⟩ : GaussianInt)^2 = -1 := by
    rw [sq]; ext <;> simp
    linear_combination hb2
  set A : ℤ := ∑ m ∈ Finset.range (u+1), ((2*u+1).choose (2*m) : ℤ) * (-a^2)^m with hA
  set B : ℤ := ∑ m ∈ Finset.range (u+1), ((2*u+1).choose (2*m+1) : ℤ) * (-a^2)^m with hB
  have hzp2 : z^(2*u+1) = (((-1:ℤ)^u : ℤ) : GaussianInt) * ⟨a*B, b*A⟩ := by
    rw [hzdec, mul_pow, leb_one_add_pow y (-a^2) hy2 u, pow_succ, pow_mul, hsq_ib]
    rw [Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]
    congr 1
    ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_intCast,
        Zsqrtd.im_intCast, y]
      linear_combination (a*B) * hb2
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_intCast,
        Zsqrtd.im_intCast, y]
      ring
  rw [hzp2] at hzp
  have hre : (-1:ℤ)^u * (a*B) = ((k+k:ℕ):ℤ) := by
    have := congrArg Zsqrtd.re hzp
    rw [Zsqrtd.re_smul] at this
    exact this
  have him : (-1:ℤ)^u * (b*A) = 1 := by
    have := congrArg Zsqrtd.im hzp
    rw [Zsqrtd.im_smul] at this
    exact this
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at hre
    push_cast at hre
    omega
  have hs : ((-1:ℤ)^u)^2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hA2 : A^2 = 1 := by
    calc A^2 = ((-1:ℤ)^u)^2 * b^2 * A^2 := by rw [hs, hb2]; ring
      _ = ((-1:ℤ)^u * (b*A))^2 := by ring
      _ = 1 := by rw [him]; norm_num
  exact leb_sum_sq_ne_one u hu a haeven ha0 hA2

private theorem enum (c : ℕ → ℕ) (hc : ∀ N, ∃ m, N ≤ m ∧ 0 < c m) :
    ∃ a : ℕ+ → ℕ, Monotone a ∧ ∀ m, ({n | a n = m} : Set ℕ+).encard = c m := by
  classical
  set S : ℕ → ℕ := fun m => ∑ j ∈ Finset.range m, c j with hSdef
  have hS_succ : ∀ m, S (m + 1) = S m + c m := fun m => Finset.sum_range_succ _ _
  have hS0 : S 0 = 0 := by simp [hSdef]
  have hS_mono : Monotone S := monotone_nat_of_le_succ (fun m => by rw [hS_succ]; omega)
  have hex : ∀ n : ℕ, ∃ m, n ≤ S (m + 1) := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨m', hm', hpos⟩ := hc (m + 1)
      refine ⟨m', ?_⟩
      have := hS_mono hm'
      rw [hS_succ]
      omega
  refine ⟨fun n => Nat.find (hex n), ?_, ?_⟩
  · intro n n' hnn'
    apply Nat.find_min'
    exact le_trans (by exact_mod_cast hnn') (Nat.find_spec (hex n'))
  · intro m
    have hfib : ({n | Nat.find (hex n) = m} : Set ℕ+) =
        PNat.val ⁻¹' (Set.Ioc (S m) (S (m + 1))) := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioc]
      rw [Nat.find_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        cases m with
        | zero => rw [hS0]; exact n.pos
        | succ k =>
          have := h2 k (Nat.lt_succ_self k)
          omega
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun k hk => ?_⟩
        have := hS_mono (show k + 1 ≤ m by omega)
        omega
    rw [hfib]
    have himg : PNat.val '' (PNat.val ⁻¹' (Set.Ioc (S m) (S (m + 1)))) =
        Set.Ioc (S m) (S (m + 1)) := by
      apply Set.image_preimage_eq_of_subset
      intro x hx
      simp only [Set.mem_Ioc] at hx
      exact ⟨⟨x, by omega⟩, rfl⟩
    rw [← PNat.coe_injective.encard_image, himg, ← Finset.coe_Ioc,
      Set.encard_coe_eq_coe_finsetCard, Nat.card_Ioc, hS_succ]
    simp

private theorem reps_finite (H : ∀ A C x z : ℕ, 0 < A → 2 < x → 2 < z → A ^ x + 1 ≠ C ^ z)
    (m : ℕ) : (representations m).Finite := by
  let f : Representation → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := fun r => (r.A, r.x, r.B, r.y, r.C, r.z)
  have hf : Function.Injective f := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  have hbox : (Set.Iic m ×ˢ Set.Iic m ×ˢ Set.Iic m ×ˢ Set.Iic m ×ˢ Set.Iic m ×ˢ Set.Iic m :
      Set (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).Finite := by
    repeat' apply Set.Finite.prod
    all_goals exact Set.finite_Iic m
  apply (hbox.preimage hf.injOn).subset
  rintro ⟨A, x, B, y, C, z⟩ ⟨hA, hB, hC, hx, hy, hz, hord, hCz, hsum⟩
  simp only at hA hB hC hx hy hz hord hCz hsum
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, f]
  have hAx : 1 ≤ A ^ x := Nat.one_le_pow _ _ hA
  have hBy : 1 ≤ B ^ y := Nat.one_le_pow _ _ hB
  have hAle : A ≤ m := by
    have := Nat.le_self_pow (show x ≠ 0 by omega) A
    omega
  have hBle : B ≤ m := by
    have := Nat.le_self_pow (show y ≠ 0 by omega) B
    omega
  have hCle : C ≤ m := by
    have := Nat.le_self_pow (show z ≠ 0 by omega) C
    omega
  have hC2 : 2 ≤ C := by
    by_contra h
    have h1 : C = 1 := by omega
    subst h1
    simp at hCz
    omega
  have hzle : z ≤ m := by
    have h1 : z < 2 ^ z := Nat.lt_two_pow_self
    have h2 : 2 ^ z ≤ C ^ z := Nat.pow_le_pow_left hC2 z
    omega
  have hyle : y ≤ m := by
    rcases Nat.lt_or_ge B 2 with h | h
    · have h1 : B = 1 := by omega
      subst h1
      exfalso
      apply H A C x z hA hx hz
      rw [hCz, ← hsum, one_pow]
    · have h1 : y < 2 ^ y := Nat.lt_two_pow_self
      have h2 : 2 ^ y ≤ B ^ y := Nat.pow_le_pow_left h y
      omega
  have hxle : x ≤ m := by
    rcases Nat.lt_or_ge A 2 with h | h
    · rcases hord with h' | h' <;> omega
    · have h1 : x < 2 ^ x := Nat.lt_two_pow_self
      have h2 : 2 ^ x ≤ A ^ x := Nat.pow_le_pow_left h x
      omega
  exact ⟨hAle, hxle, hBle, hyle, hCle, hzle⟩

private theorem target (H : ∀ A C x z : ℕ, 0 < A → 2 < x → 2 < z → A ^ x + 1 ≠ C ^ z) :
    ∃ a : ℕ+ → ℕ, Monotone a ∧
      ∀ m : ℕ, ({n | a n = m} : Set ℕ+).encard = (representations m).encard := by
  have hsupp : ∀ N, ∃ m, N ≤ m ∧ 0 < (representations m).ncard := by
    intro N
    refine ⟨2 ^ (N + 4), ?_, ?_⟩
    · have : N + 4 < 2 ^ (N + 4) := Nat.lt_two_pow_self
      omega
    · rw [Set.ncard_pos (reps_finite H _)]
      refine ⟨⟨2, N + 3, 2, N + 3, 2, N + 4⟩, ?_⟩
      refine ⟨by norm_num, by norm_num, by norm_num, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, Or.inr ⟨rfl, le_rfl⟩, rfl, ?_⟩
      show 2 ^ (N + 3) + 2 ^ (N + 3) = 2 ^ (N + 4)
      ring
  obtain ⟨a, ha, hfib⟩ := enum (fun m => (representations m).ncard) hsupp
  refine ⟨a, ha, fun m => ?_⟩
  rw [hfib, (reps_finite H m).cast_ncard_eq]

private theorem exp_div (x : ℕ) (hx : 2 < x) : ∃ d, d ∣ x ∧ (d = 4 ∨ (d.Prime ∧ Odd d)) := by
  rcases Nat.even_or_odd x with he | ho
  · by_cases h4 : 4 ∣ x
    · exact ⟨4, h4, Or.inl rfl⟩
    · obtain ⟨y, rfl⟩ := he
      have hy : Odd y := by
        rcases Nat.even_or_odd y with ⟨k, rfl⟩ | h
        · exact absurd ⟨k, by ring⟩ h4
        · exact h
      have hy1 : y ≠ 1 := by omega
      refine ⟨y.minFac, (Nat.minFac_dvd y).trans ⟨2, by ring⟩,
        Or.inr ⟨Nat.minFac_prime hy1, Odd.of_dvd_nat hy (Nat.minFac_dvd y)⟩⟩
  · have hx1 : x ≠ 1 := by omega
    exact ⟨x.minFac, Nat.minFac_dvd x,
      Or.inr ⟨Nat.minFac_prime hx1, Odd.of_dvd_nat ho (Nat.minFac_dvd x)⟩⟩

private theorem pow_add_one_ne_pow_same (u v d : ℕ) (hu : 1 ≤ u) (hd : 2 ≤ d) :
    u ^ d + 1 ≠ v ^ d := by
  intro h
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have huv : u < v := by
    have : u ^ (k + 2) < v ^ (k + 2) := by omega
    exact (Nat.pow_lt_pow_iff_left (by omega)).mp this
  have h1 : (u + 1) ^ (k + 2) ≤ v ^ (k + 2) := Nat.pow_le_pow_left huv _
  have h2 : u ^ (k + 1) ≤ (u + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
  have h3 : 2 ≤ (u + 1) ^ (k + 1) := by
    calc 2 ≤ 2 ^ (k + 1) := by
          have := Nat.one_lt_two_pow (n := k + 1) (by omega)
          omega
      _ ≤ (u + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
  have e1 : (u + 1) ^ (k + 2) = (u + 1) ^ (k + 1) * u + (u + 1) ^ (k + 1) := by ring
  have e2 : u ^ (k + 2) = u ^ (k + 1) * u := by ring
  have h4 : u ^ (k + 1) * u ≤ (u + 1) ^ (k + 1) * u := Nat.mul_le_mul_right u h2
  omega

private theorem catalan3_of_core
    (Hcore : ∀ u v d e : ℕ, 2 ≤ u → (d = 4 ∨ (d.Prime ∧ Odd d)) →
      (e = 4 ∨ (e.Prime ∧ Odd e)) → d ≠ e → u ^ d + 1 ≠ v ^ e) :
    ∀ A C x z : ℕ, 0 < A → 2 < x → 2 < z → A ^ x + 1 ≠ C ^ z := by
  intro A C x z hA hx hz h
  have hA2 : 2 ≤ A := by
    by_contra hA1
    have h1 : A = 1 := by omega
    subst h1
    rw [one_pow] at h
    rcases Nat.lt_or_ge C 2 with hC | hC
    · interval_cases C
      · rw [zero_pow (by omega)] at h
        omega
      · simp at h
    · have : 2 ^ z ≤ C ^ z := Nat.pow_le_pow_left hC z
      have : 2 ^ 3 ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hz
      omega
  obtain ⟨d, ⟨k, rfl⟩, hd⟩ := exp_div x hx
  obtain ⟨e, ⟨l, rfl⟩, he⟩ := exp_div z hz
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hx
    · exact h0
  have hu : 2 ≤ A ^ k := le_trans hA2 (Nat.le_self_pow (by omega) A)
  have hd2 : 2 ≤ d := by
    rcases hd with rfl | ⟨hp, _⟩
    · norm_num
    · exact hp.two_le
  rw [mul_comm d k, pow_mul, mul_comm e l, pow_mul] at h
  by_cases hde : d = e
  · subst hde
    exact pow_add_one_ne_pow_same (A ^ k) (C ^ l) d (by omega) hd2 h
  · exact Hcore (A ^ k) (C ^ l) d e hu hd he hde h

private theorem h2_even (u v p : ℕ) (hp : p.Prime) (hodd : Odd p) (hv : Even v) :
    u ^ p + 1 ≠ v ^ 4 := by
  intro h
  have hv0 : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · subst h0; simp at h
    · exact h0
  obtain ⟨w, hw⟩ : ∃ w, v ^ 2 = w + 1 := ⟨v ^ 2 - 1, by have := Nat.one_le_pow 2 v hv0; omega⟩
  have hmul : w * (w + 2) = u ^ p := by
    have : v ^ 4 = (v ^ 2) ^ 2 := by ring
    rw [this, hw] at h
    nlinarith
  have hwodd : Odd w := by
    have : Even (v ^ 2) := Nat.even_pow.mpr ⟨hv, by norm_num⟩
    rw [hw] at this
    rcases Nat.even_or_odd w with h' | h'
    · exact absurd this (by simpa [Nat.even_add_one] using h')
    · exact h'
  have hcop : Nat.Coprime (w + 2) w := by
    have h1 : Nat.Coprime w (2 + w) :=
      Nat.coprime_add_self_right.mpr (Nat.coprime_two_right.mpr hwodd)
    rw [add_comm] at h1
    exact h1.symm
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one)
    (by rw [mul_comm]; exact hmul)
  exact lebesgue_sq_add_one v a p hp hodd hv0 (by rw [← ha]; omega)

private theorem fourth_odd (u v p : ℕ) (hu : 2 ≤ u) (hp : p.Prime) (hodd : Odd p) (hv : Odd v) :
    u ^ p + 1 ≠ v ^ 4 := by
  intro h
  obtain ⟨a, rfl⟩ := hv
  have hexp : (2 * a + 1) ^ 4 =
      (a ^ 2 + (a + 1) ^ 2) * (8 * (a * (a + 1))) + 1 := by ring
  have hmul : (a ^ 2 + (a + 1) ^ 2) * (8 * (a * (a + 1))) = u ^ p := by omega
  have hc1 : Nat.Coprime a (a + 1) := by
    simp
  have hsq : a ^ 2 + (a + 1) ^ 2 = (a + 1) ^ 2 + a * a := by ring
  have hc2 : Nat.Coprime a (a ^ 2 + (a + 1) ^ 2) := by
    rw [hsq, Nat.coprime_add_mul_right_right]
    exact hc1.pow_right 2
  have hsq' : a ^ 2 + (a + 1) ^ 2 = a ^ 2 + (a + 1) * (a + 1) := by ring
  have hc3 : Nat.Coprime (a + 1) (a ^ 2 + (a + 1) ^ 2) := by
    rw [hsq', Nat.coprime_add_mul_right_right]
    exact hc1.symm.pow_right 2
  have hsodd : Odd (a ^ 2 + (a + 1) ^ 2) := ⟨a ^ 2 + a, by ring⟩
  have hc8 : Nat.Coprime (a ^ 2 + (a + 1) ^ 2) 8 := by
    have : Nat.Coprime (a ^ 2 + (a + 1) ^ 2) 2 := Nat.coprime_two_right.mpr hsodd
    simpa using this.pow_right 3
  have hcop : Nat.Coprime (a ^ 2 + (a + 1) ^ 2) (8 * (a * (a + 1))) :=
    Nat.Coprime.mul_right hc8 (Nat.Coprime.mul hc2 hc3).symm
  obtain ⟨c, hc⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  have hst : (2 * a + 1) ^ 2 + 1 = 2 * c ^ p := by
    rw [← hc]
    ring
  have h1 := stormer (2 * a + 1) c p hp hodd hst
  have ha : a = 0 := by omega
  subst ha
  have : u ^ p = 0 := by simpa using hmul.symm
  have := pow_eq_zero_iff (hp.ne_zero) |>.mp this
  omega

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a264901.main := by
  intro h1 h2
  apply target
  apply catalan3_of_core
  intro u v d e hu hd he hde h
  rcases hd with rfl | ⟨hdp, hdo⟩ <;> rcases he with rfl | ⟨hep, heo⟩
  · exact hde rfl
  · exact lebesgue_sq_add_one (u ^ 2) v e hep heo (by positivity) (by rw [← pow_mul]; exact h)
  · rcases Nat.even_or_odd v with hv | hv
    · exact h2_even u v d hdp hdo hv h
    · exact fourth_odd u v d hu hdp hdo hv h
  · obtain ⟨hpv, hqu⟩ := h1 u v d e hu hdp hep hdo heo hde h
    exact h2 u v d e hu hdp hep hdo heo hde hpv hqu h

end OMA.R_oeis_a264901_R1

import OMAStatements.S_oeis_a221902

-- Reduction oeis-a221902.R2 of A221902: Primes of the form 2*n^2 + 10*n + 3.
-- Credit: @teamwong111

/-!
# A221902 via simultaneous representations by two quadratic forms

H1 is one direction of the classical cubic residue criterion of Gauss.
H2 asks for a second representation in a system of Diophantine equations.
It has no primality tests. The first admissible exponent 103 illustrates
why the two representations themselves are compatible: for the form of
discriminant -28 the two y coordinates include 883355242012099 and
211257247754851, and for the other form the b coordinates include
362298433544271 and 123514311049857.

The proof gives an elementary Jacobi-symbol argument for the divisibility
by 8 in the first form, even for primitive representations of composite
Mersenne numbers. The residue of the exponent modulo 3 is essential.
-/

namespace OMA.R_oeis_a221902_R2

open OMA.S_oeis_a221902

/-- Gauss's criterion, in the direction from a cube root to a representation.
See e.g. R. A. Mollin, Algebraic Number Theory, 2nd ed., Theorem 6.3. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 3 = 1 → (∃ z : ZMod q, z ^ 3 = 2) →
    ∃ a b : ℕ, a ^ 2 + 27 * b ^ 2 = q

/-- Multiplicity for simultaneous primitive representations. Only one of the
two forms needs a second representation, which need not be primitive. -/
def H2 : Prop :=
  ∀ t x y a b : ℕ, 1 ≤ t → (8 * x).Coprime y → a.Coprime b →
    (8 * x) ^ 2 + 7 * y ^ 2 + 1 = 2 ^ (18 * t * (t + 3) + 31) →
    (8 * x) ^ 2 + 7 * y ^ 2 = a ^ 2 + 27 * b ^ 2 →
    (∃ u v : ℕ, u ^ 2 + 7 * v ^ 2 = (8 * x) ^ 2 + 7 * y ^ 2 ∧ v ≠ y) ∨
    (∃ u v : ℕ, u ^ 2 + 27 * v ^ 2 = a ^ 2 + 27 * b ^ 2 ∧ v ≠ b)

/- Two different nonnegative representations by the same form certify compositeness. -/
lemma unique_y {q d x y u v : ℕ} (hq : q.Prime) (hd : 2 ≤ d)
    (hx : x ^ 2 + d * y ^ 2 = q) (hu : u ^ 2 + d * v ^ 2 = q) : y = v := by
  have : Fact q.Prime := ⟨hq⟩
  have bound : x * v + u * y < q := by
    have h1 : 2 * x * v ≤ x ^ 2 + v ^ 2 := by
      zify
      nlinarith [sq_nonneg ((x : ℤ) - v)]
    have h2 : 2 * u * y ≤ u ^ 2 + y ^ 2 := by
      zify
      nlinarith [sq_nonneg ((u : ℤ) - y)]
    by_cases h : y = 0 ∧ v = 0
    · simp [h.1, h.2, hq.pos]
    have : 0 < y ^ 2 + v ^ 2 := by
      by_cases hy : y = 0
      · have hv : v ≠ 0 := fun e => h ⟨hy, e⟩
        positivity
      · positivity
    nlinarith [Nat.mul_le_mul_right (y ^ 2 + v ^ 2) hd]
  have hsq : ((↑(x * v) : ZMod q)) ^ 2 = (↑(u * y) : ZMod q) ^ 2 := by
    have h1 := congrArg (Nat.cast : ℕ → ZMod q) hx
    have h2 := congrArg (Nat.cast : ℕ → ZMod q) hu
    push_cast at h1 h2 ⊢
    rw [ZMod.natCast_self] at h1 h2
    linear_combination (v : ZMod q)^2 * h1 - (y : ZMod q)^2 * h2
  have eq : x * v = u * y := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
    · have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (show x * v < q by omega),
        Nat.mod_eq_of_lt (show u * y < q by omega)] at h'
    · have h' : q ∣ x * v + u * y := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, h, neg_add_cancel]
      rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt bound] at h'
      omega
  apply Nat.pow_left_injective (by decide : 2 ≠ 0)
  apply Nat.eq_of_mul_eq_mul_left hq.pos
  calc
    q * y ^ 2 = (u * y) ^ 2 + d * y ^ 2 * v ^ 2 := by rw [← hu]; ring
    _ = q * v ^ 2 := by rw [← eq, ← hx]; ring

lemma coprime_repr {q d x y : ℕ} (hq : q.Prime) (h : x ^ 2 + d * y ^ 2 = q) :
    x.Coprime y := by
  let g := x.gcd y
  have hdiv : g ^ 2 ∣ q := by
    rw [← h]
    exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x y) 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right x y) 2) _)
  change g = 1
  rcases (Nat.dvd_prime hq).mp (dvd_trans (dvd_pow_self g (by decide : 2 ≠ 0)) hdiv)
      with he | he
  · exact he
  · rw [he] at hdiv
    have := Nat.le_of_dvd hq.pos hdiv
    nlinarith [hq.two_le]

/- Pigeonhole in a square of side floor(sqrt q)+1, with the map (a,b) ↦ a+r*b. -/
lemma small_norm {q : ℕ} (hq : q.Prime) (h4 : q % 4 = 3)
    (hs : IsSquare (-7 : ZMod q)) :
    ∃ x y k : ℕ, 0 < k ∧ k < 8 ∧ x ^ 2 + 7 * y ^ 2 = q * k := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr⟩ := hs
  let F (z : Fin (q.sqrt + 1) × Fin (q.sqrt + 1)) : ZMod q :=
    (z.1.val : ZMod q) + r * z.2.val
  obtain ⟨⟨a,b⟩, ⟨c,d⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt F
    (by simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fin] using Nat.lt_succ_sqrt q)
  let A : ℤ := a.val - (c.val : ℤ)
  let B : ℤ := b.val - (d.val : ℤ)
  have hab : (A : ZMod q) = -(r * B) := by
    simp only [F] at he
    unfold A B
    push_cast
    linear_combination he
  have cast_sq (z : ℤ) : (z.natAbs : ZMod q) ^ 2 = (z : ZMod q) ^ 2 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ZMod q) (Int.natAbs_sq z)
  have hdiv : q ∣ A.natAbs ^ 2 + 7 * B.natAbs ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [cast_sq, cast_sq, hab, neg_sq, mul_pow, pow_two r, ← hr]
    ring
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨A.natAbs, B.natAbs, k, ?_, ?_, hk⟩
  · by_contra! h
    have ha : A.natAbs = 0 := by nlinarith
    have hb : B.natAbs = 0 := by nlinarith
    apply hne
    apply Prod.ext <;> apply Fin.ext <;> dsimp [A, B] at * <;> omega
  · have bound : q.sqrt ^ 2 < q := by
      have hle := Nat.sqrt_le q
      rw [← pow_two] at hle
      refine lt_of_le_of_ne hle ?_
      intro eq
      rw [← eq, Nat.pow_mod] at h4
      have : q.sqrt % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases q.sqrt % 4 <;> norm_num at h4
    have ha : A.natAbs ≤ q.sqrt := by dsimp [A]; omega
    have hb : B.natAbs ≤ q.sqrt := by dsimp [B]; omega
    by_contra! h
    nlinarith [Nat.pow_le_pow_left ha 2, Nat.pow_le_pow_left hb 2, Nat.mul_le_mul_left q h]

lemma square_cases (x : ℕ) :
    (x % 4 = 0 ∧ x^2 % 16 = 0) ∨ (x % 4 = 2 ∧ x^2 % 16 = 4) ∨
    ((x % 8 = 1 ∨ x % 8 = 7) ∧ x^2 % 16 = 1) ∨
    ((x % 8 = 3 ∨ x % 8 = 5) ∧ x^2 % 16 = 9) := by
  rw [Nat.pow_mod x 2 16]
  have hx := Nat.mod_lt x (show 0 < 16 by decide)
  interval_cases h : x % 16 <;> norm_num <;> omega

lemma represent_seven {q : ℕ} (hq : q.Prime) (h4 : q % 4 = 3) (h7 : q % 7 = 1) :
    ∃ x y : ℕ, x ^ 2 + 7 * y ^ 2 = q := by
  have : Fact q.Prime := ⟨hq⟩
  have hJ : jacobiSym (-7) q = 1 := by
    rw [jacobiSym.mod_right _ (show Odd q from Nat.odd_iff.mpr (by omega)),
      show q % (4 * (-7 : ℤ).natAbs) = 15 by norm_num; omega]
    norm_num
  obtain ⟨x, y, k, hk, h8, eq⟩ := small_norm hq h4
    (by simpa using ZMod.isSquare_of_jacobiSym_eq_one hJ)
  have hres : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 7 := by
    have h : x ^ 2 % 7 = k % 7 := by
      have h := congrArg (· % 7) eq
      simpa only [Nat.add_mul_mod_self_left, Nat.mul_mod q, h7, one_mul, Nat.mod_mod] using h
    rw [Nat.pow_mod] at h
    have : x % 7 < 7 := Nat.mod_lt _ (by decide)
    interval_cases x % 7 <;> norm_num at h <;> omega
  rcases hres with rfl | rfl | rfl | rfl
  · exact ⟨x, y, by simpa using eq⟩
  · have := square_cases x
    have := square_cases y
    omega
  · have hxy : x % 2 = 0 ∧ y % 2 = 0 := by
      have := square_cases x
      have := square_cases y
      omega
    obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero hxy.1
    obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero hxy.2
    exact ⟨u, v, by nlinarith⟩
  · have h : 7 ∣ x ^ 2 := by omega
    obtain ⟨u, rfl⟩ := Nat.prime_seven.dvd_of_dvd_pow h
    exact ⟨y, u, by nlinarith⟩

lemma mersenne_mod {a b : ℕ} (h : 5 ≤ a) (e : a = 3 * b + 2) :
    (2 ^ a - 1) % 32 = 31 ∧ (2 ^ a - 1) % 7 = 3 := by
  have h₁ : 32 ∣ 2 ^ a := pow_dvd_pow 2 h
  have h₂ : 2 ^ a ≡ 4 [MOD 7] := by
    rw [e, pow_add, pow_mul]
    simpa using ((show 2 ^ 3 ≡ 1 [MOD 7] by decide).pow b).mul_right 4
  have := Nat.one_le_two_pow (n := a)
  unfold Nat.ModEq at h₂
  omega

lemma jacobi_eight {b : ℕ} (hb : b % 8 = 1 ∨ b % 8 = 7) : jacobiSym 8 b = 1 := by
  have h : jacobiSym 2 b = 1 := by
    rw [jacobiSym.mod_right _ (show Odd b from Nat.odd_iff.mpr (by omega))]
    change jacobiSym 2 (b % 8) = 1
    rcases hb with h | h <;> rw [h] <;> norm_num
  rw [show (8 : ℤ) = 2 ^ 3 by norm_num, jacobiSym.pow_left, h, one_pow]

/- The auxiliary number c = 2^((p+3)/2)-1 satisfies 8M = -7 mod c.
   Quadratic reciprocity gives (c/M) = 1 without requiring either number prime. -/
lemma auxiliary_symbol {m c : ℕ} (hm : m % 4 = 3) (hc : c % 8 = 7) (hc7 : c % 7 = 3)
    (he : (c + 1)^2 = 8 * (m + 1)) : jacobiSym c m = 1 := by
  have hc4 : c % 4 = 3 := by omega
  have eq : jacobiSym ((8 : ℤ) * m) c = jacobiSym (-7) c := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((c : ℤ) + 2), ?_⟩
    zify at he
    linarith
  rw [jacobiSym.mul_left, jacobi_eight (.inr hc), one_mul] at eq
  rw [jacobiSym.quadratic_reciprocity_three_mod_four hc4 hm, eq,
    jacobiSym.mod_right _ (show Odd c from Nat.odd_iff.mpr (by omega)),
    show c % (4 * (-7 : ℤ).natAbs) = 3 by norm_num; omega]
  norm_num

lemma product_symbol {m x y : ℕ} (hm : m % 4 = 3) (hx : x % 4 = 0)
    (hy : y % 2 = 1) (hs : (x + y) % 8 = 1 ∨ (x + y) % 8 = 7)
    (hxy : x.Coprime y) (he : x ^ 2 + 7 * y ^ 2 = m) :
    jacobiSym (↑(x + y : ℕ)) m * jacobiSym y m = 1 := by
  have h1 : jacobiSym m y = jacobiSym ((x : ℤ)^2) y := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-7 * y, ?_⟩
    zify at he
    nlinarith
  have h2 : jacobiSym m (x + y) = jacobiSym (8 * (y : ℤ)^2) (x + y) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(y : ℤ) - x, ?_⟩
    zify at he
    push_cast
    nlinarith
  have h3 : jacobiSym ((x : ℤ)^2) y = 1 :=
    jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact hxy)
  have h4 : jacobiSym ((y : ℤ)^2) (x + y) = 1 :=
    jacobiSym.sq_one' (by
      rw [Int.gcd_natCast_natCast]
      exact Nat.coprime_add_self_right.mpr hxy.symm)
  rw [← jacobiSym.quadratic_reciprocity_if (show (x+y)%2 = 1 by omega) (by omega),
    ← jacobiSym.quadratic_reciprocity_if hy (by omega), h1, h2,
    jacobiSym.mul_left, jacobi_eight hs, h3, h4, show (x+y)%4 = y%4 by omega]
  split <;> norm_num
/- Elementary version of the divisibility observation of Lemmermeyer, proved for
   Mersenne primes by Lenstra and Stevenhagen, Artin reciprocity and Mersenne primes.
   Here we only require primitivity of the representation. -/
lemma eight_dvd {s m x y : ℕ} (hs : 1 ≤ s) (hm : m + 1 = 2 ^ (6*s+1))
    (hxy : x.Coprime y) (he : x ^ 2 + 7 * y ^ 2 = m) : 8 ∣ x := by
  let c := 2 ^ (3*s+2) - 1
  have hc : c + 1 = 2 ^ (3*s+2) := Nat.sub_add_cancel Nat.one_le_two_pow
  have hcm : (c + 1) ^ 2 = 8 * (m + 1) := by
    rw [hc, ← pow_mul, hm, show (3*s+2)*2 = 3+(6*s+1) by omega, pow_add]
    norm_num
  have hm32 : m % 32 = 31 := by
    have h : 32 ∣ 2 ^ (6*s+1) := pow_dvd_pow 2 (show 5 ≤ 6*s+1 by omega)
    omega
  obtain ⟨hc32, hc7⟩ : c % 32 = 31 ∧ c % 7 = 3 :=
    mersenne_mod (b := s) (by omega) rfl
  have hJ := auxiliary_symbol (show m % 4 = 3 by omega) (show c % 8 = 7 by omega) hc7 hcm
  by_contra hbad
  have hx := square_cases x
  have hy := square_cases y
  have hprod := product_symbol (show m % 4 = 3 by omega) (show x % 4 = 0 by omega)
    (show y % 2 = 1 by omega) (by omega) hxy he
  have hneg : jacobiSym (-2) m = -1 := by
    rw [jacobiSym.mod_right _ (show Odd m from Nat.odd_iff.mpr (by omega)),
      show m % (4 * (-2 : ℤ).natAbs) = 7 by norm_num; omega]
    norm_num
  have bad : jacobiSym (-2 * (↑(x+y : ℕ) * (y : ℤ)) * c) m = -1 := by
    simp only [jacobiSym.mul_left, hJ, hprod, hneg, mul_one]
  have ident : jacobiSym (-2 * (↑(x+y : ℕ) * (y : ℤ)) * c) m =
      jacobiSym (((c : ℤ) * y - x)^2) m := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    refine ⟨1 + 8 * (y : ℤ)^2, ?_⟩
    zify at hcm he
    push_cast
    linear_combination he + (y : ℤ)^2 * hcm
  rw [ident, jacobiSym.pow_left] at bad
  nlinarith [sq_nonneg (jacobiSym ((c : ℤ) * y - x) m)]

lemma parameter {n : ℕ} (hn : 1 ≤ n) (hp : (f n).Prime) (hx : f n ≠ 31) :
    ∃ t : ℕ, 1 ≤ t ∧ f n = 18 * t * (t + 3) + 31 := by
  have h : ¬ 3 ∣ f n := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> unfold f at * <;> omega
  have hr : n % 3 = 2 := by
    rw [Nat.dvd_iff_mod_eq_zero, f, Nat.add_mod _ 3, Nat.add_mod _ (10 * n), Nat.mul_mod 2,
      Nat.pow_mod, Nat.mul_mod 10] at h
    have := Nat.mod_lt n (by decide : 0 < 3)
    interval_cases n % 3 <;> norm_num at h
    rfl
  let t := n / 3
  have he : n = 3 * t + 2 := by dsimp [t]; omega
  refine ⟨t, ?_, ?_⟩
  · by_contra! ht
    have : n = 2 := by omega
    rw [this] at hx
    exact hx (by decide)
  · conv => lhs; rw [he, f]
    ring

lemma cube_root {m s : ℕ} (hm : m + 1 = 2 ^ (6 * s + 1)) :
    ∃ z : ZMod m, z ^ 3 = 2 := by
  have h : (2 : ZMod m) ^ (6 * s + 1) = 1 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod m) hm.symm
  refine ⟨2 ^ (4 * s + 1), ?_⟩
  rw [← pow_mul, show (4 * s + 1) * 3 = (6 * s + 1) * 2 + 1 by omega,
    pow_succ, pow_mul, h, one_pow, one_mul]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a221902.main := by
  intro h1 h2 n hn hp hx hM
  obtain ⟨t, ht, he⟩ := parameter hn hp hx
  let m := 2 ^ f n - 1
  let s := 3 * t * (t + 3) + 5
  have hs : 1 ≤ s := by unfold s; omega
  have hm : m + 1 = 2 ^ (6 * s + 1) := by
    have e : f n = 6 * s + 1 := by rw [he]; unfold s; ring
    unfold m
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, e]
  have hm4 : m % 4 = 3 := by
    have : 4 ∣ 2 ^ (6*s+1) := pow_dvd_pow 2 (show 2 ≤ 6*s+1 by omega)
    omega
  have hm21 : m % 21 = 1 := by
    have h : 2 ^ (6*s+1) ≡ 2 [MOD 21] := by
      rw [pow_succ, pow_mul]
      simpa using ((show 2 ^ 6 ≡ 1 [MOD 21] by decide).pow s).mul_right 2
    unfold Nat.ModEq at h
    omega
  obtain ⟨X, y, hxy⟩ := represent_seven hM hm4 (by omega)
  have hcop := coprime_repr hM hxy
  obtain ⟨x, rfl⟩ := eight_dvd hs hm hcop hxy
  obtain ⟨a, b, hab⟩ := h1 m hM (by omega) (cube_root hm)
  have hsol : (8*x)^2 + 7*y^2 + 1 = 2 ^ (18 * t * (t + 3) + 31) := by
    rw [hxy, Nat.sub_add_cancel Nat.one_le_two_pow, he]
  rcases h2 t x y a b ht hcop (coprime_repr hM hab) hsol (hxy.trans hab.symm)
    with ⟨u, v, hv, hne⟩ | ⟨u, v, hv, hne⟩
  · exact hne (unique_y hM (by decide) (hv.trans hxy) hxy)
  · exact hne (unique_y hM (by decide) (hv.trans hab) hab)

end OMA.R_oeis_a221902_R2

import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1

/-!
First case of Fermat's equation for the given finite range of prime exponents.
We use Sophie Germain's auxiliary-prime argument. The integer factor extraction
uses Mathlib's `Int.eq_pow_of_mul_eq_pow_odd`.
-/

namespace GermainFirstCase

/-- The other factor after extracting `x + y` from the sum of two odd powers. -/
private def cofactor (p : ℕ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range p, x ^ i * (-y) ^ (p - 1 - i)

private lemma cofactor_mod {p q : ℕ} {x y : ℤ} (h : (x : ZMod q) + y = 0) :
    (cofactor p x y : ZMod q) = p * (x : ZMod q) ^ (p - 1) := by
  have hy : -(y : ZMod q) = x := (eq_neg_of_add_eq_zero_left h).symm
  simp only [cofactor, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, hy,
    geom_sum₂_self]

private lemma cast_ne_zero {x y : ℤ} {q : ℕ} [Fact q.Prime]
    (hxy : IsCoprime x y) (hy : (y : ZMod q) = 0) : (x : ZMod q) ≠ 0 := by
  have h : (x : ZMod q) ≠ 0 ∨ (y : ZMod q) ≠ 0 :=
    (hxy.map (Int.castRingHom (ZMod q))).ne_zero_or_ne_zero
  exact h.resolve_right (not_not.mpr hy)

/-- A prime shared by both factors must divide `p`, by reducing the sum
modulo that prime. It would then be `p` itself and would divide `z`. -/
private lemma split_powers {p : ℕ} (hp : p.Prime) (ho : Odd p) {x y z : ℤ}
    (he : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hz : ¬ (p : ℤ) ∣ z) :
    (∃ a : ℤ, x + y = a ^ p) ∧ ∃ b : ℤ, cofactor p x y = b ^ p := by
  have hmul : (x + y) * cofactor p x y = (-z) ^ p := by
    rw [mul_comm, cofactor, ← sub_neg_eq_add x y, geom_sum₂_mul, ho.neg_pow, ho.neg_pow,
      sub_neg_eq_add]
    exact eq_neg_of_add_eq_zero_left he
  apply Int.eq_pow_of_mul_eq_pow_odd _ ho hmul
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro r hr hd hd'
  let _ : Fact r.Prime := ⟨hr⟩
  have hsum : (x : ZMod r) + y = 0 := by
    rw [← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    exact hd
  have hx : (x : ZMod r) ≠ 0 := by
    intro hx
    rw [hx, zero_add] at hsum
    exact cast_ne_zero hxy hsum hx
  have hf : (cofactor p x y : ZMod r) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    exact hd'
  rw [cofactor_mod hsum] at hf
  have hrp := (ZMod.natCast_eq_zero_iff p r).mp
    ((mul_eq_zero.mp hf).resolve_right (pow_ne_zero _ hx))
  have hr_eq : r = p := ((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one
  have heq := congrArg (Int.castRingHom (ZMod r)) hmul
  simp only [map_mul, map_add, map_pow, map_neg, Int.coe_castRingHom, hsum, zero_mul] at heq
  have hzr : (z : ZMod r) = 0 := neg_eq_zero.mp (eq_zero_of_pow_eq_zero heq.symm)
  exact hz (hr_eq ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd z r).mp hzr)

section Auxiliary

variable {p q k : ℕ} [Fact q.Prime]

private lemma mod_one {a : ℕ} (h : (a : ZMod q) = 1) : a % q = 1 := by
  have hp : q.Prime := Fact.out
  let _ : Fact (1 < q) := ⟨hp.one_lt⟩
  rw [← ZMod.val_natCast, h, ZMod.val_one]

private lemma not_consecutive
    (hc : ∀ r : ℕ, r < q → r ^ k % q = 1 → (r + 1) ^ k % q ≠ 1)
    (u : ZMod q) (hu : u ^ k = 1) (hv : (u + 1) ^ k = 1) : False := by
  apply hc u.val (ZMod.val_lt u)
  · apply mod_one (q := q)
    rw [Nat.cast_pow, ZMod.natCast_zmod_val, hu]
  · apply mod_one (q := q)
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, hv]

/-- Dividing by `v` would give two consecutive k-th roots of unity. -/
private lemma no_sum_of_roots
    (hc : ∀ r : ℕ, r < q → r ^ k % q = 1 → (r + 1) ^ k % q ≠ 1)
    {u v : ZMod q} (hu : u ^ k = 1) (hv : v ^ k = 1)
    (hv' : v ≠ 0) (hs : (u + v) ^ k = 1) : False := by
  apply not_consecutive hc (u / v)
  · rw [div_pow, hu, hv, div_one]
  · have h : u / v + 1 = (u + v) / v := by rw [add_div, div_self hv']
    rw [h, div_pow, hv, hs, div_one]

private lemma kth_power (hq : q = k * p + 1) {u : ZMod q}
    (hu : u ≠ 0) : (u ^ p) ^ k = 1 := by
  have hk : p * k = q - 1 := by rw [mul_comm, hq, Nat.add_sub_cancel]
  rw [← pow_mul, hk, ZMod.pow_card_sub_one_eq_one hu]

private lemma kth_of_int_power (hp : p.Prime) (hq : q = k * p + 1) {x : ℤ}
    (hx : (x : ZMod q) ≠ 0) (he : ∃ a : ℤ, x = a ^ p) : (x : ZMod q) ^ k = 1 := by
  obtain ⟨a, rfl⟩ := he
  rw [Int.cast_pow] at hx ⊢
  exact kth_power hq (fun ha => hx (by rw [ha, zero_pow hp.ne_zero]))

private lemma root_of_sum (hp : p.Prime) (hq : q = k * p + 1) {x z : ℤ}
    (hx : (x : ZMod q) ≠ 0) (hz : (z : ZMod q) = 0)
    (he : ∃ a : ℤ, x + z = a ^ p) : (x : ZMod q) ^ k = 1 := by
  have hne : ((x + z : ℤ) : ZMod q) ≠ 0 := by rwa [Int.cast_add, hz, add_zero]
  simpa only [Int.cast_add, hz, add_zero] using kth_of_int_power hp hq hne he

private lemma some_zero (ho : Odd p) (hq : q = k * p + 1)
    (hc : ∀ r : ℕ, r < q → r ^ k % q = 1 → (r + 1) ^ k % q ≠ 1)
    {x y z : ℤ} (he : x ^ p + y ^ p + z ^ p = 0) :
    (x : ZMod q) = 0 ∨ (y : ZMod q) = 0 ∨ (z : ZMod q) = 0 := by
  by_contra! hn
  obtain ⟨hx, hy, hz⟩ := hn
  have heq := congrArg (Int.castRingHom (ZMod q)) he
  simp only [map_add, map_pow, map_zero, Int.coe_castRingHom] at heq
  apply no_sum_of_roots hc (kth_power hq hx) (kth_power hq hy) (pow_ne_zero _ hy)
  rw [eq_neg_of_add_eq_zero_left heq, ← ho.neg_pow]
  exact kth_power hq (neg_ne_zero.mpr hz)

end Auxiliary

private lemma impossible_at_zero {p q k : ℕ} [Fact q.Prime] (hp : p.Prime) (ho : Odd p)
    (hq : q = k * p + 1) (hn : p ^ k % q ≠ 1)
    (hc : ∀ r : ℕ, r < q → r ^ k % q = 1 → (r + 1) ^ k % q ≠ 1)
    {x y z : ℤ} (he : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (hpx : ¬ (p : ℤ) ∣ x) (hpy : ¬ (p : ℤ) ∣ y) (hpz : ¬ (p : ℤ) ∣ z)
    (hz : (z : ZMod q) = 0) : False := by
  have hx := cast_ne_zero hxz hz
  have hy := cast_ne_zero hyz hz
  -- Since q divides z, the pure powers x + z and y + z reduce to x and y.
  have hxpow := root_of_sum hp hq hx hz
    (split_powers hp ho (x := x) (y := z) (z := y)
      (by rw [add_right_comm]; exact he) hxz hpy).1
  have hypow := root_of_sum hp hq hy hz
    (split_powers hp ho (x := y) (y := z) (z := x)
      (by rw [add_comm _ (x ^ p), ← add_assoc]; exact he) hyz hpx).1
  obtain ⟨hsum, hco⟩ := split_powers hp ho he hxy hpz
  have hzero : (x : ZMod q) + y = 0 := by
    by_contra hne
    apply no_sum_of_roots hc hxpow hypow hy
    rw [← Int.cast_add] at hne ⊢
    exact kth_of_int_power hp hq hne hsum
  -- Thus the cofactor reduces to p times a power of x. Raising to k
  -- cancels the contribution from x, forcing p ^ k = 1 modulo q.
  have hpq : (p : ZMod q) ≠ 0 := by
    intro heq
    have h : ((k * p + 1 : ℕ) : ZMod q) = 0 := by rw [← hq, ZMod.natCast_self]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, heq, mul_zero, zero_add] at h
    exact one_ne_zero h
  have hne : (cofactor p x y : ZMod q) ≠ 0 := by
    rw [cofactor_mod hzero]
    exact mul_ne_zero hpq (pow_ne_zero _ hx)
  have H := kth_of_int_power hp hq hne hco
  rw [cofactor_mod hzero, mul_pow, ← pow_mul, mul_comm (p - 1) k, pow_mul,
    hxpow, one_pow, mul_one] at H
  apply hn
  apply mod_one (q := q)
  rw [Nat.cast_pow, H]

private lemma impossible {p q k : ℕ} (hp : p.Prime) (ho : Odd p)
    (hprime : q.Prime) (hq : q = k * p + 1) (hn : p ^ k % q ≠ 1)
    (hc : ∀ r : ℕ, r < q → r ^ k % q = 1 → (r + 1) ^ k % q ≠ 1)
    {x y z : ℤ} (he : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (hpx : ¬ (p : ℤ) ∣ x) (hpy : ¬ (p : ℤ) ∣ y) (hpz : ¬ (p : ℤ) ∣ z) : False := by
  let _ : Fact q.Prime := ⟨hprime⟩
  rcases some_zero ho hq hc he with hx | hy | hz
  · exact impossible_at_zero hp ho hq hn hc
      (by rw [add_comm _ (x ^ p), ← add_assoc]; exact he) hyz hxy.symm hxz.symm hpy hpz hpx hx
  · exact impossible_at_zero hp ho hq hn hc
      (by rw [add_right_comm]; exact he) hxz hxy hyz.symm hpx hpz hpy hy
  · exact impossible_at_zero hp ho hq hn hc he hxy hxz hyz hpx hpy hpz hz

end GermainFirstCase

-- Finite verification of Sophie Germain's auxiliary prime conditions.
private noncomputable def sgAll (f : ℕ → Bool) : ℕ → Bool :=
  Nat.rec true (fun n prev => f n && prev)

private theorem sgAll_spec {f : ℕ → Bool} {n : ℕ} (h : sgAll f n = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && sgAll f n) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.1
    · exact ih h.2 lt

private noncomputable def sgBlocks (f : ℕ → Bool) (n : ℕ) : Bool :=
  sgAll (fun b => sgAll (fun i => f (100 * b + i)) 100) (n / 100 + 1)

private theorem sgBlocks_spec {f : ℕ → Bool} {n : ℕ} (h : sgBlocks f n = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  have hb := sgAll_spec h (show i / 100 < n / 100 + 1 by omega)
  have hj := sgAll_spec hb (show i % 100 < 100 by omega)
  rwa [Nat.div_add_mod] at hj

private noncomputable def sgPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && sgAll (fun i => n % (i + 2) != 0) (n.sqrt - 1)

private theorem sgPrime_spec {n : ℕ} (h : sgPrime n = true) : n.Prime := by
  rw [sgPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro m hm hle hd
  have hne := sgAll_spec h.2 (show m - 2 < n.sqrt - 1 by omega)
  rw [Nat.sub_add_cancel hm, Nat.mod_eq_zero_of_dvd hd] at hne
  contradiction

private noncomputable def sgTest (p k : ℕ) : Bool :=
  let q := k * p + 1
  sgPrime q && decide (p ^ k % q ≠ 1) &&
    sgBlocks (fun r => r ^ k % q != 1 || (r + 1) ^ k % q != 1) q

private noncomputable def sgStep (p : ℕ) : Bool :=
  decide (p < 5) || !decide p.Prime ||
    [2, 4, 8, 10, 14, 16, 20, 22, 26, 34, 38].any (sgTest p)

private theorem sgExtend {a b : ℕ}
    (old : ∀ p < a, sgStep p = true)
    (batch : sgAll (fun i => sgStep (i + a)) (b - a) = true) :
    ∀ p < b, sgStep p = true := by
  intro p hp
  by_cases h : p < a
  · exact old p h
  · have ht := sgAll_spec batch (show p - a < b - a by omega)
    rwa [Nat.sub_add_cancel (Nat.le_of_not_lt h)] at ht

private theorem sg0 : ∀ p < 0, sgStep p = true := by omega

private theorem sg100 : ∀ p < 100, sgStep p = true :=
  sgExtend sg0 (by decide +kernel)

private theorem sg150 : ∀ p < 150, sgStep p = true :=
  sgExtend sg100 (by decide +kernel)

private theorem sg190 : ∀ p < 190, sgStep p = true :=
  sgExtend sg150 (by decide +kernel)

private theorem sg210 : ∀ p < 210, sgStep p = true :=
  sgExtend sg190 (by decide +kernel)

private theorem sg225 : ∀ p < 225, sgStep p = true :=
  sgExtend sg210 (by decide +kernel)

private theorem sg245 : ∀ p < 245, sgStep p = true :=
  sgExtend sg225 (by decide +kernel)

private theorem sg260 : ∀ p < 260, sgStep p = true :=
  sgExtend sg245 (by decide +kernel)

private theorem sg280 : ∀ p < 280, sgStep p = true :=
  sgExtend sg260 (by decide +kernel)

private theorem sg301 : ∀ p < 301, sgStep p = true :=
  sgExtend sg280 (by decide +kernel)

private theorem sgCert (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (h300 : p ≤ 300) :
    ∃ q k : ℕ, q.Prime ∧ q = k * p + 1 ∧ p ^ k % q ≠ 1 ∧
    ∀ r : ℕ, r < q → r ^ k % q = 1 → (r + 1) ^ k % q ≠ 1 := by
  have h := sg301 p (Nat.lt_succ_of_le h300)
  simp only [sgStep, hp, Nat.not_lt.mpr h5, decide_false, decide_true, Bool.not_true,
    Bool.false_or, List.any_eq_true] at h
  obtain ⟨k, _, hk⟩ := h
  simp only [sgTest, Bool.and_eq_true, decide_eq_true_eq] at hk
  refine ⟨k * p + 1, k, sgPrime_spec hk.1.1, rfl, hk.1.2, ?_⟩
  intro r hr he
  have ht := sgBlocks_spec hk.2 hr
  simpa [he] using ht


theorem OMA.solution : OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro p x y z h300 hp h5 _ _ _ _ _ hxy hxz hyz _ hpx hpy hpz he
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨q, k, hprime, hq, hn, hc⟩ := sgCert p hp h5 h300
  have he' : (x : ℤ) ^ p + (y : ℤ) ^ p + (-(z : ℤ)) ^ p = 0 := by
    rw [ho.neg_pow, ← sub_eq_add_neg, sub_eq_zero]
    exact_mod_cast he
  exact GermainFirstCase.impossible hp ho hprime hq hn hc he' hxy.isCoprime
    hxz.isCoprime.neg_right hyz.isCoprime.neg_right
    (by exact_mod_cast hpx) (by exact_mod_cast hpy) (by rw [dvd_neg]; exact_mod_cast hpz)

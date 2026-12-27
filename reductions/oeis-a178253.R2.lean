import OMAStatements.S_oeis_a178253

-- Reduction oeis-a178253.R2 of A178253: a(n) is the least positive integer m such that (A001969(n))^m is in A000069.
-- Credit: @teamwong111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a178253_R2

/- A finite counting reduction. Write N = 2^(2k), x = y^(6^k).
   We count roots y that give x = 1 + N modulo N² and whose upper blocks
   (after deleting 4k bits of x^m) reproduce the complement of the
   Thue-Morse word on m mod N for L terms. Each estimate is needed
   only at arbitrarily large scales, and the scales may differ.

   For k ≥ 1 we separate roots divisible by 3 from units at 3. In the first case
   x is divisible by 3^(6^k), in the second it is 1 modulo 3^(k+1).
   A single counterexample forces at least a fixed positive multiple of N roots in one
   fixed class at EVERY sufficiently large scale. -/

def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K, ∃ L : ℕ, ∀ S : Finset ℕ,
    (∀ y ∈ S, 3 ∣ y ∧ Odd y ∧ 1 < y ∧ y ≤ 2 ^ (2 ^ (5 * k)) ∧
      let N := 2 ^ (2 * k)
      let x := y ^ (6 ^ k)
      x ≡ 1 + N [MOD N ^ 2] ∧
      ∀ m : ℕ, 0 < m → m ≤ L →
        (Nat.digits 2 (x ^ m / N ^ 2)).sum % 2 ≠ (Nat.digits 2 (m % N)).sum % 2) →
    S.card < 2 ^ (2 * k - K)

def H2 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K, ∃ L : ℕ, ∀ S : Finset ℕ,
    (∀ y ∈ S, ¬ 3 ∣ y ∧ Odd y ∧ 1 < y ∧ y ≤ 2 ^ (2 ^ (5 * k)) ∧
      let N := 2 ^ (2 * k)
      let x := y ^ (6 ^ k)
      x ≡ 1 + N [MOD N ^ 2] ∧
      ∀ m : ℕ, 0 < m → m ≤ L →
        (Nat.digits 2 (x ^ m / N ^ 2)).sum % 2 ≠ (Nat.digits 2 (m % N)).sum % 2) →
    S.card < 2 ^ (2 * k - K)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a178253.R1.lean#L118-L151 (via LTS Wiki)
lemma digits_two_add_pow_of_lt {a b k : ℕ} (ha : a < 2 ^ k) (hb : 0 < b) :
    (Nat.digits 2 (a + 2 ^ k * b)).sum = (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  induction k generalizing a with
  | zero =>
    simp at ha
    subst ha
    simp
  | succ k ih =>
    have h2 : 1 < 2 := by norm_num
    rw [pow_succ', mul_assoc]
    have ha_div : a / 2 < 2 ^ k := by
      rw [pow_succ'] at ha
      omega
    have hsplit : a + 2 * (2 ^ k * b) = a % 2 + 2 * (a / 2 + 2 ^ k * b) := by omega
    rw [hsplit]
    have hmod : a % 2 < 2 := Nat.mod_lt a (by norm_num)
    have hpos : 0 < a / 2 + 2 ^ k * b := by
      have : 0 < 2 ^ k * b := by positivity
      omega
    rw [Nat.digits_add 2 h2 (a % 2) (a / 2 + 2 ^ k * b) hmod (Or.inr hpos.ne')]
    rw [List.sum_cons, ih ha_div]
    have ha_decomp : a = a % 2 + 2 * (a / 2) := by omega
    rcases eq_or_ne (a / 2) 0 with hq | hq
    · have ha_lt : a < 2 := by omega
      rw [hq]
      simp only [Nat.digits_zero, List.sum_nil, zero_add]
      rcases eq_or_ne a 0 with rfl | ha0
      · simp
      · have : Nat.digits 2 a = [a] := Nat.digits_of_lt 2 a ha0 ha_lt
        rw [this]
        simp [Nat.mod_eq_of_lt ha_lt]
    · conv_rhs => rw [ha_decomp]
      rw [Nat.digits_add 2 h2 (a % 2) (a / 2) hmod (Or.inr hq), List.sum_cons]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H1.R3.lean#L175-L190 (via LTS Wiki)
theorem pow_modEq_linear_of_dvd {M q : ℕ} (hM : 1 ≤ M) (hq : q ∣ M - 1) (j : ℕ) :
    M ^ j ≡ 1 + j * (M - 1) [MOD q ^ 2] := by
  obtain ⟨s, hs⟩ := hq
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    have hM_eq : M = 1 + q * s := by omega
    have hstep := ih.mul_right M
    rw [← pow_succ] at hstep
    have hexp : (1 + j * (M - 1)) * M = (1 + (j + 1) * (M - 1)) + q ^ 2 * (j * s * s) := by
      rw [hs, hM_eq]
      ring
    rw [hexp] at hstep
    have hzero : q ^ 2 * (j * s * s) ≡ 0 [MOD q ^ 2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (q ^ 2) _)
    exact hstep.trans (by simpa only [add_zero] using (Nat.ModEq.refl _).add hzero)

lemma split_weight {a k : ℕ} (b : ℕ) (ha : a < 2 ^ k) :
    (Nat.digits 2 (a + 2 ^ k * b)).sum = (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · exact digits_two_add_pow_of_lt ha hb

lemma suffix {x t : ℕ} (ht : 0 < t) (h : x ≡ 1 + 2 ^ t [MOD (2 ^ t) ^ 2]) (m : ℕ) :
    (Nat.digits 2 (x ^ m)).sum = 1 + (Nat.digits 2 (m % 2 ^ t)).sum +
      (Nat.digits 2 (x ^ m / (2 ^ t) ^ 2)).sum := by
  have hN : 1 < 2 ^ t := Nat.one_lt_two_pow ht.ne'
  have hl := pow_modEq_linear_of_dvd (M := 1 + 2 ^ t) (q := 2 ^ t)
    (by omega) (by simp) m
  rw [Nat.add_sub_cancel_left, mul_comm m] at hl
  have hz := ((Nat.mod_modEq m (2 ^ t)).symm.mul_left' (2 ^ t)).add_left 1
  rw [← pow_two] at hz
  have hm := ((h.pow m).trans hl).trans hz
  have hr := Nat.mod_lt m (by positivity : 0 < 2 ^ t)
  have hlt : 1 + 2 ^ t * (m % 2 ^ t) < (2 ^ t) ^ 2 := by
    have hu := Nat.mul_le_mul_left (2 ^ t) (Nat.succ_le_of_lt hr)
    rw [Nat.mul_succ] at hu
    rw [pow_two]
    omega
  have he : x ^ m % (2 ^ t) ^ 2 = 1 + 2 ^ t * (m % 2 ^ t) :=
    Eq.trans hm (Nat.mod_eq_of_lt hlt)
  have hx := Nat.mod_add_div (x ^ m) ((2 ^ t) ^ 2)
  rw [he] at hx
  rw [← pow_mul] at hx hlt ⊢
  conv_lhs => rw [← hx]
  rw [split_weight _ hlt, split_weight _ hN]
  rfl

lemma initial_order {b : ℕ} (hb : 1 < b) (ho : Odd b) :
    ∃ a c : ℕ, 2 ≤ a ∧ Odd c ∧ b ^ 2 = 1 + 2 ^ a * c := by
  obtain ⟨u, hu⟩ := ho
  have hu0 : 0 < u := by omega
  obtain ⟨r, c, hc, he⟩ := Nat.exists_eq_two_pow_mul_odd
    (by positivity : u * (u + 1) ≠ 0)
  refine ⟨r + 2, c, by omega, hc, ?_⟩
  rw [hu, pow_add]
  nlinarith [he]

lemma lift_order {B a c : ℕ} (ha : 2 ≤ a) (hc : Odd c) (h : B = 1 + 2 ^ a * c)
    (s : ℕ) : ∃ d : ℕ, Odd d ∧ B ^ (2 ^ s) = 1 + 2 ^ (a + s) * d := by
  induction s with
  | zero => exact ⟨c, hc, by simpa using h⟩
  | succ s ih =>
    obtain ⟨d, hd, he⟩ := ih
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ a + s)
    refine ⟨d + 2 * (2 ^ j * d ^ 2), hd.add_even (even_two.mul_right _), ?_⟩
    rw [pow_succ, pow_mul, he, ← Nat.add_assoc, hj, pow_succ, pow_add]
    ring

lemma normalize {B N d : ℕ} (he : B = 1 + N * d) {r : ℕ}
    (hi : d * r ≡ 1 [MOD N]) : B ^ r ≡ 1 + N [MOD N ^ 2] := by
  have hl := pow_modEq_linear_of_dvd (M := B) (q := N) (by omega)
    (by rw [he, Nat.add_sub_cancel_left]; exact dvd_mul_right _ _) r
  have hb : B - 1 = N * d := by omega
  rw [hb, show r * (N * d) = N * (d * r) by ring] at hl
  have hh := (hi.mul_left' N).add_left 1
  rw [← pow_two, mul_one] at hh
  exact hl.trans hh

lemma height_bound {b k K u r j : ℕ} (hb : b ≤ K) (hk : K ≤ k) (hu : u ≤ k)
    (hr : r < 2 ^ (2 * k)) (hj : j < 2 ^ (2 * k - K)) :
    b ^ (2 ^ u * (r + 2 ^ (2 * k) * j)) ≤ 2 ^ (2 ^ (5 * k)) := by
  have h1 : r + 2 ^ (2 * k) * j ≤ 2 ^ (2 * k + (2 * k - K)) := by
    rw [pow_add]
    have h2 := Nat.mul_le_mul_left (2 ^ (2 * k)) (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at h2
    omega
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hu
  have h3 : b ≤ 2 ^ (2 ^ K) :=
    le_trans hb (le_trans Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
  apply le_trans (Nat.pow_le_pow_left h3 _)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hh := Nat.mul_le_mul_left (2 ^ K) (Nat.mul_le_mul h2 h1)
  rw [← pow_add, ← pow_add, show K + (k + (2 * k + (2 * k - K))) = 5 * k by omega] at hh
  exact hh

/- With b² = 1 + 2^a c, square 2k-a more times. For the resulting
   1 + N d we can invert the odd coefficient 3^k d modulo N.
   The inverse gives a whole progression of exponents, so the lower
   bound counts distinct roots even before taking their 6^k-th powers. -/
lemma many_roots {b a c : ℕ} (hb : 1 < b) (ho : Odd b) (ha : 2 ≤ a)
    (hc : Odd c) (he : b ^ 2 = 1 + 2 ^ a * c)
    (bad : ∀ m : ℕ, 0 < m → ¬ Odd (Nat.digits 2 (b ^ m)).sum)
    {k K : ℕ} (hK : max a b ≤ K) (hk : K ≤ k) :
    ∃ S : Finset ℕ, S.card = 2 ^ (2 * k - K) ∧
      ∀ y ∈ S, (3 ∣ y ↔ 3 ∣ b) ∧ Odd y ∧ 1 < y ∧ y ≤ 2 ^ (2 ^ (5 * k)) ∧
        let N := 2 ^ (2 * k)
        let x := y ^ (6 ^ k)
        x ≡ 1 + N [MOD N ^ 2] ∧
        ∀ m : ℕ, 0 < m →
          (Nat.digits 2 (x ^ m / N ^ 2)).sum % 2 ≠ (Nat.digits 2 (m % N)).sum % 2 := by
  let N := 2 ^ (2 * k)
  let u := k + 1 - a
  have hN : 1 < N := Nat.one_lt_two_pow (by omega)
  have hp : 0 < N := by omega
  obtain ⟨d, hd, hdB⟩ := lift_order ha hc he (2 * k - a)
  rw [show a + (2 * k - a) = 2 * k by omega] at hdB
  have hcN : Nat.Coprime (d * 3 ^ k) N :=
    (Nat.coprime_two_right.mpr (hd.mul (by decide : Odd (3 : ℕ)).pow)).pow_right _
  obtain ⟨r, hr, hinv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcN hN
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro h; simp [h] at hinv)
  let f := fun j : ℕ => b ^ (2 ^ u * (r + N * j))
  have hf : StrictMono f := by
    intro i j hij
    exact Nat.pow_lt_pow_right hb (Nat.mul_lt_mul_of_pos_left
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hp) r) (by positivity))
  refine ⟨(Finset.range (2 ^ (2 * k - K))).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range]
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  let e := 2 ^ u * (r + N * j)
  have hep : 0 < e := by unfold e; positivity
  have hnorm : (b ^ e) ^ (6 ^ k) ≡ 1 + N [MOD N ^ 2] := by
    have hi : d * 3 ^ k * r ≡ 1 [MOD N] :=
      hinv.trans (Nat.mod_eq_of_lt hN).symm
    have hj0 : N * j ≡ 0 [MOD N] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have hjr : r + N * j ≡ r [MOD N] := by simpa only [add_zero] using hj0.add_left r
    have hz := (hjr.mul_left (d * 3 ^ k)).trans hi
    rw [mul_assoc d] at hz
    have hexp : e * 6 ^ k = 2 * 2 ^ (2 * k - a) * (3 ^ k * (r + N * j)) := by
      have hpow : 2 ^ u * 2 ^ k = 2 * 2 ^ (2 * k - a) := by
        rw [← pow_add, ← pow_succ', show u + k = 2 * k - a + 1 by unfold u; omega]
      unfold e
      rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow, ← hpow]
      ring
    rw [← pow_mul b e, hexp, pow_mul b (2 * 2 ^ (2 * k - a)), pow_mul b 2]
    exact normalize hdB hz
  refine ⟨⟨Nat.prime_three.dvd_of_dvd_pow, fun h => h.trans (dvd_pow_self b hep.ne')⟩,
    ho.pow, one_lt_pow₀ hb hep.ne', height_bound (by omega) hk (by unfold u; omega)
      hr (Finset.mem_range.mp hj), hnorm, ?_⟩
  intro m hm
  have hbad := bad (e * 6 ^ k * m) (by positivity)
  rw [pow_mul, pow_mul b e, suffix (t := 2 * k) (by omega) hnorm m, Nat.odd_iff] at hbad
  change (Nat.digits 2 (((b ^ e) ^ (6 ^ k)) ^ m / N ^ 2)).sum % 2 ≠
    (Nat.digits 2 (m % N)).sum % 2
  unfold N
  omega

theorem odd_base (h1 : H1) (h2 : H2) {b : ℕ} (hb : 1 < b) (ho : Odd b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (b ^ m)).sum := by
  by_contra bad
  obtain ⟨a, c, ha, hc, he⟩ := initial_order hb ho
  have hbad : ∀ m : ℕ, 0 < m → ¬ Odd (Nat.digits 2 (b ^ m)).sum := by
    intro m hm
    exact fun h => bad ⟨m, hm, h⟩
  by_cases hd : 3 ∣ b
  · obtain ⟨k, hk, L, hl⟩ := h1 (max a b)
    obtain ⟨S, hs, hall⟩ := many_roots hb ho ha hc he hbad le_rfl hk
    apply (Nat.not_lt.mpr hs.ge)
    apply hl
    intro y hy
    obtain ⟨h3, hodd, hlt, hle, hm, hpat⟩ := hall y hy
    exact ⟨h3.mpr hd, hodd, hlt, hle, hm, fun m h _ => hpat m h⟩
  · obtain ⟨k, hk, L, hl⟩ := h2 (max a b)
    obtain ⟨S, hs, hall⟩ := many_roots hb ho ha hc he hbad le_rfl hk
    apply (Nat.not_lt.mpr hs.ge)
    apply hl
    intro y hy
    obtain ⟨h3, hodd, hlt, hle, hm, hpat⟩ := hall y hy
    exact ⟨mt h3.mp hd, hodd, hlt, hle, hm, fun m h _ => hpat m h⟩

lemma shift {r n : ℕ} (hn : 0 < n) :
    (Nat.digits 2 (2 ^ r * n)).sum = (Nat.digits 2 n).sum := by
  rw [Nat.digits_base_pow_mul (by decide) hn]
  simp

lemma positive_base (h1 : H1) (h2 : H2) {x : ℕ} (hx : 0 < x) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (x ^ m)).sum := by
  obtain ⟨r, b, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  have hb : 0 < b := ho.pos
  rcases eq_or_lt_of_le (show 1 ≤ b from hb) with h | h
  · subst b
    refine ⟨1, by decide, ?_⟩
    rw [pow_one, shift (by decide)]
    decide
  obtain ⟨m, hm, hod⟩ := odd_base h1 h2 h ho
  refine ⟨m, hm, ?_⟩
  rw [mul_pow, ← pow_mul, shift (by positivity)]
  exact hod

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178253.main := by
  intro h1 h2 n hn
  have hi : Set.Infinite {j : ℕ | OMA.S_oeis_a178253.IsEvil j} := by
    refine Set.infinite_of_forall_exists_gt fun M => ⟨2 ^ M * 3, ?_, ?_⟩
    · change Even (Nat.digits 2 (2 ^ M * 3)).sum
      rw [shift (by decide)]
      decide
    · have : M < 2 ^ M := Nat.lt_two_pow_self
      omega
  have hpos : 0 < OMA.S_oeis_a178253.evil n := by
    have hlt := Nat.nth_strictMono hi (by omega : 0 < n - 1)
    exact lt_of_le_of_lt (Nat.zero_le _) hlt
  exact positive_base h1 h2 hpos

end OMA.R_oeis_a178253_R2

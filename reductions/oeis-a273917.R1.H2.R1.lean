import OMAReductions.R_oeis_a273917_R1

-- Reduction oeis-a273917.R1.H2.R1
-- Credit: @justinehler

/-
# Reduction `oeis-a273917.R1.H2.R1`

Substantive algebraic-number-theoretic reduction of `oeis-a273917.R1.H2` (Zhi-Wei Sun's conjecture
that every `n > 10000` has at least two representations as `w^2 + 3*x^2 + y^4 + z^5` with `w > 0`):

1. **Fermat's theorem for `w^2 + 3*x^2`**: proves unconditionally from scratch (via order-3
   elements in `(ZMod p)ˣ` and Thue's pigeonhole lemma) that every prime `p ≡ 1 (mod 3)` has
   a representation `p = w^2 + 3*x^2` with `w > 0` and `x > 0`.
2. **Norm-3 composition & multiplicity criteria (`IsPosNorm3`, `IsMultiPosNorm3`)**: using
   Brahmagupta-Fibonacci composition in `ℤ[√-3]`, proves that:
   - every `m` satisfying `IsPosNorm3 m` (every prime `q ≡ 2 (mod 3)` has even valuation, and
     either `Even (v_3 m)`, `2 ∣ m`, or some prime `p ≡ 1 (mod 3)` divides `m`) has a
     representation `m = w^2 + 3*x^2` with `w > 0`;
   - every `m` satisfying `IsMultiPosNorm3 m` has at least TWO distinct representations
     `m = w^2 + 3*x^2` with `w > 0`.
3. **Shift-collision & direct-norm elimination**: proves unconditionally that `a n ≥ 2` holds
   for every `n > 10000` whenever `IsMultiPosNorm3 n` OR `∃ k ≥ 1, k^20 < n ∧ IsPosNorm3 (n - k^20)`
   (using the shift collision `(k^5)^4 + 0^5 = 0^4 + (k^4)^5 = k^20`; in particular, `k = 1`
   eliminates every odd `n > 10000` with `IsNorm3 (n - 1)` and every even `n > 10000` with
   `IsPosNorm3 (n - 1)`). Eliminates `Set.ncard`, `P`, `a`, and the 39-element exception set.
4. **Structural parity split**:
   - `H1`: remaining odd `n > 10000` (with `¬ IsMultiPosNorm3 n` and `¬ IsNorm3 (n - 1)`),
     reduced to pure prime-factorization norm-3 shift existence;
   - `H2`: remaining even `n > 10000` (with `¬ IsMultiPosNorm3 n` and `¬ IsPosNorm3 (n - 1)`),
     reduced to pure prime-factorization norm-3 shift existence.
-/

namespace OMA.R_oeis_a273917_R1_H2_R1

open OMA.S_oeis_a273917

-- ============================================================================
-- Section 1: Fermat's theorem for w^2 + 3*x^2 on primes p ≡ 1 (mod 3)
-- ============================================================================

private lemma exists_sq_add_three_dvd_of_prime_mod_three_eq_one {p : ℕ}
    (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ r : ℕ, ((r : ZMod p) ^ 2 + 3 : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hdvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [hcard]
    omega
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  let u : ZMod p := (ζ : ZMod p)
  have hu3 : u ^ 3 = 1 := by
    have h1 : ζ ^ 3 = 1 := by
      rw [← hζ]
      exact pow_orderOf_eq_one ζ
    simpa [u] using congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h1
  have hu_ne : u ≠ 1 := by
    intro h1
    have hζ1 : ζ = 1 := Units.ext h1
    rw [hζ1, orderOf_one] at hζ
    omega
  have hquad : u ^ 2 + u + 1 = 0 := by
    have hfac : (u - 1) * (u ^ 2 + u + 1) = 0 := by
      calc (u - 1) * (u ^ 2 + u + 1) = u ^ 3 - 1 := by ring
        _ = 1 - 1 := by rw [hu3]
        _ = 0 := sub_self 1
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu_ne)
  let s : ZMod p := 2 * u + 1
  refine ⟨s.val, ?_⟩
  rw [ZMod.natCast_zmod_val]
  calc s ^ 2 + 3 = 4 * (u ^ 2 + u + 1) := by dsimp [s]; ring
    _ = 4 * 0 := by rw [hquad]
    _ = 0 := mul_zero 4

private lemma not_sq_add_three_sq_eq_two_mul_odd (u v p : ℕ) (hp : p % 2 = 1) :
    u ^ 2 + 3 * v ^ 2 ≠ 2 * p := by
  intro h
  have hu : u = 2 * (u / 2) + u % 2 := (Nat.div_add_mod u 2).symm
  have hv : v = 2 * (v / 2) + v % 2 := (Nat.div_add_mod v 2).symm
  have hu_lt : u % 2 < 2 := Nat.mod_lt u (by decide)
  have hv_lt : v % 2 < 2 := Nat.mod_lt v (by decide)
  have hmod : (u ^ 2 + 3 * v ^ 2) % 4 = (2 * p) % 4 := congrArg (· % 4) h
  have h2p : (2 * p) % 4 = 2 := by omega
  rw [h2p] at hmod
  interval_cases hru : u % 2 <;> interval_cases hrv : v % 2
  · have : (u ^ 2 + 3 * v ^ 2) % 4 = 0 := by
      rw [hu, hv]; ring_nf; omega
    omega
  · have : (u ^ 2 + 3 * v ^ 2) % 4 = 3 := by
      rw [hu, hv]; ring_nf; omega
    omega
  · have : (u ^ 2 + 3 * v ^ 2) % 4 = 1 := by
      rw [hu, hv]; ring_nf; omega
    omega
  · have : (u ^ 2 + 3 * v ^ 2) % 4 = 0 := by
      rw [hu, hv]; ring_nf; omega
    omega

private lemma fermat_sq_add_three_sq {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ w x : ℕ, 0 < w ∧ 0 < x ∧ w ^ 2 + 3 * x ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := exists_sq_add_three_dvd_of_prime_mod_three_eq_one hp hp3
  let k : ℕ := Nat.sqrt p
  let S : Finset (ℕ × ℕ) := Finset.range (k + 1) ×ˢ Finset.range (k + 1)
  have hcard : (Finset.univ : Finset (ZMod p)).card < S.card := by
    rw [Finset.card_univ, ZMod.card p, Finset.card_product, Finset.card_range]
    have hlt := Nat.lt_succ_sqrt p
    simpa [k, sq] using hlt
  let f : ℕ × ℕ → ZMod p := fun ab => (ab.1 : ZMod p) + (r : ZMod p) * (ab.2 : ZMod p)
  obtain ⟨ab₁, hab₁, ab₂, hab₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun _ _ => Finset.mem_univ _)
  let U : ℤ := (ab₁.1 : ℤ) - (ab₂.1 : ℤ)
  let V : ℤ := (ab₁.2 : ℤ) - (ab₂.2 : ℤ)
  have hUV_mod : (U : ZMod p) + (r : ZMod p) * (V : ZMod p) = 0 := by
    have hsub : f ab₁ - f ab₂ = 0 := sub_eq_zero.mpr hfeq
    simpa [f, U, V, sub_eq_add_neg, mul_add, add_assoc, add_left_comm, add_comm] using hsub
  have hU_eq : (U : ZMod p) = -((r : ZMod p) * (V : ZMod p)) := eq_neg_of_add_eq_zero_left hUV_mod
  have hzero : ((U ^ 2 + 3 * V ^ 2 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hU_eq]
    calc (-((r : ZMod p) * (V : ZMod p))) ^ 2 + 3 * (V : ZMod p) ^ 2
        = ((r : ZMod p) ^ 2 + 3) * (V : ZMod p) ^ 2 := by ring
      _ = 0 * (V : ZMod p) ^ 2 := by rw [hr]
      _ = 0 := zero_mul _
  have hdvdZ : (p : ℤ) ∣ U ^ 2 + 3 * V ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  let u : ℕ := U.natAbs
  let v : ℕ := V.natAbs
  have hcast : ((u ^ 2 + 3 * v ^ 2 : ℕ) : ℤ) = U ^ 2 + 3 * V ^ 2 := by
    push_cast [u, v]
    rw [sq_abs, sq_abs]
  have hdvd : p ∣ u ^ 2 + 3 * v ^ 2 := by
    rw [← Int.natCast_dvd_natCast, hcast]
    exact hdvdZ
  have hpos : 0 < u ^ 2 + 3 * v ^ 2 := by
    have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
      by_contra h0
      push Not at h0
      have hU0 : U = 0 := Int.natAbs_eq_zero.mp h0.1
      have hV0 : V = 0 := Int.natAbs_eq_zero.mp h0.2
      have h1 : ab₁.1 = ab₂.1 := by omega
      have h2 : ab₁.2 = ab₂.2 := by omega
      exact hne (Prod.ext h1 h2)
    rcases huv_ne with hu | hv
    · have : 0 < u ^ 2 := Nat.pos_of_ne_zero (pow_ne_zero 2 hu)
      omega
    · have : 0 < v ^ 2 := Nat.pos_of_ne_zero (pow_ne_zero 2 hv)
      omega
  have ha1 : ab₁.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hab₁).1)
  have hb1 : ab₁.2 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hab₁).2)
  have ha2 : ab₂.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hab₂).1)
  have hb2 : ab₂.2 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hab₂).2)
  have hu_le : u ≤ k := by dsimp [u, U]; omega
  have hv_le : v ≤ k := by dsimp [v, V]; omega
  have hk_sq_lt : k ^ 2 < p := by
    have hle : k ^ 2 ≤ p := by simpa [k, sq] using Nat.sqrt_le p
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hkdvd : k ∣ p := ⟨k, by simpa [sq] using heq.symm⟩
    rcases hp.eq_one_or_self_of_dvd k hkdvd with hk1 | hkp
    · rw [hk1, one_pow] at heq
      have := hp.two_le
      omega
    · rw [hkp] at heq
      have := hp.two_le
      nlinarith
  have hlt4p : u ^ 2 + 3 * v ^ 2 < 4 * p := by
    have hu2 : u ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hu_le 2
    have hv2 : v ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hv_le 2
    omega
  obtain ⟨m, hm⟩ := hdvd
  have hm_range : m = 1 ∨ m = 2 ∨ m = 3 := by
    have hp_pos : 0 < p := hp.pos
    have hm_pos : 0 < m := by nlinarith
    have hm_lt : m < 4 := by nlinarith
    omega
  have hp_odd : p % 2 = 1 := by
    have hp2 : p ≠ 2 := by omega
    exact Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rcases hm_range with rfl | rfl | rfl
  · rw [mul_one] at hm
    have hu_pos : 0 < u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      rw [hu0] at hm
      omega
    have hv_pos : 0 < v := by
      by_contra h0
      have hv0 : v = 0 := by omega
      rw [hv0] at hm
      have hsq : u ^ 2 = p := by omega
      have hudvd : u ∣ p := ⟨u, by simpa [sq] using hsq.symm⟩
      rcases hp.eq_one_or_self_of_dvd u hudvd with hu1 | hup
      · rw [hu1] at hsq; have h2 := hp.two_le; omega
      · rw [hup] at hsq; have h2 := hp.two_le; nlinarith only [hsq, h2]
    exact ⟨u, v, hu_pos, hv_pos, hm⟩
  · exfalso
    exact not_sq_add_three_sq_eq_two_mul_odd u v p hp_odd (by linarith only [hm])
  · have h3u2 : 3 ∣ u ^ 2 := ⟨p - v ^ 2, by omega⟩
    have h3u : 3 ∣ u := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3u2
    obtain ⟨u', hu'⟩ := h3u
    have hrep : v ^ 2 + 3 * u' ^ 2 = p := by
      have hm' : (3 * u') ^ 2 + 3 * v ^ 2 = p * 3 := by rwa [← hu']
      nlinarith only [hm']
    have hv_pos : 0 < v := by
      by_contra h0
      have hv0 : v = 0 := by omega
      rw [hv0] at hrep
      omega
    have hu'_pos : 0 < u' := by
      by_contra h0
      have hu0 : u' = 0 := by omega
      rw [hu0] at hrep
      have hsq : v ^ 2 = p := by omega
      have hvdvd : v ∣ p := ⟨v, by simpa [sq] using hsq.symm⟩
      rcases hp.eq_one_or_self_of_dvd v hvdvd with hv1 | hvp
      · rw [hv1] at hsq; have h2 := hp.two_le; omega
      · rw [hvp] at hsq; have h2 := hp.two_le; nlinarith only [hsq, h2]
    exact ⟨v, u', hv_pos, hu'_pos, hrep⟩

-- ============================================================================
-- Section 2: Brahmagupta-Fibonacci composition and norm-3 factorization criteria
-- ============================================================================

private def IsNorm3 (m : ℕ) : Prop :=
  0 < m ∧ ∀ p ∈ m.primeFactors, p % 3 = 2 → Even (m.factorization p)

private def IsPosNorm3 (m : ℕ) : Prop :=
  IsNorm3 m ∧ (Even (m.factorization 3) ∨ 2 ∣ m ∨ ∃ p ∈ m.primeFactors, p % 3 = 1)

private def IsMultiPosNorm3 (m : ℕ) : Prop :=
  IsNorm3 m ∧
    ((2 ∣ m ∧ (Even (m.factorization 3) ∨ ∃ p ∈ m.primeFactors, p % 3 = 1)) ∨
     (Even (m.factorization 3) ∧
       ∃ p ∈ m.primeFactors, p % 3 = 1 ∧
         (2 ≤ m.factorization p ∨ ∃ q ∈ m.primeFactors, q % 3 = 1 ∧ q ≠ p)))

private def RepCop3 (m : ℕ) : Prop :=
  ∃ a b : ℕ, ¬ (3 ∣ a) ∧ a ^ 2 + 3 * b ^ 2 = m

private def RepCop3Pos (m : ℕ) : Prop :=
  ∃ a b : ℕ, ¬ (3 ∣ a) ∧ 0 < b ∧ a ^ 2 + 3 * b ^ 2 = m

private lemma repCop3_one : RepCop3 1 :=
  ⟨1, 0, by decide, by norm_num⟩

private lemma repCop3Pos_four : RepCop3Pos 4 :=
  ⟨1, 1, by decide, by decide, by norm_num⟩

private lemma repCop3_of_pos {m : ℕ} (h : RepCop3Pos m) : RepCop3 m := by
  obtain ⟨a, b, ha, _, heq⟩ := h
  exact ⟨a, b, ha, heq⟩

private lemma repCop3_sq {q : ℕ} (hq : ¬ (3 ∣ q)) : RepCop3 (q ^ 2) :=
  ⟨q, 0, hq, by ring⟩

private lemma repCop3Pos_of_prime_mod3_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    RepCop3Pos p := by
  obtain ⟨w, x, _, hx, heq⟩ := fermat_sq_add_three_sq hp hp3
  have hw3 : ¬ (3 ∣ w) := by
    intro h3
    obtain ⟨w', rfl⟩ := h3
    have h3p : 3 ∣ p := ⟨3 * w' ^ 2 + x ^ 2, by linarith⟩
    omega
  exact ⟨w, x, hw3, hx, heq⟩

private lemma repCop3_mul {u v : ℕ} (hu : RepCop3 u) (hv : RepCop3 v) : RepCop3 (u * v) := by
  obtain ⟨a, b, ha, rfl⟩ := hu
  obtain ⟨c, d, hc, rfl⟩ := hv
  refine ⟨a * c + 3 * b * d, Int.natAbs ((a : ℤ) * d - b * c), ?_, ?_⟩
  · intro h3
    have h3bd : 3 ∣ 3 * b * d := ⟨b * d, by ring⟩
    have hac : 3 ∣ a * c := (Nat.dvd_add_left h3bd).mp h3
    rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp hac with h | h
    · exact ha h
    · exact hc h
  · zify
    rw [sq_abs]
    ring

private lemma repCop3Pos_mul_left {u v : ℕ} (hu : RepCop3Pos u) (hv : RepCop3 v) :
    RepCop3Pos (u * v) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hu
  obtain ⟨c, d, hc, rfl⟩ := hv
  have hc_pos : 0 < c := by
    by_contra h0
    exact hc ⟨0, by omega⟩
  refine ⟨Int.natAbs ((a : ℤ) * c - 3 * b * d), a * d + b * c, ?_, by nlinarith, ?_⟩
  · intro h3
    have h3Z : (3 : ℤ) ∣ ((a : ℤ) * c - 3 * b * d) := by
      have := Int.natCast_dvd_natCast.mpr h3
      exact Int.dvd_natAbs.mp this
    have hacZ : (3 : ℤ) ∣ (a : ℤ) * c := by
      have : (a : ℤ) * c = ((a : ℤ) * c - 3 * b * d) + 3 * (b * d) := by ring
      rw [this]
      exact dvd_add h3Z (dvd_mul_right 3 _)
    have hac : 3 ∣ a * c := by exact_mod_cast hacZ
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hac with h | h
    · exact ha h
    · exact hc h
  · zify
    rw [sq_abs]
    ring

private lemma exists_two_of_repCop3Pos_mul {u v : ℕ} (hu : RepCop3Pos u) (hv : RepCop3Pos v) :
    ∃ w₁ x₁ w₂ x₂ : ℕ, 0 < w₁ ∧ 0 < w₂ ∧ (w₁, x₁) ≠ (w₂, x₂) ∧
      w₁ ^ 2 + 3 * x₁ ^ 2 = u * v ∧ w₂ ^ 2 + 3 * x₂ ^ 2 = u * v := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hu
  obtain ⟨c, d, hc, hd, rfl⟩ := hv
  have ha_pos : 0 < a := by
    by_contra h0; exact ha ⟨0, by omega⟩
  have hc_pos : 0 < c := by
    by_contra h0; exact hc ⟨0, by omega⟩
  let w₁ : ℕ := a * c + 3 * b * d
  let x₁ : ℕ := Int.natAbs ((a : ℤ) * d - b * c)
  let w₂ : ℕ := Int.natAbs ((a : ℤ) * c - 3 * b * d)
  let x₂ : ℕ := a * d + b * c
  have hw₁_pos : 0 < w₁ := by dsimp [w₁]; nlinarith
  have hw₂_pos : 0 < w₂ := by
    by_contra h0
    have h0' : w₂ = 0 := by omega
    have heqZ : (a : ℤ) * c - 3 * b * d = 0 := Int.natAbs_eq_zero.mp h0'
    have hac : 3 ∣ a * c := by
      have hZ : (a : ℤ) * c = 3 * (b * d) := by linarith
      exact ⟨b * d, by exact_mod_cast hZ⟩
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hac with h | h
    · exact ha h
    · exact hc h
  have hx_lt : x₁ < x₂ := by
    have h1 : 0 < a * d := Nat.mul_pos ha_pos hd
    have h2 : 0 < b * c := Nat.mul_pos hb hc_pos
    dsimp [x₁, x₂]
    omega
  refine ⟨w₁, x₁, w₂, x₂, hw₁_pos, hw₂_pos, fun h => by have := congrArg Prod.snd h; omega, ?_, ?_⟩
  · dsimp [w₁, x₁]; zify; rw [sq_abs]; ring
  · dsimp [w₂, x₂]; zify; rw [sq_abs]; ring

private lemma exists_two_of_four_mul_repCop3 {r : ℕ} (hr : RepCop3 r) :
    ∃ w₁ x₁ w₂ x₂ : ℕ, 0 < w₁ ∧ 0 < w₂ ∧ (w₁, x₁) ≠ (w₂, x₂) ∧
      w₁ ^ 2 + 3 * x₁ ^ 2 = 4 * r ∧ w₂ ^ 2 + 3 * x₂ ^ 2 = 4 * r := by
  obtain ⟨a, b, ha, rfl⟩ := hr
  have ha_pos : 0 < a := by
    by_contra h0; exact ha ⟨0, by omega⟩
  refine ⟨2 * a, 2 * b, a + 3 * b, Int.natAbs ((a : ℤ) - b), by omega, by omega, ?_, ?_, ?_⟩
  · intro h
    have h1 : 2 * a = a + 3 * b := congrArg Prod.fst h
    exact ha ⟨b, by omega⟩
  · ring
  · zify; rw [sq_abs]; ring

private lemma exists_two_of_twelve_mul_odd_repCop3Pos {r : ℕ}
    (hr : RepCop3Pos r) (hodd : Odd r) :
    ∃ w₁ x₁ w₂ x₂ : ℕ, 0 < w₁ ∧ 0 < w₂ ∧ (w₁, x₁) ≠ (w₂, x₂) ∧
      w₁ ^ 2 + 3 * x₁ ^ 2 = 12 * r ∧ w₂ ^ 2 + 3 * x₂ ^ 2 = 12 * r := by
  obtain ⟨a, b, ha, hb, heq⟩ := hr
  have hab : a ≠ b := by
    intro h
    subst h
    have hr4 : r = 4 * a ^ 2 := by linarith
    rcases hodd with ⟨k, hk⟩
    omega
  have hdiff_pos : 0 < Int.natAbs ((a : ℤ) - b) := by
    have hne : (a : ℤ) - b ≠ 0 := by omega
    exact Int.natAbs_pos.mpr hne
  refine ⟨3 * (2 * b), 2 * a, 3 * Int.natAbs ((a : ℤ) - b), a + 3 * b,
    by omega, by omega, ?_, ?_, ?_⟩
  · intro h
    have h2 : 2 * a = a + 3 * b := congrArg Prod.snd h
    exact ha ⟨b, by omega⟩
  · rw [← heq]; ring
  · rw [← heq]; zify; rw [mul_pow, sq_abs]; ring

private lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  simpa [Finsupp.prod, Nat.support_factorization] using h

private lemma repCop3_pow {m : ℕ} (hm : RepCop3 m) : ∀ e : ℕ, RepCop3 (m ^ e)
  | 0 => by simpa using repCop3_one
  | e + 1 => by
    rw [pow_succ]
    exact repCop3_mul (repCop3_pow hm e) hm

private lemma repCop3_of_isNorm3_not_dvd3 {m : ℕ} (hm : IsNorm3 m) (h3 : ¬ (3 ∣ m)) :
    RepCop3 m := by
  have hne : m ≠ 0 := hm.1.ne'
  rw [← prod_primeFactors_pow_factorization hne]
  have hterm : ∀ p ∈ m.primeFactors, RepCop3 (p ^ (m.factorization p)) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_ne3 : p ≠ 3 := fun h => h3 (h ▸ hp_dvd)
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := by
        intro h0
        have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases hp_prime.eq_one_or_self_of_dvd 3 h3p with h1 | h2
        · omega
        · exact hp_ne3 h2.symm
      omega
    rcases hmod with h1 | h2
    · exact repCop3_pow (repCop3_of_pos (repCop3Pos_of_prime_mod3_eq_one hp_prime h1)) _
    · obtain ⟨k, hk⟩ := hm.2 p hp h2
      rw [hk, show k + k = 2 * k by omega, pow_mul']
      refine repCop3_sq ?_
      intro h3pow
      have h3p : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3pow
      rcases hp_prime.eq_one_or_self_of_dvd 3 h3p with h1' | h2'
      · omega
      · exact hp_ne3 h2'.symm
  suffices ∀ s : Finset ℕ, (∀ p ∈ s, RepCop3 (p ^ m.factorization p)) →
      RepCop3 (∏ p ∈ s, p ^ m.factorization p) from this m.primeFactors hterm
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using repCop3_one
  | insert p s hp ih =>
    intro hs
    rw [Finset.prod_insert hp]
    exact repCop3_mul
      (hs p (Finset.mem_insert_self p s))
      (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))

private lemma isNorm3_of_dvd_isNorm3 {a b : ℕ} (h : IsNorm3 (a * b)) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) : IsNorm3 a ∧ IsNorm3 b := by
  have hfac : (a * b).factorization = a.factorization + b.factorization :=
    Nat.factorization_mul ha hb
  constructor
  · refine ⟨Nat.pos_of_ne_zero ha, fun p hp hp2 => ?_⟩
    have hp_ab : p ∈ (a * b).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) b, mul_ne_zero ha hb⟩
    have hev := h.2 p hp_ab hp2
    rw [hfac, Finsupp.add_apply] at hev
    have hpb : b.factorization p = 0 := by
      refine Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
      have hpa := Nat.dvd_of_mem_primeFactors hp
      have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hd
      rw [hcop.gcd_eq_one] at h1
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      have := Nat.le_of_dvd (by decide) h1
      omega
    rwa [hpb, add_zero] at hev
  · refine ⟨Nat.pos_of_ne_zero hb, fun p hp hp2 => ?_⟩
    have hp_ab : p ∈ (a * b).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) a, mul_ne_zero ha hb⟩
    have hev := h.2 p hp_ab hp2
    rw [hfac, Finsupp.add_apply] at hev
    have hpa : a.factorization p = 0 := by
      refine Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
      have hpb := Nat.dvd_of_mem_primeFactors hp
      have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hd hpb
      rw [hcop.gcd_eq_one] at h1
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      have := Nat.le_of_dvd (by decide) h1
      omega
    rwa [hpa, zero_add] at hev

private lemma isNorm3_div_prime_mod3_eq_one {m p : ℕ} (hm : IsNorm3 m)
    (hp : p.Prime) (hp3 : p % 3 = 1) (hdvd : p ∣ m) : IsNorm3 (m / p) := by
  obtain ⟨r, rfl⟩ := hdvd
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm; exact hm.1.ne' rfl
  rw [Nat.mul_div_cancel_left r hp.pos]
  refine ⟨Nat.pos_of_ne_zero hr_ne, fun q hq hq2 => ?_⟩
  have hq_prime := Nat.prime_of_mem_primeFactors hq
  have hq_ne : q ≠ p := by omega
  have hq_pr : q ∈ (p * r).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) p,
      mul_ne_zero hp.ne_zero hr_ne⟩
  have hev := hm.2 q hq_pr hq2
  rw [Nat.factorization_mul hp.ne_zero hr_ne, Finsupp.add_apply] at hev
  have hqp : p.factorization q = 0 := by
    rw [hp.factorization, Finsupp.single_apply, if_neg hq_ne.symm]
  rwa [hqp, zero_add] at hev

private lemma isNorm3_div_four {m : ℕ} (hm : IsNorm3 m) (h4 : 4 ∣ m) : IsNorm3 (m / 4) := by
  obtain ⟨r, rfl⟩ := h4
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm; exact hm.1.ne' rfl
  rw [Nat.mul_div_cancel_left r (by decide)]
  refine ⟨Nat.pos_of_ne_zero hr_ne, fun q hq hq2 => ?_⟩
  have hq_prime := Nat.prime_of_mem_primeFactors hq
  have hq_4r : q ∈ (4 * r).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 4,
      mul_ne_zero (by decide) hr_ne⟩
  have hev := hm.2 q hq_4r hq2
  rw [Nat.factorization_mul (by decide : (4 : ℕ) ≠ 0) hr_ne, Finsupp.add_apply] at hev
  have h4f : (4 : ℕ).factorization q = if q = 2 then 2 else 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
      smul_eq_mul, Nat.prime_two.factorization, Finsupp.single_apply]
    by_cases hq2 : q = 2
    · subst hq2; simp
    · simp [hq2, Ne.symm hq2]
  rw [h4f] at hev
  split_ifs at hev with hq2'
  · rcases hev with ⟨t, ht⟩
    exact ⟨t - 1, by omega⟩
  · simpa using hev

private lemma factor_out_prime_pow {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    ∃ r : ℕ, m = p ^ (m.factorization p) * r ∧ ¬ (p ∣ r) ∧ (p ^ (m.factorization p)).Coprime r := by
  have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
  obtain ⟨r, hr⟩ := hdvd
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr; exact hm hr
  have hndvd : ¬ (p ∣ r) := by
    intro hpr
    have hpow : p ^ (m.factorization p + 1) ∣ m := by
      rw [pow_succ]
      conv_rhs => rw [hr]
      exact mul_dvd_mul_left _ hpr
    have hle := (hp.pow_dvd_iff_le_factorization hm).mp hpow
    omega
  have hcop : (p ^ (m.factorization p)).Coprime r :=
    (hp.coprime_iff_not_dvd.mpr hndvd).pow_left _
  exact ⟨r, hr, hndvd, hcop⟩

private lemma exists_pos_rep_scale {s m : ℕ} (hs : 0 < s)
    (h : ∃ w x : ℕ, 0 < w ∧ w ^ 2 + 3 * x ^ 2 = m) :
    ∃ w x : ℕ, 0 < w ∧ w ^ 2 + 3 * x ^ 2 = s ^ 2 * m := by
  obtain ⟨w, x, hw, heq⟩ := h
  exact ⟨s * w, s * x, Nat.mul_pos hs hw, by rw [← heq]; ring⟩

private lemma exists_two_pos_reps_scale {s m : ℕ} (hs : 0 < s)
    (h : ∃ w₁ x₁ w₂ x₂ : ℕ, 0 < w₁ ∧ 0 < w₂ ∧ (w₁, x₁) ≠ (w₂, x₂) ∧
      w₁ ^ 2 + 3 * x₁ ^ 2 = m ∧ w₂ ^ 2 + 3 * x₂ ^ 2 = m) :
    ∃ w₁ x₁ w₂ x₂ : ℕ, 0 < w₁ ∧ 0 < w₂ ∧ (w₁, x₁) ≠ (w₂, x₂) ∧
      w₁ ^ 2 + 3 * x₁ ^ 2 = s ^ 2 * m ∧ w₂ ^ 2 + 3 * x₂ ^ 2 = s ^ 2 * m := by
  obtain ⟨w₁, x₁, w₂, x₂, hw₁, hw₂, hne, heq₁, heq₂⟩ := h
  refine ⟨s * w₁, s * x₁, s * w₂, s * x₂, Nat.mul_pos hs hw₁, Nat.mul_pos hs hw₂, ?_, ?_, ?_⟩
  · intro heq
    apply hne
    exact Prod.ext
      (Nat.eq_of_mul_eq_mul_left hs (congrArg Prod.fst heq))
      (Nat.eq_of_mul_eq_mul_left hs (congrArg Prod.snd heq))
  · rw [← heq₁]; ring
  · rw [← heq₂]; ring

private lemma exists_pos_rep_of_isPosNorm3 {m : ℕ} (hm : IsPosNorm3 m) :
    ∃ w x : ℕ, 0 < w ∧ w ^ 2 + 3 * x ^ 2 = m := by
  obtain ⟨hnorm, hcond⟩ := hm
  obtain ⟨r, hr_eq, hr3, hcop⟩ := factor_out_prime_pow hnorm.1.ne' Nat.prime_three
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr_eq; exact hnorm.1.ne' hr_eq
  have hr_norm : IsNorm3 r :=
    (isNorm3_of_dvd_isNorm3 (hr_eq ▸ hnorm) (pow_ne_zero _ (by decide)) hr_ne hcop).2
  rcases hcond with heven3 | h2dvd | ⟨p, hp_pf, hp3⟩
  · obtain ⟨k, hk⟩ := heven3
    obtain ⟨a, b, ha, hab⟩ := repCop3_of_isNorm3_not_dvd3 hr_norm hr3
    have ha_pos : 0 < a := by
      by_contra h0; exact ha ⟨0, by omega⟩
    have hmul : (3 ^ k) ^ 2 * r = m := by
      rw [hr_eq, hk, show k + k = 2 * k by omega, pow_mul']
    rw [← hmul]
    exact exists_pos_rep_scale (pow_pos (by decide) k) ⟨a, b, ha_pos, hab⟩
  · rcases Nat.even_or_odd (m.factorization 3) with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨a, b, ha, hab⟩ := repCop3_of_isNorm3_not_dvd3 hr_norm hr3
      have ha_pos : 0 < a := by
        by_contra h0; exact ha ⟨0, by omega⟩
      have hmul : (3 ^ k) ^ 2 * r = m := by
        rw [hr_eq, hk, show k + k = 2 * k by omega, pow_mul']
      rw [← hmul]
      exact exists_pos_rep_scale (pow_pos (by decide) k) ⟨a, b, ha_pos, hab⟩
    · have h2r : 2 ∣ r := by
        have hcop2 : (2 : ℕ).Coprime (3 ^ (m.factorization 3)) :=
          (by decide : (2 : ℕ).Coprime 3).pow_right _
        rw [hr_eq] at h2dvd
        exact hcop2.dvd_of_dvd_mul_left h2dvd
      have h2pf : 2 ∈ r.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2r, hr_ne⟩
      have h2ev : Even (r.factorization 2) := hr_norm.2 2 h2pf (by decide)
      have h2pos : 1 ≤ r.factorization 2 :=
        Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hr_ne |>.mp h2r
      have h2ge2 : 2 ≤ r.factorization 2 := by rcases h2ev with ⟨t, ht⟩; omega
      have h4r : 4 ∣ r := by
        have : 2 ^ 2 ∣ r := (Nat.prime_two.pow_dvd_iff_le_factorization hr_ne).mpr h2ge2
        simpa using this
      have hr4_norm : IsNorm3 (r / 4) := isNorm3_div_four hr_norm h4r
      have hr4_3 : ¬ (3 ∣ r / 4) := fun hd => hr3 (dvd_trans hd (Nat.div_dvd_of_dvd h4r))
      have hrep_r : RepCop3Pos r := by
        have h4eq : 4 * (r / 4) = r := Nat.mul_div_cancel' h4r
        rw [← h4eq]
        exact repCop3Pos_mul_left repCop3Pos_four (repCop3_of_isNorm3_not_dvd3 hr4_norm hr4_3)
      obtain ⟨a, b, _, hb, hab⟩ := hrep_r
      have hmul : (3 ^ k) ^ 2 * (3 * r) = m := by
        have h3pow : 3 ^ (m.factorization 3) = 3 * (3 ^ k) ^ 2 := by
          rw [hk, pow_succ, show 2 * k = k * 2 by omega, pow_mul]; ring
        rw [hr_eq, h3pow]; ring
      rw [← hmul]
      exact exists_pos_rep_scale (pow_pos (by decide) k)
        ⟨3 * b, a, by omega, by rw [← hab]; ring⟩
  · rcases Nat.even_or_odd (m.factorization 3) with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨a, b, ha, hab⟩ := repCop3_of_isNorm3_not_dvd3 hr_norm hr3
      have ha_pos : 0 < a := by
        by_contra h0; exact ha ⟨0, by omega⟩
      have hmul : (3 ^ k) ^ 2 * r = m := by
        rw [hr_eq, hk, show k + k = 2 * k by omega, pow_mul']
      rw [← hmul]
      exact exists_pos_rep_scale (pow_pos (by decide) k) ⟨a, b, ha_pos, hab⟩
    · have hp_prime := Nat.prime_of_mem_primeFactors hp_pf
      have hp_ne3 : p ≠ 3 := by omega
      have hpr : p ∣ r := by
        have hcop_p : p.Coprime (3 ^ (m.factorization 3)) :=
          ((Nat.coprime_primes hp_prime Nat.prime_three).mpr hp_ne3).pow_right _
        exact hcop_p.dvd_of_dvd_mul_left (hr_eq ▸ Nat.dvd_of_mem_primeFactors hp_pf)
      have hrp_norm : IsNorm3 (r / p) := isNorm3_div_prime_mod3_eq_one hr_norm hp_prime hp3 hpr
      have hrp_3 : ¬ (3 ∣ r / p) := fun hd => hr3 (dvd_trans hd (Nat.div_dvd_of_dvd hpr))
      have hrep_r : RepCop3Pos r := by
        rw [← Nat.mul_div_cancel' hpr]
        exact repCop3Pos_mul_left
          (repCop3Pos_of_prime_mod3_eq_one hp_prime hp3)
          (repCop3_of_isNorm3_not_dvd3 hrp_norm hrp_3)
      obtain ⟨a, b, _, hb, hab⟩ := hrep_r
      have hmul : (3 ^ k) ^ 2 * (3 * r) = m := by
        have h3pow : 3 ^ (m.factorization 3) = 3 * (3 ^ k) ^ 2 := by
          rw [hk, pow_succ, show 2 * k = k * 2 by omega, pow_mul]; ring
        rw [hr_eq, h3pow]; ring
      rw [← hmul]
      exact exists_pos_rep_scale (pow_pos (by decide) k)
        ⟨3 * b, a, by omega, by rw [← hab]; ring⟩

private lemma exists_two_pos_reps_of_isMultiPosNorm3 {m : ℕ} (hm : IsMultiPosNorm3 m) :
    ∃ w₁ x₁ w₂ x₂ : ℕ, 0 < w₁ ∧ 0 < w₂ ∧ (w₁, x₁) ≠ (w₂, x₂) ∧
      w₁ ^ 2 + 3 * x₁ ^ 2 = m ∧ w₂ ^ 2 + 3 * x₂ ^ 2 = m := by
  obtain ⟨hnorm, hcond⟩ := hm
  obtain ⟨r, hr_eq, hr3, hcop⟩ := factor_out_prime_pow hnorm.1.ne' Nat.prime_three
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr_eq; exact hnorm.1.ne' hr_eq
  have hr_norm : IsNorm3 r :=
    (isNorm3_of_dvd_isNorm3 (hr_eq ▸ hnorm) (pow_ne_zero _ (by decide)) hr_ne hcop).2
  rcases hcond with ⟨h2dvd, heven3 | ⟨p, hp_pf, hp3⟩⟩ | ⟨⟨k, hk⟩, p, hp_pf, hp3, hsecond⟩
  · obtain ⟨k, hk⟩ := heven3
    have h2r : 2 ∣ r := by
      have hcop2 : (2 : ℕ).Coprime (3 ^ (m.factorization 3)) :=
        (by decide : (2 : ℕ).Coprime 3).pow_right _
      exact hcop2.dvd_of_dvd_mul_left (hr_eq ▸ h2dvd)
    have h2pf : 2 ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2r, hr_ne⟩
    have h2ev : Even (r.factorization 2) := hr_norm.2 2 h2pf (by decide)
    have h2pos : 1 ≤ r.factorization 2 :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hr_ne).mp h2r
    have h4r : 4 ∣ r := by
      have h2ge2 : 2 ≤ r.factorization 2 := by rcases h2ev with ⟨t, ht⟩; omega
      simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hr_ne).mpr h2ge2
    have hr4_norm : IsNorm3 (r / 4) := isNorm3_div_four hr_norm h4r
    have hr4_3 : ¬ (3 ∣ r / 4) := fun hd => hr3 (dvd_trans hd (Nat.div_dvd_of_dvd h4r))
    have hmul : (3 ^ k) ^ 2 * (4 * (r / 4)) = m := by
      rw [Nat.mul_div_cancel' h4r, hr_eq, hk, show k + k = 2 * k by omega, pow_mul']
    rw [← hmul]
    exact exists_two_pos_reps_scale (pow_pos (by decide) k)
      (exists_two_of_four_mul_repCop3 (repCop3_of_isNorm3_not_dvd3 hr4_norm hr4_3))
  · rcases Nat.even_or_odd (m.factorization 3) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2r : 2 ∣ r := by
        have hcop2 : (2 : ℕ).Coprime (3 ^ (m.factorization 3)) :=
          (by decide : (2 : ℕ).Coprime 3).pow_right _
        exact hcop2.dvd_of_dvd_mul_left (hr_eq ▸ h2dvd)
      have h2pf : 2 ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2r, hr_ne⟩
      have h2ev : Even (r.factorization 2) := hr_norm.2 2 h2pf (by decide)
      have h2pos : 1 ≤ r.factorization 2 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hr_ne).mp h2r
      have h4r : 4 ∣ r := by
        have h2ge2 : 2 ≤ r.factorization 2 := by rcases h2ev with ⟨t, ht⟩; omega
        simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hr_ne).mpr h2ge2
      have hr4_norm : IsNorm3 (r / 4) := isNorm3_div_four hr_norm h4r
      have hr4_3 : ¬ (3 ∣ r / 4) := fun hd => hr3 (dvd_trans hd (Nat.div_dvd_of_dvd h4r))
      have hmul : (3 ^ k) ^ 2 * (4 * (r / 4)) = m := by
        rw [Nat.mul_div_cancel' h4r, hr_eq, hk, show k + k = 2 * k by omega, pow_mul']
      rw [← hmul]
      exact exists_two_pos_reps_scale (pow_pos (by decide) k)
        (exists_two_of_four_mul_repCop3 (repCop3_of_isNorm3_not_dvd3 hr4_norm hr4_3))
    · have h2r : 2 ∣ r := by
        have hcop2 : (2 : ℕ).Coprime (3 ^ (m.factorization 3)) :=
          (by decide : (2 : ℕ).Coprime 3).pow_right _
        exact hcop2.dvd_of_dvd_mul_left (hr_eq ▸ h2dvd)
      obtain ⟨s, hs_eq, hs2, hcop2⟩ := factor_out_prime_pow hr_ne Nat.prime_two
      have hs_ne : s ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hs_eq; exact hr_ne hs_eq
      have hs_norm : IsNorm3 s :=
        (isNorm3_of_dvd_isNorm3 (hs_eq ▸ hr_norm) (pow_ne_zero _ (by decide)) hs_ne hcop2).2
      have hs3 : ¬ (3 ∣ s) := fun hd => hr3 (hs_eq ▸ dvd_mul_of_dvd_right hd _)
      have h2pf : 2 ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2r, hr_ne⟩
      have h2ev : Even (r.factorization 2) := hr_norm.2 2 h2pf (by decide)
      have h2pos : 1 ≤ r.factorization 2 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hr_ne).mp h2r
      obtain ⟨c, hc⟩ := h2ev
      have hc_pos : 1 ≤ c := by omega
      have hp_prime := Nat.prime_of_mem_primeFactors hp_pf
      have hp_ne3 : p ≠ 3 := by omega
      have hp_ne2 : p ≠ 2 := by omega
      have hpr : p ∣ r := by
        have hcop_p : p.Coprime (3 ^ (m.factorization 3)) :=
          ((Nat.coprime_primes hp_prime Nat.prime_three).mpr hp_ne3).pow_right _
        exact hcop_p.dvd_of_dvd_mul_left (hr_eq ▸ Nat.dvd_of_mem_primeFactors hp_pf)
      have hps : p ∣ s := by
        have hcop_p2 : p.Coprime (2 ^ (r.factorization 2)) :=
          ((Nat.coprime_primes hp_prime Nat.prime_two).mpr hp_ne2).pow_right _
        exact hcop_p2.dvd_of_dvd_mul_left (hs_eq ▸ hpr)
      have hsp_norm : IsNorm3 (s / p) := isNorm3_div_prime_mod3_eq_one hs_norm hp_prime hp3 hps
      have hsp_3 : ¬ (3 ∣ s / p) := fun hd => hs3 (dvd_trans hd (Nat.div_dvd_of_dvd hps))
      have hrep_s : RepCop3Pos s := by
        rw [← Nat.mul_div_cancel' hps]
        exact repCop3Pos_mul_left
          (repCop3Pos_of_prime_mod3_eq_one hp_prime hp3)
          (repCop3_of_isNorm3_not_dvd3 hsp_norm hsp_3)
      have hs_odd : Odd s := Nat.not_even_iff_odd.mp (fun ⟨t, ht⟩ => hs2 ⟨t, by omega⟩)
      have hmul : (3 ^ k * 2 ^ (c - 1)) ^ 2 * (12 * s) = m := by
        have h3pow : 3 ^ (m.factorization 3) = 3 * (3 ^ k) ^ 2 := by
          rw [hk, pow_succ, show 2 * k = k * 2 by omega, pow_mul]
          ring
        have h2pow : 2 ^ (r.factorization 2) = 4 * (2 ^ (c - 1)) ^ 2 := by
          rw [hc, show c + c = 2 + 2 * (c - 1) by omega, pow_add, pow_mul']
          norm_num
        rw [hr_eq, hs_eq, h3pow, h2pow]
        ring
      rw [← hmul]
      exact exists_two_pos_reps_scale (by positivity)
        (exists_two_of_twelve_mul_odd_repCop3Pos hrep_s hs_odd)
  · have hp_prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp_ne3 : p ≠ 3 := by omega
    have hpr : p ∣ r := by
      have hcop_p : p.Coprime (3 ^ (m.factorization 3)) :=
        ((Nat.coprime_primes hp_prime Nat.prime_three).mpr hp_ne3).pow_right _
      exact hcop_p.dvd_of_dvd_mul_left (hr_eq ▸ Nat.dvd_of_mem_primeFactors hp_pf)
    have hrp_norm : IsNorm3 (r / p) := isNorm3_div_prime_mod3_eq_one hr_norm hp_prime hp3 hpr
    have hrp_3 : ¬ (3 ∣ r / p) := fun hd => hr3 (dvd_trans hd (Nat.div_dvd_of_dvd hpr))
    have hmul : (3 ^ k) ^ 2 * r = m := by
      rw [hr_eq, hk, show k + k = 2 * k by omega, pow_mul']
    rw [← hmul]
    rcases hsecond with h2p | ⟨q, hq_pf, hq3, hqp⟩
    · have hp2_dvd_m : p ^ 2 ∣ m := (hp_prime.pow_dvd_iff_le_factorization hnorm.1.ne').mpr h2p
      have hp2_dvd_r : p ^ 2 ∣ r := by
        have hcop_p2 : (p ^ 2).Coprime (3 ^ (m.factorization 3)) :=
          (((Nat.coprime_primes hp_prime Nat.prime_three).mpr hp_ne3).pow_left 2).pow_right _
        exact hcop_p2.dvd_of_dvd_mul_left (hr_eq ▸ hp2_dvd_m)
      have hp_dvd_rp : p ∣ r / p := by
        obtain ⟨t, ht⟩ := hp2_dvd_r
        refine ⟨t, ?_⟩
        have : r = p * (p * t) := by rw [ht]; ring
        rw [this, Nat.mul_div_cancel_left _ hp_prime.pos]
      have hrpp_norm : IsNorm3 ((r / p) / p) :=
        isNorm3_div_prime_mod3_eq_one hrp_norm hp_prime hp3 hp_dvd_rp
      have hrpp_3 : ¬ (3 ∣ (r / p) / p) := fun hd => hrp_3 (dvd_trans hd (Nat.div_dvd_of_dvd hp_dvd_rp))
      have hreq : p * (p * ((r / p) / p)) = r := by
        rw [Nat.mul_div_cancel' hp_dvd_rp, Nat.mul_div_cancel' hpr]
      refine exists_two_pos_reps_scale (pow_pos (by decide) k) ?_
      rw [← hreq]
      exact exists_two_of_repCop3Pos_mul
        (repCop3Pos_of_prime_mod3_eq_one hp_prime hp3)
        (repCop3Pos_mul_left (repCop3Pos_of_prime_mod3_eq_one hp_prime hp3)
          (repCop3_of_isNorm3_not_dvd3 hrpp_norm hrpp_3))
    · have hq_prime := Nat.prime_of_mem_primeFactors hq_pf
      have hq_ne3 : q ≠ 3 := by omega
      have hqr : q ∣ r := by
        have hcop_q : q.Coprime (3 ^ (m.factorization 3)) :=
          ((Nat.coprime_primes hq_prime Nat.prime_three).mpr hq_ne3).pow_right _
        exact hcop_q.dvd_of_dvd_mul_left (hr_eq ▸ Nat.dvd_of_mem_primeFactors hq_pf)
      have hq_dvd_rp : q ∣ r / p := by
        have hcop_qp : q.Coprime p := (Nat.coprime_primes hq_prime hp_prime).mpr hqp
        have : q ∣ p * (r / p) := by rwa [Nat.mul_div_cancel' hpr]
        exact hcop_qp.dvd_of_dvd_mul_left this
      have hrpq_norm : IsNorm3 ((r / p) / q) :=
        isNorm3_div_prime_mod3_eq_one hrp_norm hq_prime hq3 hq_dvd_rp
      have hrpq_3 : ¬ (3 ∣ (r / p) / q) := fun hd => hrp_3 (dvd_trans hd (Nat.div_dvd_of_dvd hq_dvd_rp))
      have hreq : p * (q * ((r / p) / q)) = r := by
        rw [Nat.mul_div_cancel' hq_dvd_rp, Nat.mul_div_cancel' hpr]
      refine exists_two_pos_reps_scale (pow_pos (by decide) k) ?_
      rw [← hreq]
      exact exists_two_of_repCop3Pos_mul
        (repCop3Pos_of_prime_mod3_eq_one hp_prime hp3)
        (repCop3Pos_mul_left (repCop3Pos_of_prime_mod3_eq_one hq_prime hq3)
          (repCop3_of_isNorm3_not_dvd3 hrpq_norm hrpq_3))

-- ============================================================================
-- Section 3: Cardinality reduction and unconditional shift-collision elimination
-- ============================================================================

private lemma repSet_finite (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  let B : Finset (ℕ × ℕ × ℕ × ℕ) :=
    Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))
  refine B.finite_toSet.subset ?_
  intro t ht
  rcases t with ⟨w, x, y, z⟩
  rcases ht with ⟨_, heq⟩
  dsimp only at heq
  have hw : w ≤ n := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) w) (by omega)
  have hx : x ≤ n := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) x) (by omega)
  have hy : y ≤ n := le_trans (Nat.le_self_pow (by decide : 4 ≠ 0) y) (by omega)
  have hz : z ≤ n := le_trans (Nat.le_self_pow (by decide : 5 ≠ 0) z) (by omega)
  simp [B, hw, hx, hy, hz]

private lemma a_ge_two_of_two_distinct {n : ℕ} {t₁ t₂ : ℕ × ℕ × ℕ × ℕ}
    (hne : t₁ ≠ t₂)
    (h1 : P n t₁.1 t₁.2.1 t₁.2.2.1 t₁.2.2.2)
    (h2 : P n t₂.1 t₂.2.1 t₂.2.2.1 t₂.2.2.2) : 2 ≤ a n := by
  have hsub : ({t₁, t₂} : Set (ℕ × ℕ × ℕ × ℕ)) ⊆
      {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
    intro t ht
    rcases ht with rfl | rfl
    · exact h1
    · exact h2
  have hle := Set.ncard_le_ncard hsub (repSet_finite n)
  rw [Set.ncard_pair hne] at hle
  exact hle

private lemma goal_of_a_ge_two {n : ℕ} (h : 2 ≤ a n) :
    0 < a n ∧ (a n = 1 →
      n ∈ ({1, 3, 7, 11, 12, 15, 19, 24, 27, 31, 34, 35, 43, 46, 47, 56, 70, 71, 72, 87, 88,
        115, 136, 137, 147, 167, 168, 178, 207, 235, 236, 267, 286, 297, 423, 537, 747, 762,
        1017} : Finset ℕ)) :=
  ⟨by omega, fun h1 => by omega⟩

/-- Shift-collision elimination: for any `k ≥ 1` with `k^20 < n`, a single norm-3 witness
for `n - k^20` yields two distinct quadruples via `(k^5)^4 + 0^5 = 0^4 + (k^4)^5 = k^20`. -/
private lemma a_ge_two_of_isPosNorm3_sub_pow20 {n k : ℕ} (hk : 1 ≤ k) (hkn : k ^ 20 < n)
    (h : IsPosNorm3 (n - k ^ 20)) : 2 ≤ a n := by
  obtain ⟨w, x, hw, heq⟩ := exists_pos_rep_of_isPosNorm3 h
  refine a_ge_two_of_two_distinct
    (t₁ := (w, x, k ^ 5, 0)) (t₂ := (w, x, 0, k ^ 4)) ?_ ?_ ?_
  · intro heq'
    have hpow : k ^ 5 = 0 := by
      have := congrArg (fun t => t.2.2.1) heq'
      simpa using this
    have : 0 < k ^ 5 := pow_pos (by omega) 5
    omega
  · refine ⟨hw, ?_⟩
    dsimp only
    have h20 : (k ^ 5) ^ 4 + 0 ^ 5 = k ^ 20 := by ring
    omega
  · refine ⟨hw, ?_⟩
    dsimp only
    have h20 : 0 ^ 4 + (k ^ 4) ^ 5 = k ^ 20 := by ring
    omega

/-- Single-shift multi-norm sufficiency: any shift `(y, z)` with `IsMultiPosNorm3 (n - y^4 - z^5)`
immediately yields `2 ≤ a n`. -/
private lemma a_ge_two_of_shift_multi {n y z : ℕ} (hylt : y ^ 4 + z ^ 5 < n)
    (hm : IsMultiPosNorm3 (n - (y ^ 4 + z ^ 5))) : 2 ≤ a n := by
  obtain ⟨w₁, x₁, w₂, x₂, hw₁, hw₂, hne, heq₁, heq₂⟩ := exists_two_pos_reps_of_isMultiPosNorm3 hm
  refine a_ge_two_of_two_distinct
    (t₁ := (w₁, x₁, y, z)) (t₂ := (w₂, x₂, y, z)) ?_ ?_ ?_
  · intro h
    apply hne
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun t => t.2.1) h
    exact Prod.ext h1 h2
  · exact ⟨hw₁, by dsimp only; omega⟩
  · exact ⟨hw₂, by dsimp only; omega⟩

/-- Two-shift norm sufficiency: two distinct shifts `(y₁, z₁) ≠ (y₂, z₂)` both landing in
`IsPosNorm3` immediately yield `2 ≤ a n`. -/
private lemma a_ge_two_of_two_shifts {n y₁ z₁ y₂ z₂ : ℕ}
    (hne : (y₁, z₁) ≠ (y₂, z₂))
    (h1lt : y₁ ^ 4 + z₁ ^ 5 < n) (h2lt : y₂ ^ 4 + z₂ ^ 5 < n)
    (h1 : IsPosNorm3 (n - (y₁ ^ 4 + z₁ ^ 5)))
    (h2 : IsPosNorm3 (n - (y₂ ^ 4 + z₂ ^ 5))) : 2 ≤ a n := by
  obtain ⟨w₁, x₁, hw₁, heq₁⟩ := exists_pos_rep_of_isPosNorm3 h1
  obtain ⟨w₂, x₂, hw₂, heq₂⟩ := exists_pos_rep_of_isPosNorm3 h2
  refine a_ge_two_of_two_distinct
    (t₁ := (w₁, x₁, y₁, z₁)) (t₂ := (w₂, x₂, y₂, z₂)) ?_ ?_ ?_
  · intro h
    apply hne
    exact Prod.ext (congrArg (fun t => t.2.2.1) h) (congrArg (fun t => t.2.2.2) h)
  · exact ⟨hw₁, by dsimp only; omega⟩
  · exact ⟨hw₂, by dsimp only; omega⟩

private def HasNorm3Witness (n : ℕ) : Prop :=
  (∃ y z : ℕ, y ^ 4 + z ^ 5 < n ∧ IsMultiPosNorm3 (n - (y ^ 4 + z ^ 5))) ∨
  (∃ y₁ z₁ y₂ z₂ : ℕ, (y₁, z₁) ≠ (y₂, z₂) ∧
    y₁ ^ 4 + z₁ ^ 5 < n ∧ y₂ ^ 4 + z₂ ^ 5 < n ∧
    IsPosNorm3 (n - (y₁ ^ 4 + z₁ ^ 5)) ∧ IsPosNorm3 (n - (y₂ ^ 4 + z₂ ^ 5)))

private lemma a_ge_two_of_witness {n : ℕ} (h : HasNorm3Witness n) : 2 ≤ a n := by
  rcases h with ⟨y, z, hlt, hm⟩ | ⟨y₁, z₁, y₂, z₂, hne, h1lt, h2lt, h1, h2⟩
  · exact a_ge_two_of_shift_multi hlt hm
  · exact a_ge_two_of_two_shifts hne h1lt h2lt h1 h2

-- ============================================================================
-- Section 4: Reduction hypotheses and main theorem
-- ============================================================================

/-- Odd-target norm-3 shift core: for odd `n > 10000` not already discharged by direct
multi-representation of `n` or by the `(1,0) ≠ (0,1)` collision on `n - 1` (or any `k^20`
shift collision), `n` admits either a single shift `(y, z)` landing on a multi-representation
norm of `ℤ[√-3]` or two distinct shifts landing on positive norms of `ℤ[√-3]`. -/
def H1 : Prop :=
  let isNorm3 (m : ℕ) : Prop :=
    0 < m ∧ ∀ p ∈ m.primeFactors, p % 3 = 2 → Even (m.factorization p)
  let isPos3 (m : ℕ) : Prop :=
    isNorm3 m ∧ (Even (m.factorization 3) ∨ 2 ∣ m ∨ ∃ p ∈ m.primeFactors, p % 3 = 1)
  let isMulti3 (m : ℕ) : Prop :=
    isNorm3 m ∧
      ((2 ∣ m ∧ (Even (m.factorization 3) ∨ ∃ p ∈ m.primeFactors, p % 3 = 1)) ∨
       (Even (m.factorization 3) ∧
         ∃ p ∈ m.primeFactors, p % 3 = 1 ∧
           (2 ≤ m.factorization p ∨ ∃ q ∈ m.primeFactors, q % 3 = 1 ∧ q ≠ p)))
  ∀ n : ℕ, 10000 < n → Odd n →
    ¬ isMulti3 n →
    ¬ isNorm3 (n - 1) →
    (∀ k : ℕ, 1 ≤ k → k ^ 20 < n → ¬ isPos3 (n - k ^ 20)) →
    (∃ y z : ℕ, y ^ 4 + z ^ 5 < n ∧ isMulti3 (n - (y ^ 4 + z ^ 5))) ∨
    (∃ y₁ z₁ y₂ z₂ : ℕ, (y₁, z₁) ≠ (y₂, z₂) ∧
      y₁ ^ 4 + z₁ ^ 5 < n ∧ y₂ ^ 4 + z₂ ^ 5 < n ∧
      isPos3 (n - (y₁ ^ 4 + z₁ ^ 5)) ∧ isPos3 (n - (y₂ ^ 4 + z₂ ^ 5)))

/-- Even-target norm-3 shift core: for even `n > 10000` not already discharged by direct
multi-representation of `n` or by any `k^20` shift collision (in particular `k = 1` on `n - 1`),
`n` admits either a single shift `(y, z)` landing on a multi-representation norm of `ℤ[√-3]` or
two distinct shifts landing on positive norms of `ℤ[√-3]`. -/
def H2 : Prop :=
  let isNorm3 (m : ℕ) : Prop :=
    0 < m ∧ ∀ p ∈ m.primeFactors, p % 3 = 2 → Even (m.factorization p)
  let isPos3 (m : ℕ) : Prop :=
    isNorm3 m ∧ (Even (m.factorization 3) ∨ 2 ∣ m ∨ ∃ p ∈ m.primeFactors, p % 3 = 1)
  let isMulti3 (m : ℕ) : Prop :=
    isNorm3 m ∧
      ((2 ∣ m ∧ (Even (m.factorization 3) ∨ ∃ p ∈ m.primeFactors, p % 3 = 1)) ∨
       (Even (m.factorization 3) ∧
         ∃ p ∈ m.primeFactors, p % 3 = 1 ∧
           (2 ≤ m.factorization p ∨ ∃ q ∈ m.primeFactors, q % 3 = 1 ∧ q ≠ p)))
  ∀ n : ℕ, 10000 < n → Even n →
    ¬ isMulti3 n →
    (∀ k : ℕ, 1 ≤ k → k ^ 20 < n → ¬ isPos3 (n - k ^ 20)) →
    (∃ y z : ℕ, y ^ 4 + z ^ 5 < n ∧ isMulti3 (n - (y ^ 4 + z ^ 5))) ∨
    (∃ y₁ z₁ y₂ z₂ : ℕ, (y₁, z₁) ≠ (y₂, z₂) ∧
      y₁ ^ 4 + z₁ ^ 5 < n ∧ y₂ ^ 4 + z₂ ^ 5 < n ∧
      isPos3 (n - (y₁ ^ 4 + z₁ ^ 5)) ∧ isPos3 (n - (y₂ ^ 4 + z₂ ^ 5)))

theorem main : H1 → H2 → OMA.R_oeis_a273917_R1.H2 := by
  intro h1 h2 n hn
  refine goal_of_a_ge_two ?_
  by_cases hmulti : IsMultiPosNorm3 n
  · exact a_ge_two_of_shift_multi (y := 0) (z := 0) (by omega) (by simpa using hmulti)
  · by_cases hpow : ∃ k : ℕ, 1 ≤ k ∧ k ^ 20 < n ∧ IsPosNorm3 (n - k ^ 20)
    · obtain ⟨k, hk1, hkn, hkpos⟩ := hpow
      exact a_ge_two_of_isPosNorm3_sub_pow20 hk1 hkn hkpos
    · push Not at hpow
      rcases Nat.even_or_odd n with heven | hodd
      · exact a_ge_two_of_witness (h2 n hn heven hmulti hpow)
      · have hnot1 : ¬ IsNorm3 (n - 1) := by
          intro hnorm1
          have h2dvd : 2 ∣ n - 1 := by rcases hodd with ⟨t, ht⟩; exact ⟨t, by omega⟩
          exact hpow 1 le_rfl (by omega) ⟨hnorm1, Or.inr (Or.inl h2dvd)⟩
        exact a_ge_two_of_witness (h1 n hn hodd hmulti hnot1 hpow)

end OMA.R_oeis_a273917_R1_H2_R1

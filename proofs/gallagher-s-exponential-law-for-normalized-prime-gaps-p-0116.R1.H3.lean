import OMAReductions.R_gallagher_s_exponential_law_for_normalized_prime_gaps_p_0116_R1

/-!
# Gallagher mean for truncated singular products on unordered sets

Source: P. X. Gallagher (1976), *On the distribution of primes in short intervals*,
Mathematika 23 (1976), 4-9, reduced in
`gallagher-s-exponential-law-for-normalized-prime-gaps-p-0116.R1`.

For fixed `r ≥ 2` and large `h`, split the prime product `W h D` at
`y(h) = ⌊log h / (4 r)⌋`.

* Below `y(h)`, set `Q = ∏_{q ≤ y} q`. Each prime factor `w_q(d)` has exact mean
  `1` over `d : Fin r → ZMod q` (since `1 - ν_q(d)/q` is the indicator average of
  missing residue classes). By the Chinese remainder theorem the product `W_y`
  has exact mean `1` on every complete `Q`-block `[0, mQ)^r`, while `Chebyshev.theta_le_log4_mul_x`
  gives `Q^4 ≤ h` and the trivial factor bound gives `W_y^4 ≤ h`, making both the
  boundary error and the non-injective tuple error `O_r(h^{-1/2})`. Fiberwise
  counting over the `r!` orderings of each `r`-subset gives mean `→ 1 / r!`.
* Above `y(h)`, every prime `q > y ≥ 2r` satisfies `w_q(D) ≥ 1 - 2r^2/q^2`
  (giving a uniform lower bound `1 - 2r^2/y → 1` via telescoping), while
  `w_q(D) ≤ 1` whenever `q` does not divide `Δ(D) = ∏_{a<b ∈ D} (b - a)` and
  `w_q(D) ≤ 1 + 2r/q` otherwise. Since `y^{|Bad|} ≤ Δ(D) ≤ h^{r^2}`, we get
  `W_tail(D) ≤ exp(16 r^4 / log y) → 1` uniformly over all `D`.
-/

namespace OMA.P_gallagher_s_exponential_law_for_normalized_prime_gaps_p_0116_R1_H3

open Filter Finset BigOperators
open scoped Topology

private noncomputable def wFactor (r q : ℕ) (S : Finset (ZMod q)) : ℝ :=
  (1 - (S.card : ℝ) / (q : ℝ)) / (1 - 1 / (q : ℝ)) ^ r

private noncomputable def WSet (L r : ℕ) (D : Finset ℕ) : ℝ :=
  ∏ q ∈ L.primesLE, wFactor r q (D.image fun d : ℕ => (d : ZMod q))

private noncomputable def WSub (P : Finset ℕ) (r : ℕ) (D : Finset ℕ) : ℝ :=
  ∏ q ∈ P, wFactor r q (D.image fun d : ℕ => (d : ZMod q))

private noncomputable def WFun (P : Finset ℕ) (r : ℕ) (d : Fin r → ℕ) : ℝ :=
  ∏ q ∈ P, wFactor r q (univ.image fun i : Fin r => (d i : ZMod q))

private lemma one_sub_inv_pos {q : ℕ} (hq : 2 ≤ q) : 0 < (1 : ℝ) - 1 / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have h1 : (1 : ℝ) / q < 1 := (div_lt_one hq0).mpr (by exact_mod_cast (by omega : 1 < q))
  linarith

private lemma one_sub_inv_ge_half {q : ℕ} (hq : 2 ≤ q) : (1 : ℝ) / 2 ≤ 1 - 1 / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have h1 : (1 : ℝ) / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  linarith

private lemma wFactor_nonneg {r q : ℕ} (hq : 2 ≤ q) (S : Finset (ZMod q)) :
    0 ≤ wFactor r q S := by
  have : NeZero q := ⟨by omega⟩
  unfold wFactor
  apply div_nonneg
  · have hle : S.card ≤ q := by
      have := Finset.card_le_univ S
      simpa [ZMod.card] using this
    have hq0 : (0 : ℝ) < q := by positivity
    have hdiv : (S.card : ℝ) / q ≤ 1 := (div_le_one hq0).mpr (by exact_mod_cast hle)
    linarith
  · exact pow_nonneg (one_sub_inv_pos hq).le r

private lemma wFactor_le_two_pow {r q : ℕ} (hq : 2 ≤ q) (S : Finset (ZMod q)) :
    wFactor r q S ≤ (2 : ℝ) ^ r := by
  unfold wFactor
  have hden : (1 / 2 : ℝ) ^ r ≤ (1 - 1 / (q : ℝ)) ^ r :=
    pow_le_pow_left₀ (by norm_num) (one_sub_inv_ge_half hq) r
  have hdenpos : 0 < (1 / 2 : ℝ) ^ r := by positivity
  have hnum : (1 : ℝ) - (S.card : ℝ) / q ≤ 1 := by
    have : 0 ≤ (S.card : ℝ) / q := by positivity
    linarith
  calc (1 - (S.card : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ r
      ≤ 1 / (1 - 1 / (q : ℝ)) ^ r := div_le_div_of_nonneg_right hnum (le_trans hdenpos.le hden)
    _ ≤ 1 / (1 / 2 : ℝ) ^ r := one_div_le_one_div_of_le hdenpos hden
    _ = (2 : ℝ) ^ r := by rw [one_div_pow, one_div_one_div]

private lemma one_sub_pow_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ) :
    1 - (r : ℝ) * x ≤ (1 - x) ^ r ∧ (1 - x) ^ r ≤ 1 - (r : ℝ) * x + (r : ℝ) ^ 2 * x ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    constructor
    · calc 1 - ((r + 1 : ℕ) : ℝ) * x
          ≤ 1 - ((r + 1 : ℕ) : ℝ) * x + (r : ℝ) * x ^ 2 := by
            have : 0 ≤ (r : ℝ) * x ^ 2 := by positivity
            linarith
        _ = (1 - (r : ℝ) * x) * (1 - x) := by push_cast; ring
        _ ≤ (1 - x) ^ r * (1 - x) := mul_le_mul_of_nonneg_right ih.1 (by linarith)
        _ = (1 - x) ^ (r + 1) := (pow_succ _ _).symm
    · calc (1 - x) ^ (r + 1)
          = (1 - x) ^ r * (1 - x) := pow_succ _ _
        _ ≤ (1 - (r : ℝ) * x + (r : ℝ) ^ 2 * x ^ 2) * (1 - x) :=
            mul_le_mul_of_nonneg_right ih.2 (by linarith)
        _ = 1 - ((r + 1 : ℕ) : ℝ) * x + ((r : ℝ) ^ 2 + r) * x ^ 2 - (r : ℝ) ^ 2 * x ^ 3 := by
            push_cast; ring
        _ ≤ 1 - ((r + 1 : ℕ) : ℝ) * x + ((r + 1 : ℕ) : ℝ) ^ 2 * x ^ 2 := by
            have h3 : 0 ≤ (r : ℝ) ^ 2 * x ^ 3 := by positivity
            have h2 : ((r : ℝ) ^ 2 + r) * x ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * x ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
              push_cast
              nlinarith [Nat.cast_nonneg (α := ℝ) r]
            linarith

private lemma wFactor_le_eq_card {r q : ℕ} (hq : 2 ≤ q) {S : Finset (ZMod q)}
    (hS : S.card = r) : wFactor r q S ≤ 1 := by
  unfold wFactor
  have hdenpos : 0 < (1 - 1 / (q : ℝ)) ^ r := pow_pos (one_sub_inv_pos hq) r
  rw [div_le_one hdenpos, hS]
  have hq0 : (0 : ℝ) < q := by positivity
  have hx1 : (1 : ℝ) / q ≤ 1 := (div_le_one hq0).mpr (by exact_mod_cast (by omega : 1 ≤ q))
  have h := (one_sub_pow_bounds (by positivity) hx1 r).1
  have hmul : (r : ℝ) * (1 / (q : ℝ)) = (r : ℝ) / (q : ℝ) := mul_one_div _ _
  linarith

private lemma wFactor_lower_large {r q : ℕ} (hqr : 2 * r ≤ q) (hr : 1 ≤ r) (S : Finset (ZMod q))
    (hS : S.card ≤ r) : 1 - 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2 ≤ wFactor r q S := by
  have hq2 : 2 ≤ q := by omega
  have hqpos : (0 : ℝ) < q := by positivity
  set x : ℝ := 1 / (q : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast (by omega : 1 ≤ q))
  have hb := one_sub_pow_bounds hx0 hx1 r
  have hrx : (r : ℝ) * x ≤ 1 / 2 := by
    rw [hx, mul_one_div, div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 2)]
    have hqrR : (2 : ℝ) * r ≤ q := by exact_mod_cast hqr
    linarith
  have hden_ge : (1 : ℝ) / 2 ≤ (1 - x) ^ r := by linarith [hb.1]
  have hden_pos : 0 < (1 - x) ^ r := by linarith
  have hnum_ge : 1 - (r : ℝ) * x ≤ 1 - (S.card : ℝ) / q := by
    have : (S.card : ℝ) / q ≤ (r : ℝ) / q :=
      div_le_div_of_nonneg_right (by exact_mod_cast hS) hqpos.le
    rw [hx, mul_one_div]
    linarith
  have hstep : 1 - 2 * (r : ℝ) ^ 2 * x ^ 2 ≤ (1 - (r : ℝ) * x) / (1 - x) ^ r := by
    rw [le_div_iff₀ hden_pos]
    have : (1 - x) ^ r - (1 - (r : ℝ) * x) ≤ (r : ℝ) ^ 2 * x ^ 2 := by linarith [hb.2]
    have hmul : 2 * (r : ℝ) ^ 2 * x ^ 2 * (1 - x) ^ r ≥ (r : ℝ) ^ 2 * x ^ 2 := by
      nlinarith [sq_nonneg ((r : ℝ) * x)]
    nlinarith [sq_nonneg ((r : ℝ) * x)]
  calc 1 - 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2
      = 1 - 2 * (r : ℝ) ^ 2 * x ^ 2 := by rw [hx]; ring
    _ ≤ (1 - (r : ℝ) * x) / (1 - x) ^ r := hstep
    _ ≤ (1 - (S.card : ℝ) / q) / (1 - x) ^ r := div_le_div_of_nonneg_right hnum_ge hden_pos.le
    _ = wFactor r q S := rfl

private lemma wFactor_upper_large {r q : ℕ} (hqr : 2 * r ≤ q) (hr : 1 ≤ r) (S : Finset (ZMod q)) :
    wFactor r q S ≤ 1 + 2 * (r : ℝ) / (q : ℝ) := by
  have hq2 : 2 ≤ q := by omega
  have hqpos : (0 : ℝ) < q := by positivity
  set x : ℝ := 1 / (q : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast (by omega : 1 ≤ q))
  have hb := one_sub_pow_bounds hx0 hx1 r
  have hrx : (r : ℝ) * x ≤ 1 / 2 := by
    rw [hx, mul_one_div, div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 2)]
    have hqrR : (2 : ℝ) * r ≤ q := by exact_mod_cast hqr
    linarith
  have hden_ge : (1 : ℝ) / 2 ≤ (1 - x) ^ r := by linarith [hb.1]
  have hden_pos : 0 < (1 - x) ^ r := by linarith
  have hnum_le : 1 - (S.card : ℝ) / q ≤ 1 := by
    have : 0 ≤ (S.card : ℝ) / q := by positivity
    linarith
  calc wFactor r q S
      = (1 - (S.card : ℝ) / q) / (1 - x) ^ r := rfl
    _ ≤ 1 / (1 - x) ^ r := div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ ≤ 1 + 2 * (r : ℝ) * x := by
        rw [div_le_iff₀ hden_pos]
        nlinarith [hb.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hx0]
    _ = 1 + 2 * (r : ℝ) / (q : ℝ) := by rw [hx]; ring

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have hsi0 : ∀ j ∈ s, 0 ≤ a j := fun j hj => h0 j (mem_insert_of_mem hj)
    have hsi1 : ∀ j ∈ s, a j ≤ 1 := fun j hj => h1 j (mem_insert_of_mem hj)
    have hai0 : 0 ≤ a i := h0 i (mem_insert_self i s)
    have hai1 : a i ≤ 1 := h1 i (mem_insert_self i s)
    have hih := ih hsi0 hsi1
    have hsum0 : 0 ≤ ∑ j ∈ s, a j := sum_nonneg hsi0
    nlinarith

private lemma sum_inv_sq_Ioc_le {y h : ℕ} (hy : 1 ≤ y) (hyh : y ≤ h) :
    ∑ n ∈ Finset.Ioc y h, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (y : ℝ) := by
  have htel : ∀ k : ℕ, ∑ n ∈ Finset.Ioc y (y + k),
      ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 / (y : ℝ) - 1 / ((y + k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIoc : Finset.Ioc y (y + (k + 1)) = insert (y + k + 1) (Finset.Ioc y (y + k)) := by
        ext n; simp only [mem_Ioc, mem_insert]; omega
      have hnm : y + k + 1 ∉ Finset.Ioc y (y + k) := by simp
      rw [hIoc, sum_insert hnm, ih]
      have hsub1 : y + k + 1 - 1 = y + k := by omega
      have hadd1 : y + (k + 1) = y + k + 1 := by omega
      rw [hsub1, hadd1]
      ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hyh
  calc ∑ n ∈ Finset.Ioc y (y + k), (1 : ℝ) / (n : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.Ioc y (y + k), ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
        apply sum_le_sum
        intro n hn
        rw [mem_Ioc] at hn
        have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          have : (n - 1 : ℕ) + 1 = n := by omega
          have := congrArg (fun t : ℕ => (t : ℝ)) this
          push_cast at this
          linarith
        have heq : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) =
            1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
          field_simp [hn1.ne', hn0.ne']
          linarith
        rw [heq]
        apply one_div_le_one_div_of_le (mul_pos hn1 hn0)
        rw [sq]
        apply mul_le_mul_of_nonneg_right _ hn0.le
        exact_mod_cast Nat.sub_le n 1
    _ = 1 / (y : ℝ) - 1 / ((y + k : ℕ) : ℝ) := htel k
    _ ≤ 1 / (y : ℝ) := by
        have : (0 : ℝ) ≤ 1 / ((y + k : ℕ) : ℝ) := by positivity
        linarith

private lemma sum_wFactor_single (r q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∑ d : Fin r → ZMod q, wFactor r q (univ.image d) = (q : ℝ) ^ r := by
  have hqpos : (0 : ℝ) < q := by positivity
  have hdenpos : 0 < (1 - 1 / (q : ℝ)) ^ r := pow_pos (one_sub_inv_pos hq) r
  have hind (d : Fin r → ZMod q) :
      (1 : ℝ) - ((univ.image d).card : ℝ) / q =
        (1 / (q : ℝ)) * ∑ x : ZMod q, if ∀ i : Fin r, d i ≠ x then (1 : ℝ) else 0 := by
    have hfilt : (univ.filter fun x : ZMod q => ∀ i : Fin r, d i ≠ x) = (univ.image d)ᶜ := by
      ext x
      simp [mem_compl, mem_image, eq_comm]
    rw [sum_boole, hfilt, card_compl, ZMod.card]
    have hle : (univ.image d).card ≤ q := by
      have := Finset.card_le_univ (univ.image d)
      simpa [ZMod.card] using this
    rw [Nat.cast_sub hle]
    field_simp
  have hsum : ∑ d : Fin r → ZMod q, ((1 : ℝ) - ((univ.image d).card : ℝ) / q) =
      ((q - 1 : ℕ) : ℝ) ^ r := by
    simp_rw [hind, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (x : ZMod q) :
        (∑ d : Fin r → ZMod q, if ∀ i : Fin r, d i ≠ x then (1 : ℝ) else 0) =
          ((q - 1 : ℕ) : ℝ) ^ r := by
      rw [sum_boole]
      have hcard : (univ.filter fun d : Fin r → ZMod q => ∀ i : Fin r, d i ≠ x).card =
          (q - 1) ^ r := by
        have heq : (univ.filter fun d : Fin r → ZMod q => ∀ i : Fin r, d i ≠ x) =
            Fintype.piFinset (fun _ : Fin r => univ.erase x) := by
          ext d
          simp [Fintype.mem_piFinset]
        rw [heq, Fintype.card_piFinset]
        simp [card_erase_of_mem, ZMod.card]
      exact_mod_cast hcard
    simp_rw [hinner, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  unfold wFactor
  rw [← Finset.sum_div, hsum]
  have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) * (1 - 1 / (q : ℝ)) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    field_simp
  rw [hqsub, mul_pow, mul_div_cancel_right₀ _ hdenpos.ne']

private lemma sum_WFun_mod_prod_aux {r : ℕ} (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∀ (Q : ℕ) [NeZero Q], Q = ∏ q ∈ S, q →
      ∑ d : Fin r → ZMod Q, WFun S r (fun i => (d i).val) = (Q : ℝ) ^ r := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro Q _ hQeq
    have hQ : Q = 1 := by simpa using hQeq
    subst hQ
    simp [WFun]
  | @insert p S hpS ih =>
    intro Q' _ hQ'eq
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    set Q := ∏ q ∈ S, q with hQdef
    have hQ'mul : Q' = p * Q := by rw [hQ'eq, prod_insert hpS, hQdef]
    have hcop : Nat.Coprime p Q := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp (hS' q hq)).mpr (fun heq => hpS (heq ▸ hq))
    have hQpos : 0 < Q := Finset.prod_pos (fun q hq => (hS' q hq).pos)
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero Q := ⟨hQpos.ne'⟩
    have : NeZero (p * Q) := ⟨(mul_pos hp.pos hQpos).ne'⟩
    let eQ : ZMod Q' ≃+* ZMod p × ZMod Q :=
      (ZMod.ringEquivCongr hQ'mul).trans (ZMod.chineseRemainder hcop)
    let ePi : (Fin r → ZMod Q') ≃ (Fin r → ZMod p) × (Fin r → ZMod Q) :=
      (Equiv.piCongrRight (fun _ => eQ.toEquiv)).trans (Equiv.arrowProdEquivProdArrow _ _ _)
    have hcast_p (x : ZMod Q') : ((x.val : ℕ) : ZMod p) = (eQ x).1 := by
      conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
      simp
    have hcast_q {q : ℕ} (hq : q ∈ S) (x : ZMod Q') : ((x.val : ℕ) : ZMod q) = (((eQ x).2.val : ℕ) : ZMod q) := by
      have hdvdq : q ∣ Q := Finset.dvd_prod_of_mem id hq
      have h2 : (eQ x).2 = ((x.val : ℕ) : ZMod Q) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
        simp
      rw [h2, ZMod.val_natCast]
      have hdm := congrArg (fun n : ℕ => (n : ZMod q)) (Nat.div_add_mod x.val Q)
      have hQ0 : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hdvdq
      simp only [Nat.cast_add, Nat.cast_mul, hQ0, zero_mul, zero_add] at hdm
      exact hdm.symm
    rw [← Equiv.sum_comp ePi.symm]
    rw [Fintype.sum_prod_type]
    have hterm (a : Fin r → ZMod p) (b : Fin r → ZMod Q) :
        WFun (insert p S) r (fun i => (ePi.symm (a, b) i).val) =
          wFactor r p (univ.image a) * WFun S r (fun i => (b i).val) := by
      unfold WFun
      rw [prod_insert hpS]
      congr 1
      · congr 1
        refine image_congr fun i _ => ?_
        rw [hcast_p]
        change (ePi (ePi.symm (a, b))).1 i = a i
        simp
      · refine prod_congr rfl fun q hq => ?_
        congr 1
        refine image_congr fun i _ => ?_
        rw [hcast_q hq]
        congr 1
        change ((ePi (ePi.symm (a, b))).2 i).val = (b i).val
        simp
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_wFactor_single r p hp.two_le, ih hS' Q hQdef]
    rw [hQ'mul, Nat.cast_mul, mul_pow]

private lemma sum_WFun_full_blocks {r h : ℕ} (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    let Q := ∏ q ∈ S, q
    let m := h / Q
    ∑ d : Fin r → Fin (m * Q), WFun S r (fun i => (d i).val) = ((m * Q : ℕ) : ℝ) ^ r := by
  intro Q m
  have hQpos : 0 < Q := Finset.prod_pos (fun q hq => (hS q hq).pos)
  have : NeZero Q := ⟨hQpos.ne'⟩
  let eZ : Fin Q ≃ ZMod Q :=
    { toFun := fun x => (x.val : ZMod Q)
      invFun := fun b => ⟨b.val, ZMod.val_lt b⟩
      left_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt)
      right_inv := fun b => ZMod.natCast_zmod_val b }
  let e : Fin (m * Q) ≃ Fin m × ZMod Q :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin m)) eZ)
  let ePi : (Fin r → Fin (m * Q)) ≃ (Fin r → Fin m) × (Fin r → ZMod Q) :=
    (Equiv.piCongrRight (fun _ => e)).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have hmod (a : Fin m) (b : ZMod Q) {q : ℕ} (hq : q ∈ S) :
      ((e.symm (a, b)).val : ZMod q) = ((b.val : ℕ) : ZMod q) := by
    have hdvd : q ∣ Q := Finset.dvd_prod_of_mem id hq
    have hval : (e.symm (a, b)).val = b.val + Q * a.val := by
      simp [e, eZ, finProdFinEquiv]
    rw [hval, Nat.cast_add, Nat.cast_mul]
    have hz : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hdvd
    simp [hz]
  rw [← Equiv.sum_comp ePi.symm, Fintype.sum_prod_type]
  have hterm (a : Fin r → Fin m) (b : Fin r → ZMod Q) :
      WFun S r (fun i => (ePi.symm (a, b) i).val) = WFun S r (fun i => (b i).val) := by
    unfold WFun
    refine prod_congr rfl fun q hq => ?_
    congr 1
    refine image_congr fun i _ => ?_
    exact hmod (a i) (b i) hq
  simp_rw [hterm, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_WFun_mod_prod_aux S hS Q rfl, Nat.cast_mul, mul_pow, Nat.cast_pow]

private lemma card_noninj_le (r h : ℕ) :
    (univ.filter fun d : Fin r → Fin h => ¬ Function.Injective d).card ≤ r * r * h ^ (r - 1) := by
  classical
  have hsub : (univ.filter fun d : Fin r → Fin h => ¬ Function.Injective d) ⊆
      (univ.filter fun p : Fin r × Fin r => p.1 ≠ p.2).biUnion
        (fun p => univ.filter fun d : Fin r → Fin h => d p.1 = d p.2) := by
    intro d hd
    simp only [mem_filter, mem_univ, true_and, Function.Injective, not_forall] at hd
    obtain ⟨i, j, hij, hne⟩ := hd
    exact mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hne⟩,
      mem_filter.mpr ⟨mem_univ _, hij⟩⟩
  calc (univ.filter fun d : Fin r → Fin h => ¬ Function.Injective d).card
      ≤ ∑ p ∈ univ.filter (fun p : Fin r × Fin r => p.1 ≠ p.2),
          (univ.filter fun d : Fin r → Fin h => d p.1 = d p.2).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ univ.filter (fun p : Fin r × Fin r => p.1 ≠ p.2), h ^ (r - 1) := by
        apply sum_le_sum
        intro ⟨i, j⟩ hp
        have hne : i ≠ j := (mem_filter.mp hp).2
        have hbij : (univ.filter fun d : Fin r → Fin h => d i = d j).card =
            Fintype.card ({k : Fin r // k ≠ j} → Fin h) := by
          rw [← Fintype.card_coe]
          apply Fintype.card_congr
          refine
            { toFun := fun d k => d.val k.val
              invFun := fun f => ⟨fun k => if hk : k = j then f ⟨i, hne⟩ else f ⟨k, hk⟩, by
                simp [hne]⟩
              left_inv := fun ⟨d, hd⟩ => by
                apply Subtype.ext; funext k
                by_cases hk : k = j
                · subst hk; simp only
                  exact (mem_filter.mp hd).2
                · simp [hk]
              right_inv := fun f => by
                funext ⟨k, hk⟩; simp [hk] }
        rw [hbij, Fintype.card_fun, Fintype.card_fin]
        have hc : Fintype.card {k : Fin r // k ≠ j} = r - 1 := by
          have h1 : Fintype.card {k : Fin r // k = j} = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨j, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
          rw [Fintype.card_subtype_compl, h1, Fintype.card_fin]
        rw [hc]
    _ ≤ (univ : Finset (Fin r × Fin r)).card * h ^ (r - 1) := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
    _ = r * r * h ^ (r - 1) := by simp

private lemma card_boundary_le (r h t : ℕ) :
    (univ.filter fun d : Fin r → Fin h => ∃ i : Fin r, t ≤ (d i).val).card ≤
      r * (h - t) * h ^ (r - 1) := by
  classical
  have hsub : (univ.filter fun d : Fin r → Fin h => ∃ i : Fin r, t ≤ (d i).val) ⊆
      univ.biUnion (fun i : Fin r => univ.filter fun d : Fin r → Fin h => t ≤ (d i).val) := by
    intro d hd
    obtain ⟨i, hi⟩ := (mem_filter.mp hd).2
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  calc (univ.filter fun d : Fin r → Fin h => ∃ i : Fin r, t ≤ (d i).val).card
      ≤ ∑ i : Fin r, (univ.filter fun d : Fin r → Fin h => t ≤ (d i).val).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ = ∑ _i : Fin r, (h - t) * h ^ (r - 1) := by
        apply sum_congr rfl
        intro i _
        have heq : (univ.filter fun d : Fin r → Fin h => t ≤ (d i).val) =
            Fintype.piFinset (fun k : Fin r =>
              if k = i then univ.filter (fun x : Fin h => t ≤ x.val) else univ) := by
          ext d
          simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
          constructor
          · intro h k; by_cases hk : k = i <;> simp [hk, h]
          · intro h; simpa using h i
        rw [heq, Fintype.card_piFinset]
        rw [← mul_prod_erase univ _ (mem_univ i)]
        have h1 : (univ.filter fun x : Fin h => t ≤ x.val).card = h - t := by
          have : (univ.filter fun x : Fin h => t ≤ x.val).image Fin.val = Ico t h := by
            ext n; simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
            constructor
            · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.isLt⟩
            · rintro ⟨hl, hu⟩; exact ⟨⟨n, hu⟩, hl, rfl⟩
          rw [← card_image_of_injective _ Fin.val_injective, this, Nat.card_Ico]
        rw [if_pos rfl, h1]
        congr 1
        have h2 : ∏ k ∈ univ.erase i,
            (if k = i then univ.filter (fun x : Fin h => t ≤ x.val) else univ).card =
            ∏ _k ∈ univ.erase i, h := by
          refine prod_congr rfl fun k hk => ?_
          simp [ne_of_mem_erase hk]
        rw [h2, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    _ = r * ((h - t) * h ^ (r - 1)) := by simp
    _ = r * (h - t) * h ^ (r - 1) := by ring

private lemma sum_WSub_powersetCard_eq (P : Finset ℕ) (r h : ℕ) :
    (r.factorial : ℝ) * ∑ D ∈ (range h).powersetCard r, WSub P r D =
      ∑ d : Fin r → Fin h,
        if Function.Injective d then WFun P r (fun i => (d i).val) else 0 := by
  classical
  have hmaps : ∀ d ∈ univ.filter (fun d : Fin r → Fin h => Function.Injective d),
      (univ.image fun i : Fin r => (d i).val) ∈ (range h).powersetCard r := by
    intro d hd
    have hinj : Function.Injective d := (mem_filter.mp hd).2
    rw [mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (d i).isLt
    · have hinj_val : Function.Injective (fun i : Fin r => (d i).val) :=
        Fin.val_injective.comp hinj
      rw [card_image_of_injective _ hinj_val, card_univ, Fintype.card_fin]
  rw [← sum_filter, ← sum_fiberwise_of_maps_to hmaps]
  rw [mul_sum]
  refine sum_congr rfl fun D hD => ?_
  rw [mem_powersetCard] at hD
  have hfib : (∑ d ∈ (univ.filter fun d : Fin r → Fin h => Function.Injective d).filter
      (fun d => univ.image (fun i : Fin r => (d i).val) = D), WFun P r (fun i => (d i).val)) =
      ∑ _d ∈ (univ.filter fun d : Fin r → Fin h => Function.Injective d).filter
        (fun d => univ.image (fun i : Fin r => (d i).val) = D), WSub P r D := by
    refine sum_congr rfl fun d hd => ?_
    have heq : univ.image (fun i : Fin r => (d i).val) = D := (mem_filter.mp hd).2
    unfold WFun WSub
    refine prod_congr rfl fun q _ => ?_
    congr 1
    rw [← heq, image_image]
    rfl
  rw [hfib, sum_const, nsmul_eq_mul]
  congr 1
  have hcardD : Fintype.card D = r := by simpa using hD.2
  let e0 : Fin r ≃ D := (Fintype.equivFinOfCardEq hcardD).symm
  have hbij : ((univ.filter fun d : Fin r → Fin h => Function.Injective d).filter
      (fun d => univ.image (fun i : Fin r => (d i).val) = D)).card =
      Fintype.card (Equiv.Perm (Fin r)) := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨d, hd⟩ =>
          let hinj : Function.Injective d := (mem_filter.mp (mem_filter.mp hd).1).2
          let himg : univ.image (fun i : Fin r => (d i).val) = D := (mem_filter.mp hd).2
          let f : Fin r → D := fun i => ⟨(d i).val, by rw [← himg]; exact mem_image_of_mem _ (mem_univ i)⟩
          have hfinj : Function.Injective f := fun i j hij =>
            hinj (Fin.ext (congrArg Subtype.val hij))
          have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
            ⟨hfinj, by simp [hcardD]⟩
          (Equiv.ofBijective f hfbij).trans e0.symm
        invFun := fun σ =>
          ⟨fun i => ⟨(e0 (σ i)).val, mem_range.mp (hD.1 (e0 (σ i)).property)⟩, by
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · intro i j hij
              exact σ.injective (e0.injective (Subtype.ext (congrArg Fin.val hij)))
            · ext x
              simp only [mem_image, mem_univ, true_and]
              constructor
              · rintro ⟨i, rfl⟩; exact (e0 (σ i)).property
              · intro hx
                refine ⟨σ.symm (e0.symm ⟨x, hx⟩), ?_⟩
                simp⟩
        left_inv := fun ⟨d, hd⟩ => by
          apply Subtype.ext; funext i
          apply Fin.ext
          simp
        right_inv := fun σ => by
          ext i
          simp }
  rw [hbij, Fintype.card_perm, Fintype.card_fin]

private lemma yCut_spec {r : ℕ} (hr : 2 ≤ r) :
    ∀ᶠ h : ℕ in atTop,
      let y := ⌊Real.log (h : ℝ) / (4 * (r : ℝ))⌋₊
      2 ≤ h ∧ 2 * r ≤ y ∧ y ≤ h ∧
        Real.log (h : ℝ) / (8 * (r : ℝ)) ≤ (y : ℝ) ∧
        ((∏ q ∈ y.primesLE, q : ℕ) : ℝ) ^ 4 ≤ (h : ℝ) ∧
        (2 : ℝ) ^ (r * y) ≤ Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) := by
  have hlog : Tendsto (fun h : ℕ => Real.log (h : ℝ) / (4 * (r : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by positivity)
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (2 * (r : ℝ))] with h hh hlg
  set y := ⌊Real.log (h : ℝ) / (4 * (r : ℝ))⌋₊ with hy
  have hy_ge : 2 * r ≤ y := Nat.le_floor (by push_cast; exact hlg)
  have hlog_pos : 0 < Real.log (h : ℝ) := by
    have : 0 < Real.log (h : ℝ) / (4 * (r : ℝ)) := by
      have : (0 : ℝ) < 2 * r := by positivity
      linarith
    exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * r)).mp this
  have hlog_le_h : Real.log (h : ℝ) ≤ (h : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < h)
    linarith
  have hy_le_log : (y : ℝ) ≤ Real.log (h : ℝ) / (4 * (r : ℝ)) :=
    Nat.floor_le (by positivity)
  have hy_le_h : y ≤ h := by
    have hr1 : (1 : ℝ) ≤ 4 * r := by exact_mod_cast (by omega : 1 ≤ 4 * r)
    have : (y : ℝ) ≤ h := le_trans hy_le_log (le_trans (div_le_self hlog_pos.le hr1) hlog_le_h)
    exact_mod_cast this
  have hy_lo : Real.log (h : ℝ) / (8 * (r : ℝ)) ≤ (y : ℝ) := by
    have hfl : Real.log (h : ℝ) / (4 * (r : ℝ)) - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
    have hge2 : (2 : ℝ) ≤ Real.log (h : ℝ) / (4 * (r : ℝ)) := by
      have : (2 : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * r)
      linarith
    have hhalf : Real.log (h : ℝ) / (8 * (r : ℝ)) = (Real.log (h : ℝ) / (4 * (r : ℝ))) / 2 := by
      ring
    linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    calc (4 : ℝ) ≤ 2.71 * 2.71 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hQ4 : ((∏ q ∈ y.primesLE, q : ℕ) : ℝ) ^ 4 ≤ (h : ℝ) := by
    set Q := ∏ q ∈ y.primesLE, q
    have hQpos : (0 : ℝ) < Q := by
      exact_mod_cast Finset.prod_pos fun q hq => (Nat.mem_primesLE.mp hq).2.pos
    have hlogQ : Real.log (Q : ℝ) ≤ Real.log 4 * (y : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod (fun q hq => by
        exact_mod_cast (Nat.mem_primesLE.mp hq).2.ne_zero)]
      have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg y)
      have heq : Chebyshev.theta (y : ℝ) = ∑ q ∈ y.primesLE, Real.log (q : ℝ) := by
        unfold Chebyshev.theta
        congr 1
        ext q
        simp only [mem_filter, mem_Ioc, Nat.floor_natCast, Nat.mem_primesLE]
        exact ⟨fun ⟨⟨_, hq⟩, hp⟩ => ⟨hq, hp⟩, fun ⟨hq, hp⟩ => ⟨⟨hp.pos, hq⟩, hp⟩⟩
      rwa [heq] at hth
    have h4logQ : Real.log ((Q : ℝ) ^ 4) ≤ Real.log (h : ℝ) := by
      rw [Real.log_pow]
      have h1 : Real.log 4 * (y : ℝ) ≤ 2 * (Real.log (h : ℝ) / (4 * (r : ℝ))) :=
        mul_le_mul hlog4 hy_le_log (Nat.cast_nonneg y) (by norm_num)
      have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have h3 : 2 * (Real.log (h : ℝ) / (4 * (r : ℝ))) ≤ Real.log (h : ℝ) / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * r) (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      push_cast; linarith
    exact (Real.log_le_log_iff (pow_pos hQpos 4) (by positivity)).mp h4logQ
  have h2ry : (2 : ℝ) ^ (r * y) ≤ Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hlhs : Real.log ((2 : ℝ) ^ (r * y)) ≤ Real.log (h : ℝ) / 4 := by
      rw [Real.log_pow]
      push_cast
      have h1 : (r : ℝ) * (y : ℝ) ≤ Real.log (h : ℝ) / 4 := by
        calc (r : ℝ) * (y : ℝ)
            ≤ (r : ℝ) * (Real.log (h : ℝ) / (4 * (r : ℝ))) :=
              mul_le_mul_of_nonneg_left hy_le_log (Nat.cast_nonneg r)
          _ = Real.log (h : ℝ) / 4 := by field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) y)]
    have hrhs : Real.log (Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ)) = Real.log (h : ℝ) / 4 := by
      rw [Real.log_rpow (Real.sqrt_pos.mpr (by positivity)), Real.log_sqrt (Nat.cast_nonneg h)]
      ring
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp (hrhs ▸ hlhs)
  exact ⟨hh, hy_ge, hy_le_h, hy_lo, hQ4, h2ry⟩

end OMA.P_gallagher_s_exponential_law_for_normalized_prime_gaps_p_0116_R1_H3

open Filter Finset BigOperators OMA.P_gallagher_s_exponential_law_for_normalized_prime_gaps_p_0116_R1_H3
open scoped Topology

theorem OMA.solution : OMA.R_gallagher_s_exponential_law_for_normalized_prime_gaps_p_0116_R1.H3 := by
  intro r hr
  dsimp only
  let yOf (h : ℕ) : ℕ := ⌊Real.log (h : ℝ) / (4 * (r : ℝ))⌋₊
  let Aset (h : ℕ) : ℝ :=
    (∑ D ∈ (range h).powersetCard r, WSub (yOf h).primesLE r D) / (h : ℝ) ^ r
  let Lbd (h : ℕ) : ℝ := 1 - 2 * (r : ℝ) ^ 2 / (yOf h : ℝ)
  let Ubd (h : ℕ) : ℝ := Real.exp (16 * (r : ℝ) ^ 4 / Real.log (yOf h : ℝ))
  have hy_top : Tendsto yOf atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by positivity))
  have hL_tend : Tendsto Lbd atTop (𝓝 1) := by
    have h0 : Tendsto (fun h : ℕ => 2 * (r : ℝ) ^ 2 / (yOf h : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hy_top)
    simpa [Lbd] using tendsto_const_nhds.sub h0
  have hU_tend : Tendsto Ubd atTop (𝓝 1) := by
    have h0 : Tendsto (fun h : ℕ => 16 * (r : ℝ) ^ 4 / Real.log (yOf h : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hy_top))
    have hU := (Real.continuous_exp.tendsto 0).comp h0
    simpa [Ubd, Function.comp_def] using hU
  have hA_tend : Tendsto Aset atTop (𝓝 (1 / (r.factorial : ℝ))) := by
    have hS_inj : Tendsto (fun h : ℕ =>
        (∑ d : Fin r → Fin h,
          if Function.Injective d then WFun (yOf h).primesLE r (fun i => (d i).val) else 0) /
          (h : ℝ) ^ r) atTop (𝓝 1) := by
      let S_all (h : ℕ) : ℝ :=
        (∑ d : Fin r → Fin h, WFun (yOf h).primesLE r (fun i => (d i).val)) / (h : ℝ) ^ r
      let err (h : ℕ) : ℝ := ((r : ℝ) ^ 2 + (r : ℝ)) / Real.sqrt (h : ℝ)
      have herr_tend : Tendsto err atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      have hlo_all : ∀ᶠ h : ℕ in atTop,
          (1 - 1 / Real.sqrt (h : ℝ)) ^ r - err h ≤
            (∑ d : Fin r → Fin h,
              if Function.Injective d then WFun (yOf h).primesLE r (fun i => (d i).val) else 0) /
              (h : ℝ) ^ r := by
        filter_upwards [yCut_spec hr] with h ⟨hh, hy2, hyh, _, hQ4, h2ry⟩
        set y := yOf h
        set Q := ∏ q ∈ y.primesLE, q
        set m := h / Q
        have hS : ∀ q ∈ y.primesLE, q.Prime := fun q hq => (Nat.mem_primesLE.mp hq).2
        have hQpos : 0 < Q := Finset.prod_pos fun q hq => (hS q hq).pos
        have hW_nn (d : Fin r → ℕ) : 0 ≤ WFun y.primesLE r d :=
          prod_nonneg fun q hq => wFactor_nonneg (hS q hq).two_le _
        have hW_le (d : Fin r → ℕ) : WFun y.primesLE r d ≤ Real.sqrt (h : ℝ) := by
          calc WFun y.primesLE r d
              ≤ ∏ _q ∈ y.primesLE, (2 : ℝ) ^ r :=
                prod_le_prod (fun q hq => wFactor_nonneg (hS q hq).two_le _)
                  (fun q hq => wFactor_le_two_pow (hS q hq).two_le _)
            _ = ((2 : ℝ) ^ r) ^ y.primesLE.card := prod_const _
            _ ≤ ((2 : ℝ) ^ r) ^ y := by
                apply pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_pow r 2 (by decide))
                have hsub : y.primesLE ⊆ Finset.Icc 1 y := by
                  intro q hq; rw [Nat.mem_primesLE] at hq; rw [mem_Icc]
                  exact ⟨hq.2.pos, hq.1⟩
                exact (card_le_card hsub).trans (by simp)
            _ = (2 : ℝ) ^ (r * y) := by rw [← pow_mul]
            _ ≤ Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) := h2ry
            _ ≤ Real.sqrt (h : ℝ) := by
                have h1 : (1 : ℝ) ≤ Real.sqrt (h : ℝ) := by
                  rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg h)]
                  exact_mod_cast (by omega : 1 ≤ h)
                calc Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ)
                    ≤ Real.sqrt (h : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
                  _ = Real.sqrt (h : ℝ) := Real.rpow_one _
        have hmQ_le : m * Q ≤ h := Nat.div_mul_le_self h Q
        have hQ_le_sq : (Q : ℝ) ≤ Real.sqrt (h : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg Q) (Nat.cast_nonneg h)]
          have h1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQpos
          exact le_trans (pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 4)) hQ4
        have hfull_le : ((m * Q : ℕ) : ℝ) ^ r ≤
            ∑ d : Fin r → Fin h, WFun y.primesLE r (fun i => (d i).val) := by
          rw [← sum_WFun_full_blocks (r := r) (h := h) y.primesLE hS]
          let emb : (Fin r → Fin (m * Q)) ↪ (Fin r → Fin h) :=
            ⟨fun d i => Fin.castLE hmQ_le (d i), fun d₁ d₂ hd => by
              funext i
              have hi := congrArg Fin.val (congrFun hd i)
              exact Fin.ext hi⟩
          calc ∑ d : Fin r → Fin (m * Q), WFun y.primesLE r (fun i => (d i).val)
              = ∑ d ∈ univ.map emb, WFun y.primesLE r (fun i => (d i).val) := by
                rw [sum_map]; rfl
            _ ≤ ∑ d : Fin r → Fin h, WFun y.primesLE r (fun i => (d i).val) :=
                sum_le_univ_sum_of_nonneg (fun d => hW_nn _)
        have hnoninj : (∑ d : Fin r → Fin h, WFun y.primesLE r (fun i => (d i).val)) -
            (∑ d : Fin r → Fin h,
              if Function.Injective d then WFun y.primesLE r (fun i => (d i).val) else 0) ≤
            ((r : ℝ) ^ 2 * (h : ℝ) ^ (r - 1)) * Real.sqrt (h : ℝ) := by
          rw [← sum_sub_distrib]
          have h1 (d : Fin r → Fin h) :
              WFun y.primesLE r (fun i => (d i).val) -
                (if Function.Injective d then WFun y.primesLE r (fun i => (d i).val) else 0) =
              if ¬ Function.Injective d then WFun y.primesLE r (fun i => (d i).val) else 0 := by
            by_cases hi : Function.Injective d <;> simp [hi]
          simp_rw [h1, ← sum_filter]
          calc ∑ d ∈ univ.filter (fun d : Fin r → Fin h => ¬ Function.Injective d),
                WFun y.primesLE r (fun i => (d i).val)
              ≤ ∑ _d ∈ univ.filter (fun d : Fin r → Fin h => ¬ Function.Injective d),
                Real.sqrt (h : ℝ) := sum_le_sum fun d _ => hW_le _
            _ = ((univ.filter fun d : Fin r → Fin h => ¬ Function.Injective d).card : ℝ) *
                Real.sqrt (h : ℝ) := by simp
            _ ≤ ((r * r * h ^ (r - 1) : ℕ) : ℝ) * Real.sqrt (h : ℝ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast card_noninj_le r h) (Real.sqrt_nonneg _)
            _ = ((r : ℝ) ^ 2 * (h : ℝ) ^ (r - 1)) * Real.sqrt (h : ℝ) := by push_cast; ring
        have hhr_pos : (0 : ℝ) < (h : ℝ) ^ r := by positivity
        have hmq_ge : (1 - 1 / Real.sqrt (h : ℝ)) ≤ ((m * Q : ℕ) : ℝ) / (h : ℝ) := by
          have hlt : h < m * Q + Q := by
            have hdm : m * Q + h % Q = h := by rw [mul_comm]; exact Nat.div_add_mod h Q
            have hmod : h % Q < Q := Nat.mod_lt h hQpos
            omega
          have hgt : (h : ℝ) - Q ≤ ((m * Q : ℕ) : ℝ) := by
            have : (h : ℝ) ≤ ((m * Q : ℕ) : ℝ) + Q := by exact_mod_cast hlt.le
            linarith
          have hqdiv : (Q : ℝ) / h ≤ 1 / Real.sqrt (h : ℝ) := by
            have hsh : (0 : ℝ) < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr (by positivity)
            rw [div_le_div_iff₀ (by positivity) hsh, one_mul]
            calc (Q : ℝ) * Real.sqrt (h : ℝ)
                ≤ Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ) :=
                  mul_le_mul_of_nonneg_right hQ_le_sq hsh.le
              _ = (h : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg h)
          have h1 : 1 - (Q : ℝ) / h ≤ ((m * Q : ℕ) : ℝ) / h := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < h)]
            have : (1 - (Q : ℝ) / h) * h = (h : ℝ) - Q := by field_simp
            linarith
          linarith
        have hbase_nn : 0 ≤ 1 - 1 / Real.sqrt (h : ℝ) := by
          have h1 : (1 : ℝ) ≤ Real.sqrt (h : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg h)]
            exact_mod_cast (by omega : 1 ≤ h)
          have : 1 / Real.sqrt (h : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr h1
          linarith
        have hpow_ge : (1 - 1 / Real.sqrt (h : ℝ)) ^ r ≤ ((m * Q : ℕ) : ℝ) ^ r / (h : ℝ) ^ r := by
          rw [← div_pow]
          exact pow_le_pow_left₀ hbase_nn hmq_ge r
        have herr_le : ((r : ℝ) ^ 2 * (h : ℝ) ^ (r - 1)) * Real.sqrt (h : ℝ) / (h : ℝ) ^ r ≤
            err h := by
          have hsh : (0 : ℝ) < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr (by positivity)
          have hhpow : (h : ℝ) ^ r = (h : ℝ) ^ (r - 1) * (h : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
          rw [hhpow]
          have hsq : Real.sqrt (h : ℝ) / (h : ℝ) = 1 / Real.sqrt (h : ℝ) := by
            field_simp [hsh.ne']
            exact Real.sq_sqrt (Nat.cast_nonneg h)
          have hlhs : ((r : ℝ) ^ 2 * (h : ℝ) ^ (r - 1)) * Real.sqrt (h : ℝ) /
              ((h : ℝ) ^ (r - 1) * (h : ℝ)) = (r : ℝ) ^ 2 / Real.sqrt (h : ℝ) := by
            have hne : (h : ℝ) ^ (r - 1) ≠ 0 := by positivity
            calc ((r : ℝ) ^ 2 * (h : ℝ) ^ (r - 1)) * Real.sqrt (h : ℝ) /
                    ((h : ℝ) ^ (r - 1) * (h : ℝ))
                = (r : ℝ) ^ 2 * (Real.sqrt (h : ℝ) / (h : ℝ)) := by field_simp
              _ = (r : ℝ) ^ 2 / Real.sqrt (h : ℝ) := by rw [hsq]; ring
          rw [hlhs]
          unfold err
          apply div_le_div_of_nonneg_right _ hsh.le
          linarith [Nat.cast_nonneg (α := ℝ) r]
        have h1 : (((m * Q : ℕ) : ℝ) ^ r -
            ((r : ℝ) ^ 2 * (h : ℝ) ^ (r - 1)) * Real.sqrt (h : ℝ)) / (h : ℝ) ^ r ≤
            (∑ d : Fin r → Fin h,
              if Function.Injective d then WFun y.primesLE r (fun i => (d i).val) else 0) /
              (h : ℝ) ^ r := by
          apply div_le_div_of_nonneg_right _ hhr_pos.le
          linarith
        rw [sub_div] at h1
        linarith
      have hhi_all : ∀ᶠ h : ℕ in atTop,
          (∑ d : Fin r → Fin h,
            if Function.Injective d then WFun (yOf h).primesLE r (fun i => (d i).val) else 0) /
            (h : ℝ) ^ r ≤ 1 + (r : ℝ) / Real.sqrt (h : ℝ) := by
        filter_upwards [yCut_spec hr] with h ⟨hh, hy2, hyh, _, hQ4, h2ry⟩
        set y := yOf h
        set Q := ∏ q ∈ y.primesLE, q
        set m := h / Q
        have hS : ∀ q ∈ y.primesLE, q.Prime := fun q hq => (Nat.mem_primesLE.mp hq).2
        have hQpos : 0 < Q := Finset.prod_pos fun q hq => (hS q hq).pos
        have hW_nn (d : Fin r → ℕ) : 0 ≤ WFun y.primesLE r d :=
          prod_nonneg fun q hq => wFactor_nonneg (hS q hq).two_le _
        have hW_le (d : Fin r → ℕ) : WFun y.primesLE r d ≤ Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) := by
          calc WFun y.primesLE r d
              ≤ ∏ _q ∈ y.primesLE, (2 : ℝ) ^ r :=
                prod_le_prod (fun q hq => wFactor_nonneg (hS q hq).two_le _)
                  (fun q hq => wFactor_le_two_pow (hS q hq).two_le _)
            _ = ((2 : ℝ) ^ r) ^ y.primesLE.card := prod_const _
            _ ≤ ((2 : ℝ) ^ r) ^ y := by
                apply pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_pow r 2 (by decide))
                have hsub : y.primesLE ⊆ Finset.Icc 1 y := by
                  intro q hq; rw [Nat.mem_primesLE] at hq; rw [mem_Icc]
                  exact ⟨hq.2.pos, hq.1⟩
                exact (card_le_card hsub).trans (by simp)
            _ = (2 : ℝ) ^ (r * y) := by rw [← pow_mul]
            _ ≤ Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) := h2ry
        have hQW_le : (Q : ℝ) * Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt (h : ℝ) := by
          have hsh : (0 : ℝ) < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr (by positivity)
          have hQ_le : (Q : ℝ) ≤ Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) := by
            have h1 : Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) = ((h : ℝ) ^ (1 / 4 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg h)]
              norm_num
            rw [h1]
            have h2 : ((Q : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ (h : ℝ) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hQ4 (by norm_num)
            have h3 : ((Q : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (Q : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg Q)]
              norm_num
            rwa [h3] at h2
          calc (Q : ℝ) * Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ)
              ≤ Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right hQ_le (by positivity)
            _ = Real.sqrt (h : ℝ) := by
                rw [← Real.rpow_add hsh]; norm_num
        have hmQ_le : m * Q ≤ h := Nat.div_mul_le_self h Q
        have hfull_eq : ∑ d ∈ univ.filter (fun d : Fin r → Fin h => ∀ i : Fin r, (d i).val < m * Q),
            WFun y.primesLE r (fun i => (d i).val) = ((m * Q : ℕ) : ℝ) ^ r := by
          rw [← sum_WFun_full_blocks (r := r) (h := h) y.primesLE hS]
          refine sum_bij (fun d hd => fun i => ⟨(d i).val, (mem_filter.mp hd).2 i⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro d₁ _ d₂ _ heq
            funext i
            exact Fin.ext (by simpa using congrArg Fin.val (congrFun heq i))
          · intro d _
            refine ⟨fun i => Fin.castLE hmQ_le (d i), ?_, ?_⟩
            · simp only [mem_filter, mem_univ, true_and]; exact fun i => (d i).isLt
            · funext i; rfl
          · intro _ _; rfl
        have hsplit : ∑ d : Fin r → Fin h, WFun y.primesLE r (fun i => (d i).val) =
            (∑ d ∈ univ.filter (fun d : Fin r → Fin h => ∀ i : Fin r, (d i).val < m * Q),
              WFun y.primesLE r (fun i => (d i).val)) +
            (∑ d ∈ univ.filter (fun d : Fin r → Fin h => ∃ i : Fin r, m * Q ≤ (d i).val),
              WFun y.primesLE r (fun i => (d i).val)) := by
          have := (sum_filter_add_sum_filter_not (s := univ)
            (p := fun d : Fin r → Fin h => ∀ i : Fin r, (d i).val < m * Q)
            (f := fun d => WFun y.primesLE r (fun i => (d i).val))).symm
          rw [this]
          congr 1
          refine sum_congr ?_ fun _ _ => rfl
          ext d; simp [not_forall]
        have hbd_le : ∑ d ∈ univ.filter (fun d : Fin r → Fin h => ∃ i : Fin r, m * Q ≤ (d i).val),
            WFun y.primesLE r (fun i => (d i).val) ≤
            (r : ℝ) * Real.sqrt (h : ℝ) * (h : ℝ) ^ (r - 1) := by
          have hhmQ : h - m * Q ≤ Q := by
            have hdm : m * Q + h % Q = h := by rw [mul_comm]; exact Nat.div_add_mod h Q
            have hmod : h % Q < Q := Nat.mod_lt h hQpos
            omega
          have hcardQ : r * (h - m * Q) * h ^ (r - 1) ≤ r * Q * h ^ (r - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r hhmQ)
          calc ∑ d ∈ univ.filter (fun d : Fin r → Fin h => ∃ i : Fin r, m * Q ≤ (d i).val),
                WFun y.primesLE r (fun i => (d i).val)
              ≤ ∑ _d ∈ univ.filter (fun d : Fin r → Fin h => ∃ i : Fin r, m * Q ≤ (d i).val),
                Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) := sum_le_sum fun d _ => hW_le _
            _ = ((univ.filter fun d : Fin r → Fin h => ∃ i : Fin r, m * Q ≤ (d i).val).card : ℝ) *
                Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) := by simp
            _ ≤ ((r * (h - m * Q) * h ^ (r - 1) : ℕ) : ℝ) * Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast card_boundary_le r h (m * Q))
                  (by positivity)
            _ ≤ ((r * Q * h ^ (r - 1) : ℕ) : ℝ) * Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcardQ) (by positivity)
            _ = (r : ℝ) * ((Q : ℝ) * Real.sqrt (h : ℝ) ^ (1 / 2 : ℝ)) * (h : ℝ) ^ (r - 1) := by
                push_cast; ring
            _ ≤ (r : ℝ) * Real.sqrt (h : ℝ) * (h : ℝ) ^ (r - 1) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hQW_le (Nat.cast_nonneg r)
        have hinj_le : (∑ d : Fin r → Fin h,
              if Function.Injective d then WFun y.primesLE r (fun i => (d i).val) else 0) ≤
            ∑ d : Fin r → Fin h, WFun y.primesLE r (fun i => (d i).val) :=
          sum_le_sum fun d _ => by split_ifs <;> [exact le_rfl; exact hW_nn _]
        have hmQ_pow : ((m * Q : ℕ) : ℝ) ^ r ≤ (h : ℝ) ^ r :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmQ_le) r
        have hhr_pos : (0 : ℝ) < (h : ℝ) ^ r := by positivity
        have hbd_div : (r : ℝ) * Real.sqrt (h : ℝ) * (h : ℝ) ^ (r - 1) / (h : ℝ) ^ r =
            (r : ℝ) / Real.sqrt (h : ℝ) := by
          have hsh : (0 : ℝ) < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr (by positivity)
          have hhpow : (h : ℝ) ^ r = (h : ℝ) ^ (r - 1) * (h : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
          rw [hhpow]
          have hne : (h : ℝ) ^ (r - 1) ≠ 0 := by positivity
          have hsq : Real.sqrt (h : ℝ) / (h : ℝ) = 1 / Real.sqrt (h : ℝ) := by
            field_simp [hsh.ne']
            exact Real.sq_sqrt (Nat.cast_nonneg h)
          calc (r : ℝ) * Real.sqrt (h : ℝ) * (h : ℝ) ^ (r - 1) / ((h : ℝ) ^ (r - 1) * (h : ℝ))
              = (r : ℝ) * (Real.sqrt (h : ℝ) / (h : ℝ)) := by field_simp
            _ = (r : ℝ) / Real.sqrt (h : ℝ) := by rw [hsq]; ring
        calc (∑ d : Fin r → Fin h,
              if Function.Injective d then WFun y.primesLE r (fun i => (d i).val) else 0) /
              (h : ℝ) ^ r
            ≤ (((m * Q : ℕ) : ℝ) ^ r + (r : ℝ) * Real.sqrt (h : ℝ) * (h : ℝ) ^ (r - 1)) /
              (h : ℝ) ^ r := by
              apply div_le_div_of_nonneg_right _ hhr_pos.le
              linarith [hsplit, hfull_eq, hbd_le, hinj_le]
          _ = ((m * Q : ℕ) : ℝ) ^ r / (h : ℝ) ^ r + (r : ℝ) / Real.sqrt (h : ℝ) := by
              rw [add_div, hbd_div]
          _ ≤ 1 + (r : ℝ) / Real.sqrt (h : ℝ) := by
              have : ((m * Q : ℕ) : ℝ) ^ r / (h : ℝ) ^ r ≤ 1 := (div_le_one hhr_pos).mpr hmQ_pow
              linarith
      have hl_t : Tendsto (fun h : ℕ => (1 - 1 / Real.sqrt (h : ℝ)) ^ r - err h) atTop (𝓝 1) := by
        have h0 : Tendsto (fun h : ℕ => 1 / Real.sqrt (h : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
        have h1 : Tendsto (fun h : ℕ => (1 - 1 / Real.sqrt (h : ℝ)) ^ r) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub h0).pow r
        simpa using h1.sub herr_tend
      have hu_t : Tendsto (fun h : ℕ => 1 + (r : ℝ) / Real.sqrt (h : ℝ)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun h : ℕ => (r : ℝ) / Real.sqrt (h : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
        simpa using tendsto_const_nhds.add h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl_t hu_t hlo_all hhi_all
    have hfac_ne : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    have hEq : Aset = fun h : ℕ => (1 / (r.factorial : ℝ)) *
        ((∑ d : Fin r → Fin h,
          if Function.Injective d then WFun (yOf h).primesLE r (fun i => (d i).val) else 0) /
          (h : ℝ) ^ r) := by
      funext h
      unfold Aset
      have hfib := sum_WSub_powersetCard_eq (yOf h).primesLE r h
      rw [← hfib]
      field_simp [hfac_ne]
    rw [hEq]
    simpa using hS_inj.const_mul (1 / (r.factorial : ℝ))
  have hlo : ∀ᶠ h : ℕ in atTop,
      Lbd h * Aset h ≤ (∑ D ∈ (range h).powersetCard r, WSet h r D) / (h : ℝ) ^ r := by
    filter_upwards [yCut_spec hr] with h ⟨hh, hy2, hyh, _, _, _⟩
    set y := yOf h
    have hsub : y.primesLE ⊆ h.primesLE := by
      intro q hq; rw [Nat.mem_primesLE] at hq ⊢; exact ⟨hq.1.trans hyh, hq.2⟩
    have hhr_nn : 0 ≤ (h : ℝ) ^ r := by positivity
    unfold Lbd Aset
    rw [← mul_div_assoc, mul_sum]
    apply div_le_div_of_nonneg_right _ hhr_nn
    apply sum_le_sum
    intro D hD
    rw [mem_powersetCard] at hD
    have hWy_nn : 0 ≤ WSub y.primesLE r D :=
      prod_nonneg fun q hq => wFactor_nonneg (Nat.mem_primesLE.mp hq).2.two_le _
    have hsplit : WSet h r D = WSub y.primesLE r D * WSub (h.primesLE \ y.primesLE) r D := by
      unfold WSet WSub
      rw [mul_comm, ← prod_sdiff hsub]
    rw [hsplit, mul_comm (1 - 2 * (r : ℝ) ^ 2 / (y : ℝ))]
    apply mul_le_mul_of_nonneg_left _ hWy_nn
    have htail_ge : 1 - 2 * (r : ℝ) ^ 2 / (y : ℝ) ≤ WSub (h.primesLE \ y.primesLE) r D := by
      unfold WSub
      calc 1 - 2 * (r : ℝ) ^ 2 / (y : ℝ)
          ≤ 1 - ∑ q ∈ h.primesLE \ y.primesLE, 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2 := by
            have hIoc : h.primesLE \ y.primesLE ⊆ Finset.Ioc y h := by
              intro q hq
              rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hq
              rw [mem_Ioc]
              refine ⟨?_, hq.1.1⟩
              by_contra! hle
              exact hq.2 ⟨hle, hq.1.2⟩
            have hy1 : 1 ≤ y := calc 1 ≤ 2 * 2 := by decide
              _ ≤ 2 * r := Nat.mul_le_mul_left 2 hr
              _ ≤ y := hy2
            have hsum_le : ∑ q ∈ h.primesLE \ y.primesLE, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (y : ℝ) :=
              (sum_le_sum_of_subset_of_nonneg hIoc (fun _ _ _ => by positivity)).trans
                (sum_inv_sq_Ioc_le hy1 hyh)
            have hsum2 : ∑ q ∈ h.primesLE \ y.primesLE, 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2 =
                2 * (r : ℝ) ^ 2 * ∑ q ∈ h.primesLE \ y.primesLE, (1 : ℝ) / (q : ℝ) ^ 2 := by
              rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
            rw [hsum2]
            have : 2 * (r : ℝ) ^ 2 * (1 / (y : ℝ)) = 2 * (r : ℝ) ^ 2 / (y : ℝ) := by ring
            nlinarith [sq_nonneg (r : ℝ)]
        _ ≤ ∏ q ∈ h.primesLE \ y.primesLE, (1 - 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2) := by
            apply prod_one_sub_ge_one_sub_sum
            · intro q _; positivity
            · intro q hq
              rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hq
              have hqy : y < q := by by_contra! hle; exact hq.2 ⟨hle, hq.1.2⟩
              have hqr : 2 * r ≤ q := hy2.trans hqy.le
              have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.1.2.pos
              rw [div_le_one (by positivity)]
              have hq1 : (2 * (r : ℝ)) ^ 2 ≤ (q : ℝ) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast hqr) 2
              nlinarith
        _ ≤ ∏ q ∈ h.primesLE \ y.primesLE, wFactor r q (D.image fun d : ℕ => (d : ZMod q)) := by
            apply Finset.prod_le_prod
            · intro q hq
              rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hq
              have hqy : y < q := by by_contra! hle; exact hq.2 ⟨hle, hq.1.2⟩
              have hqr : 2 * r ≤ q := hy2.trans hqy.le
              have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.1.2.pos
              have hq1 : (2 * (r : ℝ)) ^ 2 ≤ (q : ℝ) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast hqr) 2
              have : 2 * (r : ℝ) ^ 2 / (q : ℝ) ^ 2 ≤ 1 := by
                rw [div_le_one (by positivity)]; nlinarith
              linarith
            · intro q hq
              rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hq
              have hqy : y < q := by by_contra! hle; exact hq.2 ⟨hle, hq.1.2⟩
              exact wFactor_lower_large (hy2.trans hqy.le) (by omega) _
                (card_image_le.trans hD.2.le)
    exact htail_ge
  have hhi : ∀ᶠ h : ℕ in atTop,
      (∑ D ∈ (range h).powersetCard r, WSet h r D) / (h : ℝ) ^ r ≤ Ubd h * Aset h := by
    filter_upwards [yCut_spec hr] with h ⟨hh, hy2, hyh, hy_lo, _, _⟩
    set y := yOf h
    have hsub : y.primesLE ⊆ h.primesLE := by
      intro q hq; rw [Nat.mem_primesLE] at hq ⊢; exact ⟨hq.1.trans hyh, hq.2⟩
    have hhr_nn : 0 ≤ (h : ℝ) ^ r := by positivity
    unfold Ubd Aset
    rw [← mul_div_assoc, mul_sum]
    apply div_le_div_of_nonneg_right _ hhr_nn
    apply sum_le_sum
    intro D hD
    rw [mem_powersetCard] at hD
    have hWy_nn : 0 ≤ WSub y.primesLE r D :=
      prod_nonneg fun q hq => wFactor_nonneg (Nat.mem_primesLE.mp hq).2.two_le _
    have hsplit : WSet h r D = WSub y.primesLE r D * WSub (h.primesLE \ y.primesLE) r D := by
      unfold WSet WSub
      rw [mul_comm, ← prod_sdiff hsub]
    rw [hsplit, mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ hWy_nn
    let pairs := (D ×ˢ D).filter fun p : ℕ × ℕ => p.1 < p.2
    let Δ : ℕ := ∏ p ∈ pairs, (p.2 - p.1)
    have hΔ_pos : 0 < Δ := Finset.prod_pos fun p hp => by
      have := (mem_filter.mp hp).2; omega
    have hΔ_le : Δ ≤ h ^ (r * r) := by
      calc Δ ≤ ∏ _p ∈ pairs, h := prod_le_prod' fun p hp => by
              have hmem := mem_product.mp (mem_filter.mp hp).1
              have : p.2 < h := mem_range.mp (hD.1 hmem.2)
              omega
        _ = h ^ pairs.card := prod_const _
        _ ≤ h ^ (r * r) := Nat.pow_le_pow_right (by omega)
            ((card_le_card (filter_subset _ _)).trans (by simp [hD.2]))
    let Bad := (h.primesLE \ y.primesLE).filter fun q => q ∣ Δ
    have htail_le : WSub (h.primesLE \ y.primesLE) r D ≤
        ∏ q ∈ Bad, (1 + 2 * (r : ℝ) / (q : ℝ)) := by
      unfold WSub
      have hsubB : Bad ⊆ h.primesLE \ y.primesLE := filter_subset _ _
      rw [← prod_sdiff hsubB]
      have hgood : ∏ q ∈ (h.primesLE \ y.primesLE) \ Bad,
          wFactor r q (D.image fun d : ℕ => (d : ZMod q)) ≤ 1 := by
        apply prod_le_one
        · intro q hq
          have hq' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1
          exact wFactor_nonneg (Nat.mem_primesLE.mp hq').2.two_le _
        · intro q hq
          rw [Finset.mem_sdiff, Finset.mem_sdiff] at hq
          have hqp : q.Prime := (Nat.mem_primesLE.mp hq.1.1).2
          have hndvd : ¬ q ∣ Δ := fun hd => hq.2 (mem_filter.mpr ⟨Finset.mem_sdiff.mpr hq.1, hd⟩)
          have hcard_eq : (D.image fun d : ℕ => (d : ZMod q)).card = r := by
            rw [card_image_of_injOn, hD.2]
            intro a ha b hb heq
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hdvd : q ∣ b - a := (Nat.modEq_iff_dvd' hlt.le).mp
                ((ZMod.natCast_eq_natCast_iff a b q).mp heq)
              have hmem : (a, b) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hlt⟩
              exact hndvd (hdvd.trans (Finset.dvd_prod_of_mem (fun p : ℕ × ℕ => p.2 - p.1) hmem))
            · have hdvd : q ∣ a - b := (Nat.modEq_iff_dvd' hgt.le).mp
                ((ZMod.natCast_eq_natCast_iff b a q).mp heq.symm)
              have hmem : (b, a) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hgt⟩
              exact hndvd (hdvd.trans (Finset.dvd_prod_of_mem (fun p : ℕ × ℕ => p.2 - p.1) hmem))
          exact wFactor_le_eq_card hqp.two_le hcard_eq
      have hbad : ∏ q ∈ Bad, wFactor r q (D.image fun d : ℕ => (d : ZMod q)) ≤
          ∏ q ∈ Bad, (1 + 2 * (r : ℝ) / (q : ℝ)) := by
        apply Finset.prod_le_prod
        · intro q hq
          have hq' := (Finset.mem_sdiff.mp (mem_filter.mp hq).1).1
          exact wFactor_nonneg (Nat.mem_primesLE.mp hq').2.two_le _
        · intro q hq
          have hm := Finset.mem_sdiff.mp (mem_filter.mp hq).1
          have hqy : y < q := by
            by_contra! hle
            exact hm.2 (Nat.mem_primesLE.mpr ⟨hle, (Nat.mem_primesLE.mp hm.1).2⟩)
          exact wFactor_upper_large (hy2.trans hqy.le) (by omega) _
      calc (∏ q ∈ (h.primesLE \ y.primesLE) \ Bad, wFactor r q (D.image fun d : ℕ => (d : ZMod q))) *
            (∏ q ∈ Bad, wFactor r q (D.image fun d : ℕ => (d : ZMod q)))
          ≤ 1 * ∏ q ∈ Bad, (1 + 2 * (r : ℝ) / (q : ℝ)) :=
            mul_le_mul hgood hbad (prod_nonneg fun q hq =>
              wFactor_nonneg (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hq).1).1).2.two_le _)
              (by norm_num)
        _ = ∏ q ∈ Bad, (1 + 2 * (r : ℝ) / (q : ℝ)) := one_mul _
    have hprod_dvd : (∏ q ∈ Bad, q) ∣ Δ := by
      have haux : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ q ∣ Δ) → (∏ q ∈ T, q) ∣ Δ := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | @insert p T hpT ihT =>
          rw [prod_insert hpT]
          have hp := hT p (mem_insert_self p T)
          have hT' : ∀ q ∈ T, q.Prime ∧ q ∣ Δ := fun q hq => hT q (mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hp.1 (hT' q hq).1).mpr fun heq => hpT (heq ▸ hq)
          exact hcop.mul_dvd_of_dvd_of_dvd hp.2 (ihT hT')
      exact haux Bad fun q hq =>
        ⟨(Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hq).1).1).2, (mem_filter.mp hq).2⟩
    have hbad_pow : y ^ Bad.card ≤ h ^ (r * r) := by
      calc y ^ Bad.card = ∏ _q ∈ Bad, y := (prod_const y).symm
        _ ≤ ∏ q ∈ Bad, q := prod_le_prod' fun q hq => by
            have hm := Finset.mem_sdiff.mp (mem_filter.mp hq).1
            by_contra! hlt
            exact hm.2 (Nat.mem_primesLE.mpr ⟨hlt.le, (Nat.mem_primesLE.mp hm.1).2⟩)
        _ ≤ Δ := Nat.le_of_dvd hΔ_pos hprod_dvd
        _ ≤ h ^ (r * r) := hΔ_le
    have hy_ge4 : 4 ≤ y := calc 4 = 2 * 2 := by decide
      _ ≤ 2 * r := Nat.mul_le_mul_left 2 hr
      _ ≤ y := hy2
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have hlogy_pos : 0 < Real.log (y : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    have hbad_card : (Bad.card : ℝ) * Real.log (y : ℝ) ≤ (r : ℝ) ^ 2 * Real.log (h : ℝ) := by
      have hl : Real.log ((y : ℝ) ^ Bad.card) ≤ Real.log ((h : ℝ) ^ (r * r)) :=
        Real.log_le_log (pow_pos hy_pos _) (by exact_mod_cast hbad_pow)
      rw [Real.log_pow, Real.log_pow] at hl
      push_cast at hl
      nlinarith
    have hexp_le : 2 * (r : ℝ) * (Bad.card : ℝ) / (y : ℝ) ≤
        16 * (r : ℝ) ^ 4 / Real.log (y : ℝ) := by
      have h1 : (Bad.card : ℝ) ≤ (r : ℝ) ^ 2 * Real.log (h : ℝ) / Real.log (y : ℝ) :=
        (le_div_iff₀ hlogy_pos).mpr hbad_card
      have h2 : Real.log (h : ℝ) / (y : ℝ) ≤ 8 * (r : ℝ) := by
        rw [div_le_iff₀ hy_pos]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * r)).mp hy_lo
        linarith
      calc 2 * (r : ℝ) * (Bad.card : ℝ) / (y : ℝ)
          ≤ 2 * (r : ℝ) * ((r : ℝ) ^ 2 * Real.log (h : ℝ) / Real.log (y : ℝ)) / (y : ℝ) := by
            apply div_le_div_of_nonneg_right _ hy_pos.le
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * (r : ℝ) ^ 3 * (Real.log (h : ℝ) / (y : ℝ)) / Real.log (y : ℝ) := by ring
        _ ≤ 2 * (r : ℝ) ^ 3 * (8 * (r : ℝ)) / Real.log (y : ℝ) := by
            apply div_le_div_of_nonneg_right _ hlogy_pos.le
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 16 * (r : ℝ) ^ 4 / Real.log (y : ℝ) := by ring
    calc WSub (h.primesLE \ y.primesLE) r D
        ≤ ∏ q ∈ Bad, (1 + 2 * (r : ℝ) / (q : ℝ)) := htail_le
      _ ≤ ∏ _q ∈ Bad, (1 + 2 * (r : ℝ) / (y : ℝ)) := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro q hq
          have hm := Finset.mem_sdiff.mp (mem_filter.mp hq).1
          have hqy : y ≤ q := by
            by_contra! hlt
            exact hm.2 (Nat.mem_primesLE.mpr ⟨hlt.le, (Nat.mem_primesLE.mp hm.1).2⟩)
          have hdiv : 2 * (r : ℝ) / (q : ℝ) ≤ 2 * (r : ℝ) / (y : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hy_pos (by exact_mod_cast hqy)
          linarith
      _ = (1 + 2 * (r : ℝ) / (y : ℝ)) ^ Bad.card := prod_const _
      _ ≤ (Real.exp (2 * (r : ℝ) / (y : ℝ))) ^ Bad.card :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * (r : ℝ) / (y : ℝ))]) _
      _ = Real.exp (2 * (r : ℝ) * (Bad.card : ℝ) / (y : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (16 * (r : ℝ) ^ 4 / Real.log (y : ℝ)) := Real.exp_le_exp.mpr hexp_le
  have hl_fin : Tendsto (fun h => Lbd h * Aset h) atTop (𝓝 (1 / (r.factorial : ℝ))) := by
    simpa using hL_tend.mul hA_tend
  have hu_fin : Tendsto (fun h => Ubd h * Aset h) atTop (𝓝 (1 / (r.factorial : ℝ))) := by
    simpa using hU_tend.mul hA_tend
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' hl_fin hu_fin hlo hhi).congr fun h => ?_
  unfold WSet wFactor
  congr 1
  refine sum_congr rfl fun D hD => ?_
  refine prod_congr rfl fun q _ => ?_
  rw [(mem_powersetCard.mp hD).2]

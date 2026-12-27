import OMAReductions.R_Selfridge_selfridge_conjecture_R2

/-!
# Proof of Selfridge.selfridge_conjecture.R2.H1

Proves the Lucas–Wall–Fermat structural constraints for every composite `n` satisfying
`Selfridge.IsSelfridge n`:
1. `1 < n` and `¬ IsSquare n` from `n ≡ ±2 (mod 5)`.
2. Existence of a proper prime factor `q ∣ n`, `q < n`, with `q ≡ ±2 (mod 5)` by strong
   induction on `n`.
3. For every prime `q ∣ n`, `Odd q`, `q ≠ 5`, and `orderOf (2 : ZMod q) ∣ gcd (n - 1) (q - 1)`
   from `2 ^ (n - 1) ≡ 1 (mod n)` and Fermat's Little Theorem.
4. Lucas's law of apparition (`q ∣ (q - 1).fib` for `q ≡ ±1 (mod 5)` and `q ∣ (q + 1).fib` for
   `q ≡ ±2 (mod 5)`) proved via Binet's formula in `AdjoinRoot g` for an irreducible factor `g`
   of `X ^ 2 - X - 1` over `ZMod q`, the Frobenius endomorphism, Euler's criterion, and
   quadratic reciprocity for `5`.
5. Wall's rank-of-apparition divisibility `q ∣ k.fib → α(q) ∣ k` via `Nat.fib_gcd`, yielding
   `α(q) ∣ n + 1`, `α(q) ∣ q ± 1`, and `gcd (orderOf (2 : ZMod q)) (α(q)) ∣ 2`.
-/

namespace OMA.P_Selfridge_selfridge_conjecture_R2_H1

private lemma exists_prime_mod5_23 :
    ∀ m : ℕ, (m % 5 = 2 ∨ m % 5 = 3) → ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ (q % 5 = 2 ∨ q % 5 = 3) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hp : m.Prime
    · exact ⟨m, hp, dvd_rfl, hm⟩
    · have hm2 : 2 ≤ m := by omega
      let p := m.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      obtain ⟨k, hk⟩ := Nat.minFac_dvd m
      have hp_ge2 : 2 ≤ p := hp_prime.two_le
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · simp at hk; omega
        · rw [mul_one] at hk; exact hp (hk ▸ hp_prime)
      have hk_lt : k < m := by nlinarith
      by_cases hp23 : p % 5 = 2 ∨ p % 5 = 3
      · exact ⟨p, hp_prime, hp_dvd, hp23⟩
      · have hp_ne0 : p % 5 ≠ 0 := by
          intro h0
          have h5p : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have h5m : 5 ∣ m := dvd_trans h5p hp_dvd
          omega
        have hp14 : p % 5 = 1 ∨ p % 5 = 4 := by omega
        have hmul : m % 5 = ((p % 5) * (k % 5)) % 5 := by
          rw [hk, Nat.mul_mod]
        have hk_lt5 : k % 5 < 5 := Nat.mod_lt k (by decide)
        have hk23 : k % 5 = 2 ∨ k % 5 = 3 := by
          rcases hp14 with hp1 | hp4 <;>
            rcases (show k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 by omega) with
              hk0 | hk1 | hk2 | hk3 | hk4
          all_goals (first | rw [hp1] at hmul | rw [hp4] at hmul)
          all_goals (first | rw [hk0] at hmul | rw [hk1] at hmul | rw [hk2] at hmul | rw [hk3] at hmul | rw [hk4] at hmul)
          all_goals omega
        obtain ⟨q, hq, hqk, hq23⟩ := ih k hk_lt hk23
        exact ⟨q, hq, dvd_trans hqk ⟨p, by rw [mul_comm]; exact hk⟩, hq23⟩

private lemma fib_dvd_of_prime_mod5 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) :
    ((q % 5 = 1 ∨ q % 5 = 4) → q ∣ (q - 1).fib) ∧
    ((q % 5 = 2 ∨ q % 5 = 3) → q ∣ (q + 1).fib) := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : Polynomial (ZMod q) := Polynomial.X ^ 2 - Polynomial.X - 1
  have hf_c2 : f.coeff 2 ≠ 0 := by
    simp [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hf_pos : 0 < f.natDegree :=
    lt_of_lt_of_le (by decide : 0 < 2) (Polynomial.le_natDegree_of_ne_zero hf_c2)
  obtain ⟨g, hg_irr, hg_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hf_pos
  haveI : Fact (Irreducible g) := ⟨hg_irr⟩
  let K := AdjoinRoot g
  haveI : CharP K q := charP_of_injective_ringHom (AdjoinRoot.of g).injective q
  let α : K := AdjoinRoot.root g
  let β : K := 1 - α
  obtain ⟨r, hfg⟩ := hg_dvd
  have hroot_f : Polynomial.eval₂ (AdjoinRoot.of g) α f = 0 := by
    rw [hfg, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  have hα_sq : α ^ 2 = α + 1 := by
    have h1 := hroot_f
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] at h1
    linear_combination h1
  have hβ_sq : β ^ 2 = β + 1 := by
    dsimp only [β]
    linear_combination hα_sq
  have hαβ_sum : α + β = 1 := by
    dsimp only [β]
    ring
  have hαβ_mul : α * β = -1 := by
    dsimp only [β]
    linear_combination -hα_sq
  have hαβ_diff_sq : (α - β) ^ 2 = 5 := by
    dsimp only [β]
    linear_combination 4 * hα_sq
  have hq_ge3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have h2_ne0 : (2 : K) ≠ 0 := by
    intro h0
    have h2n : ((2 : ℕ) : K) = 0 := by simpa using h0
    have hd : q ∣ 2 := (CharP.cast_eq_zero_iff K q 2).mp h2n
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have h5_ne0 : (5 : K) ≠ 0 := by
    intro h0
    have h5n : ((5 : ℕ) : K) = 0 := by simpa using h0
    have hd : q ∣ 5 := (CharP.cast_eq_zero_iff K q 5).mp h5n
    rcases (Nat.prime_five.eq_one_or_self_of_dvd q hd) with h1 | h5
    · exact hq.ne_one h1
    · exact hq5 h5
  have hdiff_ne0 : α - β ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hαβ_diff_sq
    exact h5_ne0 hαβ_diff_sq.symm
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hαβ_mul
    exact neg_ne_zero.mpr one_ne_zero hαβ_mul.symm
  have hβ_ne0 : β ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hαβ_mul
    exact neg_ne_zero.mpr one_ne_zero hαβ_mul.symm
  have hbinet_pair : ∀ k : ℕ,
      (α - β) * (k.fib : K) = α ^ k - β ^ k ∧
      (α - β) * ((k + 1).fib : K) = α ^ (k + 1) - β ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [Nat.fib_add_two, Nat.cast_add, mul_add, ih.1, ih.2, pow_add α k 2, pow_add β k 2,
        hα_sq, hβ_sq]
      ring
  have hbinet : ∀ k : ℕ, (α - β) * (k.fib : K) = α ^ k - β ^ k := fun k => (hbinet_pair k).1
  have hsum_q : α ^ q + β ^ q = α + β := by
    have hfr : (frobenius K q) (α + β) = (frobenius K q) 1 := congrArg (frobenius K q) hαβ_sum
    simp only [map_add, map_one, frobenius_def] at hfr
    rw [hfr, hαβ_sum]
  have hq_odd : q = 2 * (q / 2) + 1 := by
    obtain ⟨t, ht⟩ := hq.odd_of_ne_two hq2
    omega
  have hdiff_qm1 : (α - β) ^ (q - 1) = (5 : K) ^ (q / 2) := by
    rw [show q - 1 = 2 * (q / 2) by omega, pow_mul, hαβ_diff_sq]
  have hqr : legendreSym q ((5 : ℕ) : ℤ) = legendreSym 5 (q : ℤ) :=
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := q) (by decide) hq2
  have heul : ((legendreSym q ((5 : ℕ) : ℤ) : ℤ) : ZMod q) = (5 : ZMod q) ^ (q / 2) := by
    simpa using legendreSym.eq_pow (p := q) ((5 : ℕ) : ℤ)
  have h5pow : (5 : K) ^ (q / 2) = ((legendreSym 5 (q : ℤ) : ℤ) : K) := by
    calc (5 : K) ^ (q / 2)
        = (AdjoinRoot.of g) ((5 : ZMod q) ^ (q / 2)) := by rw [map_pow, map_ofNat]
      _ = (AdjoinRoot.of g) ((legendreSym q ((5 : ℕ) : ℤ) : ℤ) : ZMod q) := by rw [← heul]
      _ = ((legendreSym 5 (q : ℤ) : ℤ) : K) := by rw [hqr, map_intCast]
  have hmod5 : legendreSym 5 (q : ℤ) = legendreSym 5 ((q % 5 : ℕ) : ℤ) := by
    rw [legendreSym.mod 5 (q : ℤ)]
    rfl
  have hdiff_frob : (α - β) ^ q = α ^ q - β ^ q := by
    have h := map_sub (frobenius K q) α β
    simpa only [frobenius_def] using h
  constructor
  · intro h14
    have hleg : legendreSym 5 (q : ℤ) = 1 := by
      rw [hmod5]
      rcases h14 with h1 | h4
      · rw [h1]
        refine (legendreSym.eq_one_iff' 5 ?_).mpr ⟨1, by norm_num⟩
        intro h0; have := (ZMod.natCast_eq_zero_iff 1 5).mp (by simpa using h0); omega
      · rw [h4]
        refine (legendreSym.eq_one_iff' 5 ?_).mpr ⟨2, by norm_num⟩
        intro h0; have := (ZMod.natCast_eq_zero_iff 4 5).mp (by simpa using h0); omega
    have hsub_q : α ^ q - β ^ q = α - β := by
      calc α ^ q - β ^ q = (α - β) ^ q := hdiff_frob.symm
        _ = (α - β) ^ (q - 1) * (α - β) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
        _ = (5 : K) ^ (q / 2) * (α - β) := by rw [hdiff_qm1]
        _ = ((legendreSym 5 (q : ℤ) : ℤ) : K) * (α - β) := by rw [h5pow]
        _ = α - β := by rw [hleg]; simp
    have hαq : α ^ q = α := by
      have h2 : (2 : K) * (α ^ q - α) = 0 := by linear_combination hsum_q + hsub_q
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2_ne0)
    have hβq : β ^ q = β := by
      have h2 : (2 : K) * (β ^ q - β) = 0 := by linear_combination hsum_q - hsub_q
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2_ne0)
    have hαm1 : α ^ (q - 1) = 1 := by
      apply mul_right_cancel₀ hα_ne0
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), hαq]
    have hβm1 : β ^ (q - 1) = 1 := by
      apply mul_right_cancel₀ hβ_ne0
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), hβq]
    have hfib0 : ((q - 1).fib : K) = 0 := by
      have hb := hbinet (q - 1)
      rw [hαm1, hβm1, sub_self] at hb
      exact (mul_eq_zero.mp hb).resolve_left hdiff_ne0
    exact (CharP.cast_eq_zero_iff K q (q - 1).fib).mp hfib0
  · intro h23
    have hleg : legendreSym 5 (q : ℤ) = -1 := by
      rw [hmod5]
      rcases h23 with h2 | h3
      · rw [h2]
        refine (legendreSym.eq_neg_one_iff' 5).mpr ?_
        rintro ⟨y, hy⟩
        have hv := congrArg ZMod.val hy
        have hlt : y.val < 5 := y.val_lt
        rw [ZMod.val_mul, ZMod.val_natCast] at hv
        rcases (show y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 ∨ y.val = 4 by omega) with
          h | h | h | h | h <;> rw [h] at hv <;> omega
      · rw [h3]
        refine (legendreSym.eq_neg_one_iff' 5).mpr ?_
        rintro ⟨y, hy⟩
        have hv := congrArg ZMod.val hy
        have hlt : y.val < 5 := y.val_lt
        rw [ZMod.val_mul, ZMod.val_natCast] at hv
        rcases (show y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 ∨ y.val = 4 by omega) with
          h | h | h | h | h <;> rw [h] at hv <;> omega
    have hsub_q : α ^ q - β ^ q = β - α := by
      calc α ^ q - β ^ q = (α - β) ^ q := hdiff_frob.symm
        _ = (α - β) ^ (q - 1) * (α - β) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
        _ = (5 : K) ^ (q / 2) * (α - β) := by rw [hdiff_qm1]
        _ = ((legendreSym 5 (q : ℤ) : ℤ) : K) * (α - β) := by rw [h5pow]
        _ = β - α := by rw [hleg]; push_cast; ring
    have hαq : α ^ q = β := by
      have h2 : (2 : K) * (α ^ q - β) = 0 := by linear_combination hsum_q + hsub_q
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2_ne0)
    have hβq : β ^ q = α := by
      have h2 : (2 : K) * (β ^ q - α) = 0 := by linear_combination hsum_q - hsub_q
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2_ne0)
    have hαp1 : α ^ (q + 1) = -1 := by
      rw [pow_succ, hαq, mul_comm, hαβ_mul]
    have hβp1 : β ^ (q + 1) = -1 := by
      rw [pow_succ, hβq, hαβ_mul]
    have hfib0 : ((q + 1).fib : K) = 0 := by
      have hb := hbinet (q + 1)
      rw [hαp1, hβp1, sub_self] at hb
      exact (mul_eq_zero.mp hb).resolve_left hdiff_ne0
    exact (CharP.cast_eq_zero_iff K q (q + 1).fib).mp hfib0

lemma selfridge_structural : OMA.R_Selfridge_selfridge_conjecture_R2.H1 := by
  intro n hn hnp
  have hn_mod5 : n % 5 = 2 ∨ n % 5 = 3 := by
    rcases hn.mod_5 with h2 | h3
    · exact Or.inl h2
    · exact Or.inr h3
  have hn_gt1 : 1 < n := by omega
  have hn_not_sq : ¬ IsSquare n := by
    rintro ⟨m, hm⟩
    have hmul : n % 5 = ((m % 5) * (m % 5)) % 5 := by
      rw [hm, Nat.mul_mod]
    have hlt5 : m % 5 < 5 := Nat.mod_lt m (by decide)
    rcases (show m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 by omega) with
      h0 | h1 | h2 | h3 | h4 <;>
      simp only [*] at hmul <;>
      omega
  have hex_q : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q < n ∧ (q ≡ 2 [MOD 5] ∨ q ≡ 3 [MOD 5]) := by
    obtain ⟨q, hq, hqn, hq23⟩ := exists_prime_mod5_23 n hn_mod5
    have hle : q ≤ n := Nat.le_of_dvd (by omega) hqn
    have hne : q ≠ n := fun h => hnp (h ▸ hq)
    refine ⟨q, hq, hqn, by omega, ?_⟩
    rcases hq23 with h2 | h3
    · exact Or.inl h2
    · exact Or.inr h3
  refine ⟨hn_gt1, hn_not_sq, hex_q, ?_⟩
  intro q hq hqn
  dsimp only
  have hq_ne2 : q ≠ 2 := by
    intro h2
    have h2n : 2 ∣ n := h2 ▸ hqn
    obtain ⟨t, ht⟩ := hn.is_odd
    obtain ⟨u, hu⟩ := h2n
    omega
  have hq_odd : Odd q := hq.odd_of_ne_two hq_ne2
  have hq_ne5 : q ≠ 5 := by
    intro h5
    have h5n : 5 ∣ n := h5 ▸ hqn
    omega
  haveI : Fact q.Prime := ⟨hq⟩
  have hord_nm1 : orderOf (2 : ZMod q) ∣ n - 1 := by
    have hmod : 2 ^ (n - 1) ≡ 1 [MOD q] := hn.pow_2.of_dvd hqn
    have hpow : (2 : ZMod q) ^ (n - 1) = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff (2 ^ (n - 1)) 1 q).mpr hmod
      simpa using h
    exact orderOf_dvd_of_pow_eq_one hpow
  have hord_qm1 : orderOf (2 : ZMod q) ∣ q - 1 := by
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h0
      have h2n : ((2 : ℕ) : ZMod q) = 0 := by simpa using h0
      have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2n
      have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd
      have := hq.two_le
      omega
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have hord_gcd : orderOf (2 : ZMod q) ∣ Nat.gcd (n - 1) (q - 1) :=
    Nat.dvd_gcd hord_nm1 hord_qm1
  let S : Set ℕ := {k : ℕ | 0 < k ∧ q ∣ k.fib}
  let α : ℕ := sInf S
  have hq_dvd_fib_np1 : q ∣ (n + 1).fib := by
    have hmod : (n + 1).fib ≡ 0 [MOD q] := hn.fib.of_dvd hqn
    exact Nat.dvd_of_mod_eq_zero hmod
  have hS_ne : S.Nonempty := ⟨n + 1, Nat.succ_pos n, hq_dvd_fib_np1⟩
  have hα_mem : α ∈ S := Nat.sInf_mem hS_ne
  have hα_pos : 0 < α := hα_mem.1
  have hα_fib : q ∣ α.fib := hα_mem.2
  have hα_dvd : ∀ k : ℕ, q ∣ k.fib → α ∣ k := by
    intro k hk
    by_cases hk0 : k = 0
    · rw [hk0]; exact dvd_zero α
    · have hg_pos : 0 < Nat.gcd α k := Nat.gcd_pos_of_pos_left k hα_pos
      have hg_fib : q ∣ (Nat.gcd α k).fib := by
        rw [Nat.fib_gcd]
        exact Nat.dvd_gcd hα_fib hk
      have hle1 : α ≤ Nat.gcd α k := Nat.sInf_le ⟨hg_pos, hg_fib⟩
      have hle2 : Nat.gcd α k ≤ α := Nat.gcd_le_left k hα_pos
      have heq : Nat.gcd α k = α := le_antisymm hle2 hle1
      rw [← heq]
      exact Nat.gcd_dvd_right α k
  have hα_np1 : α ∣ n + 1 := hα_dvd (n + 1) hq_dvd_fib_np1
  obtain ⟨hluc14, hluc23⟩ := fib_dvd_of_prime_mod5 hq hq_ne2 hq_ne5
  have hα_qm1 : (q ≡ 1 [MOD 5] ∨ q ≡ 4 [MOD 5]) → α ∣ q - 1 := by
    intro h14
    have h14' : q % 5 = 1 ∨ q % 5 = 4 := by
      rcases h14 with h1 | h4
      · exact Or.inl h1
      · exact Or.inr h4
    exact hα_dvd (q - 1) (hluc14 h14')
  have hα_qp1 : (q ≡ 2 [MOD 5] ∨ q ≡ 3 [MOD 5]) → α ∣ q + 1 := by
    intro h23
    have h23' : q % 5 = 2 ∨ q % 5 = 3 := by
      rcases h23 with h2 | h3
      · exact Or.inl h2
      · exact Or.inr h3
    exact hα_dvd (q + 1) (hluc23 h23')
  have hgcd_2 : Nat.gcd (orderOf (2 : ZMod q)) α ∣ 2 := by
    have hd1 : Nat.gcd (orderOf (2 : ZMod q)) α ∣ n - 1 :=
      dvd_trans (Nat.gcd_dvd_left _ _) hord_nm1
    have hd2 : Nat.gcd (orderOf (2 : ZMod q)) α ∣ n + 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) hα_np1
    have hd3 : Nat.gcd (orderOf (2 : ZMod q)) α ∣ (n - 1) + 2 := by
      rwa [show n - 1 + 2 = n + 1 by omega]
    exact (Nat.dvd_add_right hd1).mp hd3
  exact ⟨hq_odd, hq_ne5, hord_gcd, hα_pos, hα_np1, hα_qm1, hα_qp1, hgcd_2⟩

end OMA.P_Selfridge_selfridge_conjecture_R2_H1

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R2.H1 :=
  OMA.P_Selfridge_selfridge_conjecture_R2_H1.selfridge_structural

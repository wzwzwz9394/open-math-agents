import OMAReductions.R_Erdos1052_erdos_1052_R43_H2_R1_H2_R1

/-! Proof of Erdos1052.erdos_1052.R43.H2.R1.H2.R1.H1.

Decompose P into at most C disjoint maximal chains starting at heads
h with (1 + h) / 2 not in P. Along a chain h_j = 2^j (h - 1) + 1:
  1. By Fermat's Little Theorem, h_{h - 1} = 2^(h - 1) (h - 1) + 1 = 0 mod h
     and h_{h - 1} > h, so h_{h - 1} is composite and every chain has
     length r < h - 1.
  2. Telescoping gives prod_{j <= r} (1 + 1 / h_j) = (h + 1) / (h - 1 + 2^(-r))
     < 1 + 2 / (h - 1).
Define T as {1} union all chain products with h >= 3, r < h - 1, and
exponents g j >= 1. Every sequence in T has an antitone subsequence
(either h_n = 0 infinitely often, h_n unbounded with values approaching 1
from above, or h_n and r_n stabilize and we extract a subsequence where
each exponent sequence is monotone). Iterating C times yields an antitone
subsequence for any sequence of products of C elements of T, preventing
products strictly below 2 from approaching 2.
-/

open Finset

private def chainElem (h j : ℕ) : ℕ := 2 ^ j * (h - 1) + 1

private lemma chainElem_zero (h : ℕ) (hh : 1 ≤ h) : chainElem h 0 = h := by
  simp [chainElem]
  omega

private lemma chainElem_pos (h j : ℕ) : 0 < chainElem h j := by
  simp [chainElem]

private lemma chainElem_ge_three {h : ℕ} (hh : 3 ≤ h) (j : ℕ) : 3 ≤ chainElem h j := by
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have : 2 ≤ 2 ^ j * (h - 1) := by
    calc 2 = 1 * 2 := by norm_num
      _ ≤ 2 ^ j * (h - 1) := Nat.mul_le_mul hp (by omega)
  simp only [chainElem]
  omega

private lemma chainElem_succ (h j : ℕ) :
    chainElem h (j + 1) = 2 * chainElem h j - 1 := by
  simp only [chainElem, pow_succ]
  have : 2 ^ j * 2 * (h - 1) = 2 * (2 ^ j * (h - 1)) := by ring
  omega

private lemma half_succ_chainElem (h j : ℕ) :
    (1 + chainElem h (j + 1)) / 2 = chainElem h j := by
  simp only [chainElem, pow_succ]
  have : 2 ^ j * 2 * (h - 1) = 2 * (2 ^ j * (h - 1)) := by ring
  omega

private lemma chainElem_injective {h : ℕ} (hh : 2 ≤ h) :
    Function.Injective (chainElem h) := by
  intro i j hij
  simp only [chainElem] at hij
  have h1 : 2 ^ i * (h - 1) = 2 ^ j * (h - 1) := by omega
  have h2 : 2 ^ i = 2 ^ j := Nat.eq_of_mul_eq_mul_right (by omega) h1
  exact Nat.pow_right_injective (by norm_num : 1 < 2) h2

private lemma chainElem_not_prime_at_pred {h : ℕ} (hh : Nat.Prime h) (h2 : h ≠ 2) :
    ¬ Nat.Prime (chainElem h (h - 1)) := by
  have hge3 : 3 ≤ h := by
    have := hh.two_le
    omega
  have hcop : Nat.Coprime 2 h := by
    refine (Nat.coprime_primes Nat.prime_two hh).mpr ?_
    exact Ne.symm h2
  have hflt : 2 ^ (h - 1) ≡ 1 [MOD h] := Nat.ModEq.pow_card_sub_one_eq_one hh hcop
  have hmod : 2 ^ (h - 1) % h = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hh.one_lt] using hflt
  have hdvd : h ∣ chainElem h (h - 1) := by
    simp only [chainElem]
    have hp : 1 ≤ 2 ^ (h - 1) := Nat.one_le_two_pow
    have hle : 2 ^ (h - 1) - 1 ≤ h * 2 ^ (h - 1) := by
      calc 2 ^ (h - 1) - 1 ≤ 1 * 2 ^ (h - 1) := by omega
        _ ≤ h * 2 ^ (h - 1) := Nat.mul_le_mul_right _ (by omega)
    have hmul : 2 ^ (h - 1) * (h - 1) + 1 = 2 ^ (h - 1) * h - (2 ^ (h - 1) - 1) := by
      have hcomm : 2 ^ (h - 1) * h = h * 2 ^ (h - 1) := Nat.mul_comm _ _
      rw [hcomm]
      zify [hp, (by omega : 1 ≤ h), hle]
      ring
    rw [hmul]
    refine Nat.dvd_sub (dvd_mul_left h _) ?_
    exact (Nat.modEq_iff_dvd' hp).mp hflt.symm
  have hgt : h < chainElem h (h - 1) := by
    simp only [chainElem]
    have hp : 2 ≤ 2 ^ (h - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 * (h - 1) ≤ 2 ^ (h - 1) * (h - 1) := Nat.mul_le_mul_right (h - 1) hp
    omega
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd h hdvd with h1 | heq
  · exact hh.ne_one h1
  · omega

private lemma exists_chain_stop {P : Finset ℕ} {h : ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2) (hh : h ∈ P) :
    ∃ j : ℕ, chainElem h j ∉ P := by
  refine ⟨h - 1, ?_⟩
  intro hmem
  exact chainElem_not_prime_at_pred (hP h hh).1 (hP h hh).2 (hP _ hmem).1

private lemma prod_chain_eq_telescope {h : ℕ} (hh : 3 ≤ h) (r : ℕ) :
    ∏ j ∈ range (r + 1), (1 + (chainElem h j : ℝ)⁻¹) =
      ((h : ℝ) + 1) / (((h : ℝ) - 1) + (2 : ℝ)⁻¹ ^ r) := by
  induction r with
  | zero =>
    rw [range_one, prod_singleton, chainElem_zero h (by omega)]
    have hpos : (h : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
    ring
  | succ r ih =>
    rw [prod_range_succ, ih]
    have hpos_h : (0 : ℝ) < (h : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    have hpos_e : (0 : ℝ) < (chainElem h (r + 1) : ℝ) := by
      exact_mod_cast chainElem_pos h (r + 1)
    have hd1 : ((h : ℝ) - 1) + (2 : ℝ)⁻¹ ^ r ≠ 0 := by positivity
    have hd2 : ((h : ℝ) - 1) + (2 : ℝ)⁻¹ ^ (r + 1) ≠ 0 := by positivity
    have hce : (chainElem h (r + 1) : ℝ) =
        (2 : ℝ) ^ (r + 1) * ((h : ℝ) - 1) + 1 := by
      simp only [chainElem]
      push_cast [Nat.cast_sub (by omega : 1 ≤ h)]
      ring
    have h2p : (2 : ℝ) ^ (r + 1) ≠ 0 := by positivity
    have hinv : (2 : ℝ)⁻¹ ^ r = 1 / (2 : ℝ) ^ r := by simp [inv_pow]
    have hinv1 : (2 : ℝ)⁻¹ ^ (r + 1) = 1 / (2 : ℝ) ^ (r + 1) := by simp [inv_pow]
    rw [hce, hinv, hinv1]
    field_simp
    ring

private lemma chain_prod_lt_bound {h r : ℕ} {g : ℕ → ℕ}
    (hh : 3 ≤ h) (hg : ∀ j, 1 ≤ g j) :
    ∏ j ∈ range (r + 1), (1 + (chainElem h j : ℝ)⁻¹ ^ g j) <
      1 + 2 / ((h : ℝ) - 1) := by
  have hle : ∏ j ∈ range (r + 1), (1 + (chainElem h j : ℝ)⁻¹ ^ g j) ≤
      ∏ j ∈ range (r + 1), (1 + (chainElem h j : ℝ)⁻¹) := by
    refine Finset.prod_le_prod (fun j _ => by positivity) ?_
    intro j _
    have hc1 : (1 : ℝ) ≤ (chainElem h j : ℝ) := by
      exact_mod_cast chainElem_pos h j
    have hinv_le1 : (chainElem h j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    have hpow : (chainElem h j : ℝ)⁻¹ ^ g j ≤ (chainElem h j : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) hinv_le1 (hg j)
    simpa using add_le_add_left hpow 1
  have htel := prod_chain_eq_telescope hh r
  have hpos_h : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have hlt : ((h : ℝ) + 1) / (((h : ℝ) - 1) + (2 : ℝ)⁻¹ ^ r) <
      1 + 2 / ((h : ℝ) - 1) := by
    have hEq : 1 + 2 / ((h : ℝ) - 1) = ((h : ℝ) + 1) / ((h : ℝ) - 1) := by
      field_simp
      ring
    rw [hEq]
    have hnum : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    have hden_lt : (h : ℝ) - 1 < ((h : ℝ) - 1) + (2 : ℝ)⁻¹ ^ r := by
      have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r := by positivity
      linarith
    exact div_lt_div_of_pos_left hnum hpos_h hden_lt
  linarith

private def InT (x : ℝ) : Prop :=
  x = 1 ∨ ∃ (h r : ℕ) (g : ℕ → ℕ), 3 ≤ h ∧ r < h - 1 ∧ (∀ j, 1 ≤ g j) ∧
    x = ∏ j ∈ range (r + 1), (1 + (chainElem h j : ℝ)⁻¹ ^ g j)

private lemma InT_ge_one {x : ℝ} (hx : InT x) : 1 ≤ x := by
  rcases hx with rfl | ⟨h, r, g, hh, -, -, rfl⟩
  · norm_num
  · refine Finset.one_le_prod ?_
    intro j _
    have : (0 : ℝ) ≤ (chainElem h j : ℝ)⁻¹ ^ g j := by positivity
    linarith

private lemma exists_nat_monotone_subseq (a : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Monotone (a ∘ φ) := by
  -- Either infinitely many indices attain a value never beaten later, or not.
  by_cases hinf : ∀ N : ℕ, ∃ n ≥ N, ∀ m ≥ n, a n ≤ a m
  · have hstep : ∀ k : ℕ, ∃ n ≥ k, ∀ m ≥ n, a n ≤ a m := hinf
    let next : ℕ → ℕ := fun n => Classical.choose (hstep (n + 1))
    let φ : ℕ → ℕ := fun k => Nat.rec (Classical.choose (hstep 0)) (fun _ prev => next prev) k
    have hsm : StrictMono φ := by
      refine strictMono_nat_of_lt_succ ?_
      intro k
      have hs := (Classical.choose_spec (hstep (φ k + 1))).1
      exact Nat.lt_of_succ_le hs
    have hmono : Monotone (a ∘ φ) := by
      refine monotone_nat_of_le_succ ?_
      intro k
      change a (φ k) ≤ a (φ (k + 1))
      cases k with
      | zero =>
        exact (Classical.choose_spec (hstep 0)).2 (φ 1) (hsm (Nat.zero_lt_one)).le
      | succ k =>
        exact (Classical.choose_spec (hstep (φ k + 1))).2 (φ (k + 2))
          (hsm (Nat.lt_succ_self (k + 1))).le
    exact ⟨φ, hsm, hmono⟩
  · -- After some N, every n has a strictly smaller value later: impossible in ℕ!
    push Not at hinf
    obtain ⟨N, hN⟩ := hinf
    have hdesc : ∀ n ≥ N, ∃ m > n, a m < a n := by
      intro n hn
      obtain ⟨m, hmn, ham⟩ := hN n hn
      refine ⟨m, ?_, ham⟩
      by_contra hle
      have heq : m = n := by omega
      subst heq
      omega
    let g : ℕ → ℕ := fun k => Nat.rec N (fun _ prev =>
      if h : prev ≥ N then Classical.choose (hdesc prev h) else N) k
    have hg_ge : ∀ k, N ≤ g k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        simp only [g, ih, ↓reduceDIte]
        have := (Classical.choose_spec (hdesc (g k) ih)).1
        omega
    have ha_desc : ∀ k, a (g (k + 1)) < a (g k) := by
      intro k
      have ih := hg_ge k
      simp only [g, ih, ↓reduceDIte]
      exact (Classical.choose_spec (hdesc (g k) ih)).2
    have hnot : ¬ WellFounded ((· < ·) : ℕ → ℕ → Prop) := by
      intro hwf
      have := hwf.min_mem (Set.range (a ∘ g)) ⟨a (g 0), 0, rfl⟩
      obtain ⟨k, hk⟩ := this
      dsimp only [Function.comp] at hk
      have hmin := hwf.min_le (show a (g (k + 1)) ∈ Set.range (a ∘ g) from ⟨k + 1, rfl⟩)
      exact absurd (ha_desc k) (not_lt_of_ge (by rw [hk]; exact hmin))
    exact absurd wellFounded_lt hnot

private lemma exists_const_subseq_lt :
    ∀ {M : ℕ} {b : ℕ → ℕ}, (∀ n, b n < M) →
      ∃ (c : ℕ) (φ : ℕ → ℕ), c < M ∧ StrictMono φ ∧ ∀ n, b (φ n) = c
  | 0, _, hb => absurd (hb 0) (Nat.not_lt_zero _)
  | M + 1, b, hb => by
    by_cases hinf : ∀ k : ℕ, ∃ n ≥ k, b n = M
    · let φ : ℕ → ℕ := fun k => Nat.rec (Classical.choose (hinf 0))
        (fun _ prev => Classical.choose (hinf (prev + 1))) k
      have hsm : StrictMono φ := by
        refine strictMono_nat_of_lt_succ ?_
        intro k
        exact Nat.lt_of_succ_le (Classical.choose_spec (hinf (φ k + 1))).1
      have hc : ∀ k, b (φ k) = M := by
        intro k
        cases k with
        | zero => exact (Classical.choose_spec (hinf 0)).2
        | succ k => exact (Classical.choose_spec (hinf (φ k + 1))).2
      exact ⟨M, φ, Nat.lt_succ_self M, hsm, hc⟩
    · push Not at hinf
      obtain ⟨N, hN⟩ := hinf
      have hlt : ∀ n, b (N + n) < M := fun n => by
        have h1 := hb (N + n)
        have h2 := hN (N + n) (Nat.le_add_right N n)
        omega
      obtain ⟨c, φ, hcM, hsm, heq⟩ := exists_const_subseq_lt hlt
      exact ⟨c, fun k => N + φ k, Nat.lt_succ_of_lt hcM,
        fun i j hij => Nat.add_lt_add_left (hsm hij) N, heq⟩

private lemma exists_all_monotone_subseq (m : ℕ) (g : ℕ → ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j < m, Monotone (fun k => g (φ k) j) := by
  induction m with
  | zero => exact ⟨id, strictMono_id, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨φ, hsm, hmono⟩ := ih
    obtain ⟨ψ, hψsm, hψmono⟩ := exists_nat_monotone_subseq (fun k => g (φ k) m)
    refine ⟨φ ∘ ψ, hsm.comp hψsm, ?_⟩
    intro j hj
    by_cases hjm : j = m
    · subst hjm
      exact hψmono
    · have hj' : j < m := by omega
      exact (hmono j hj').comp hψsm.monotone

private lemma exists_antitone_subseq_inT {f : ℕ → ℝ} (hf : ∀ n, InT (f n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Antitone (f ∘ φ) := by
  by_cases h1 : ∀ N : ℕ, ∃ n ≥ N, f n = 1
  · let φ : ℕ → ℕ := fun k => Nat.rec (Classical.choose (h1 0))
      (fun _ prev => Classical.choose (h1 (prev + 1))) k
    have hsm : StrictMono φ := by
      refine strictMono_nat_of_lt_succ ?_
      intro k
      have := (Classical.choose_spec (h1 (φ k + 1))).1
      change φ k < Classical.choose (h1 (φ k + 1))
      omega
    have heq : ∀ k, f (φ k) = 1 := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (h1 0)).2
      | succ k => exact (Classical.choose_spec (h1 (φ k + 1))).2
    exact ⟨φ, hsm, fun i j _ => by simp [heq]⟩
  push Not at h1
  obtain ⟨N0, hN0⟩ := h1
  -- For n >= N0, f n != 1, so we have a canonical chain representation.
  have hrep : ∀ n : ℕ, ∃ (h r : ℕ) (g : ℕ → ℕ),
      3 ≤ h ∧ r < h - 1 ∧ (∀ j, 1 ≤ g j) ∧
      f (N0 + n) = ∏ j ∈ range (r + 1), (1 + (chainElem h j : ℝ)⁻¹ ^ g j) := by
    intro n
    have hne : f (N0 + n) ≠ 1 := hN0 (N0 + n) (Nat.le_add_right N0 n)
    rcases hf (N0 + n) with heq | hch
    · exact absurd heq hne
    · exact hch
  choose H R G hH hR hG hFeq using hrep
  have hfgt1 : ∀ n : ℕ, 1 < f (N0 + n) := by
    intro n
    have hge : 1 ≤ f (N0 + n) := InT_ge_one (hf (N0 + n))
    have hne : f (N0 + n) ≠ 1 := hN0 (N0 + n) (Nat.le_add_right N0 n)
    exact lt_of_le_of_ne hge (Ne.symm hne)
  have hbound : ∀ n : ℕ, f (N0 + n) < 1 + 2 / ((H n : ℝ) - 1) := by
    intro n
    rw [hFeq n]
    exact chain_prod_lt_bound (hH n) (hG n)
  by_cases hub : ∀ N M : ℕ, ∃ n ≥ N, M ≤ H n
  · -- Unbounded H: build a strictly decreasing subsequence using 1 + 2/(H n - 1) -> 1.
    have hnext : ∀ k : ℕ, ∃ n > k, f (N0 + n) ≤ f (N0 + k) := by
      intro k
      have hdiff : 0 < f (N0 + k) - 1 := by linarith [hfgt1 k]
      obtain ⟨M0, hM0⟩ := exists_nat_gt (2 / (f (N0 + k) - 1))
      let M := M0 + 2
      obtain ⟨n, hn, hMn⟩ := hub (k + 1) M
      refine ⟨n, by omega, ?_⟩
      have hlt := hbound n
      have hMpos : (0 : ℝ) < (M : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ M)
        linarith
      have hHge : (M : ℝ) - 1 ≤ (H n : ℝ) - 1 := by
        have : (M : ℝ) ≤ (H n : ℝ) := by exact_mod_cast hMn
        linarith
      have hdiv_le : 2 / ((H n : ℝ) - 1) ≤ 2 / ((M : ℝ) - 1) :=
        div_le_div_of_nonneg_left (by norm_num) hMpos hHge
      have hsmall : 2 / ((M : ℝ) - 1) < f (N0 + k) - 1 := by
        have : (2 : ℝ) / (f (N0 + k) - 1) < (M : ℝ) - 1 := by
          have hM1 : (M0 : ℝ) < (M : ℝ) - 1 := by
            push_cast [M]
            linarith
          linarith
        exact (div_lt_iff₀ hMpos).mpr (by
          have := (div_lt_iff₀ hdiff).mp this
          linarith)
      linarith
    let ψ : ℕ → ℕ := fun k => Nat.rec 0 (fun _ prev => Classical.choose (hnext prev)) k
    have hψsm : StrictMono ψ := by
      refine strictMono_nat_of_lt_succ ?_
      intro k
      exact (Classical.choose_spec (hnext (ψ k))).1
    have hψanti : Antitone (fun k => f (N0 + ψ k)) := by
      refine antitone_nat_of_succ_le ?_
      intro k
      exact (Classical.choose_spec (hnext (ψ k))).2
    refine ⟨fun k => N0 + ψ k, ?_, hψanti⟩
    intro i j hij
    exact Nat.add_lt_add_left (hψsm hij) N0
  · push Not at hub
    obtain ⟨N1, M, hM⟩ := hub
    obtain ⟨h0, φ1, _, hφ1sm, hφ1eq⟩ :=
      exists_const_subseq_lt (b := fun k => H (N1 + k)) (M := M) (fun k => hM (N1 + k) (Nat.le_add_right N1 k))
    have hh0 : 3 ≤ h0 := by
      have := hH (N1 + φ1 0)
      rw [hφ1eq 0] at this
      exact this
    obtain ⟨r0, φ2, _, hφ2sm, hφ2eq⟩ :=
      exists_const_subseq_lt (b := fun k => R (N1 + φ1 k)) (M := h0 - 1)
        (fun k => by have := hR (N1 + φ1 k); rw [hφ1eq k] at this; exact this)
    obtain ⟨φ3, hφ3sm, hφ3mono⟩ :=
      exists_all_monotone_subseq (r0 + 1) (fun k j => G (N1 + φ1 (φ2 k)) j)
    let φ : ℕ → ℕ := fun k => N0 + (N1 + φ1 (φ2 (φ3 k)))
    have hsm : StrictMono φ := by
      intro i j hij
      exact Nat.add_lt_add_left (Nat.add_lt_add_left (hφ1sm (hφ2sm (hφ3sm hij))) N1) N0
    have hanti : Antitone (f ∘ φ) := by
      intro i j hij
      change f (N0 + (N1 + φ1 (φ2 (φ3 j)))) ≤ f (N0 + (N1 + φ1 (φ2 (φ3 i))))
      rw [hFeq (N1 + φ1 (φ2 (φ3 j))), hFeq (N1 + φ1 (φ2 (φ3 i)))]
      rw [hφ1eq (φ2 (φ3 j)), hφ1eq (φ2 (φ3 i)), hφ2eq (φ3 j), hφ2eq (φ3 i)]
      refine Finset.prod_le_prod (fun l _ => by positivity) ?_
      intro l hl
      have hl' : l < r0 + 1 := mem_range.mp hl
      have hgle : G (N1 + φ1 (φ2 (φ3 i))) l ≤ G (N1 + φ1 (φ2 (φ3 j))) l :=
        hφ3mono l hl' hij
      have hc1 : (1 : ℝ) ≤ (chainElem h0 l : ℝ) := by
        exact_mod_cast chainElem_pos h0 l
      have hinv_le1 : (chainElem h0 l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
      have hpow : (chainElem h0 l : ℝ)⁻¹ ^ G (N1 + φ1 (φ2 (φ3 j))) l ≤
          (chainElem h0 l : ℝ)⁻¹ ^ G (N1 + φ1 (φ2 (φ3 i))) l :=
        pow_le_pow_of_le_one (by positivity) hinv_le1 hgle
      linarith
    exact ⟨φ, hsm, hanti⟩

private lemma exists_antitone_subseq_prod :
    ∀ (C : ℕ) (a : ℕ → Fin C → ℝ), (∀ n i, InT (a n i)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Antitone (fun k => ∏ i : Fin C, a (φ k) i)
  | 0, _, _ => ⟨id, strictMono_id, fun _ _ _ => by simp⟩
  | C + 1, a, ha => by
    obtain ⟨φ, hφsm, hφanti⟩ :=
      exists_antitone_subseq_prod C (fun n i => a n i.castSucc) (fun n i => ha n i.castSucc)
    obtain ⟨ψ, hψsm, hψanti⟩ :=
      exists_antitone_subseq_inT (fun k => ha (φ k) (Fin.last C))
    refine ⟨φ ∘ ψ, hφsm.comp hψsm, ?_⟩
    intro i j hij
    simp only [Function.comp_apply, Fin.prod_univ_castSucc]
    have h1 : ∏ x : Fin C, a (φ (ψ j)) x.castSucc ≤ ∏ x : Fin C, a (φ (ψ i)) x.castSucc :=
      hφanti (hψsm.monotone hij)
    have h2 : a (φ (ψ j)) (Fin.last C) ≤ a (φ (ψ i)) (Fin.last C) :=
      hψanti hij
    have hp1 : 0 ≤ ∏ x : Fin C, a (φ (ψ j)) x.castSucc :=
      Finset.prod_nonneg (fun x _ => by linarith [InT_ge_one (ha (φ (ψ j)) x.castSucc)])
    have hp2 : 0 ≤ a (φ (ψ i)) (Fin.last C) :=
      by linarith [InT_ge_one (ha (φ (ψ i)) (Fin.last C))]
    exact mul_le_mul h1 h2 (by linarith [InT_ge_one (ha (φ (ψ j)) (Fin.last C))]) (by linarith)

private lemma exists_chain_decomp {P : Finset ℕ} {e : ℕ → ℕ} {C : ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ 0 < e p)
    (hcard : (P.filter fun p => (1 + p) / 2 ∉ P).card ≤ C) :
    ∃ a : Fin C → ℝ, (∀ i, InT (a i)) ∧
      ∏ p ∈ P, (1 + (p : ℝ)⁻¹ ^ e p) = ∏ i : Fin C, a i := by
  classical
  let heads := P.filter fun p => (1 + p) / 2 ∉ P
  have hP' : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  let len : ℕ → ℕ := fun h =>
    if hh : h ∈ P then Nat.find (exists_chain_stop hP' hh) else 0
  let chainSet : ℕ → Finset ℕ := fun h => (range (len h)).image (chainElem h)
  have hlen_pos : ∀ h ∈ P, 1 ≤ len h := by
    intro h hh
    simp only [len, hh, ↓reduceDIte]
    have h0 : chainElem h 0 ∈ P := by
      rw [chainElem_zero h (by have := (hP h hh).1.two_le; omega)]
      exact hh
    by_contra hlt
    have heq : Nat.find (exists_chain_stop hP' hh) = 0 := by omega
    have hspec := Nat.find_spec (exists_chain_stop hP' hh)
    rw [heq] at hspec
    exact hspec h0
  have hlen_le : ∀ h ∈ P, len h ≤ h - 1 := by
    intro h hh
    simp only [len, hh, ↓reduceDIte]
    exact Nat.find_min' (exists_chain_stop hP' hh) (by
      intro hmem
      exact chainElem_not_prime_at_pred (hP h hh).1 (hP h hh).2.1 (hP _ hmem).1)
  have hchain_mem : ∀ h ∈ P, ∀ j < len h, chainElem h j ∈ P := by
    intro h hh j hj
    simp only [len, hh, ↓reduceDIte] at hj
    by_contra hnot
    have := Nat.find_min' (exists_chain_stop hP' hh) hnot
    omega
  have hchain_sub : ∀ h ∈ heads, chainSet h ⊆ P := by
    intro h hh p hp
    have hhP : h ∈ P := (mem_filter.mp hh).1
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    exact hchain_mem h hhP j (mem_range.mp hj)
  have hcover : ∀ p ∈ P, ∃ h ∈ heads, p ∈ chainSet h := by
    intro p
    refine Nat.strong_induction_on p ?_
    intro p ih hp
    by_cases hhead : (1 + p) / 2 ∉ P
    · refine ⟨p, mem_filter.mpr ⟨hp, hhead⟩, ?_⟩
      refine mem_image.mpr ⟨0, mem_range.mpr (by have := hlen_pos p hp; omega), ?_⟩
      exact chainElem_zero p (by have := (hP p hp).1.two_le; omega)
    · push Not at hhead
      have hp3 : 3 ≤ p := by
        have := (hP p hp).1.two_le
        have := (hP p hp).2.1
        omega
      have hlt : (1 + p) / 2 < p := by omega
      obtain ⟨h, hh, hqmem⟩ := ih ((1 + p) / 2) hlt hhead
      have hhP : h ∈ P := (mem_filter.mp hh).1
      obtain ⟨j, hj, hjeq⟩ := mem_image.mp hqmem
      have hjlt : j < len h := mem_range.mp hj
      have hpeq : chainElem h (j + 1) = p := by
        have hpodd : p % 2 = 1 := by
          rcases (hP p hp).1.eq_two_or_odd with h2 | ho
          · exact absurd h2 (hP p hp).2.1
          · exact ho
        rw [chainElem_succ, hjeq]
        omega
      have hj1lt : j + 1 < len h := by
        by_contra hge
        have hEq : j + 1 = len h := by omega
        have hspec : chainElem h (len h) ∉ P := by
          simp only [len, hhP, ↓reduceDIte]
          exact Nat.find_spec (exists_chain_stop hP' hhP)
        rw [← hEq, hpeq] at hspec
        exact hspec hp
      exact ⟨h, hh, mem_image.mpr ⟨j + 1, mem_range.mpr hj1lt, hpeq⟩⟩
  have hPeq : P = heads.biUnion chainSet := by
    ext p
    constructor
    · intro hp
      obtain ⟨h, hh, hmem⟩ := hcover p hp
      exact mem_biUnion.mpr ⟨h, hh, hmem⟩
    · intro hp
      obtain ⟨h, hh, hmem⟩ := mem_biUnion.mp hp
      exact hchain_sub h hh hmem
  have hdisj : Set.PairwiseDisjoint (heads : Set ℕ) chainSet := by
    intro h1 hh1 h2 hh2 hne
    change Disjoint (chainSet h1) (chainSet h2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1P : h1 ∈ P := (mem_filter.mp hh1).1
    have h2P : h2 ∈ P := (mem_filter.mp hh2).1
    have h1hd : (1 + h1) / 2 ∉ P := (mem_filter.mp hh1).2
    have h2hd : (1 + h2) / 2 ∉ P := (mem_filter.mp hh2).2
    obtain ⟨j1, hj1, he1⟩ := mem_image.mp hp1
    obtain ⟨j2, hj2, he2⟩ := mem_image.mp hp2
    have hj1lt : j1 < len h1 := mem_range.mp hj1
    have hj2lt : j2 < len h2 := mem_range.mp hj2
    have heq : chainElem h1 j1 = chainElem h2 j2 := he1.trans he2.symm
    rcases le_total j1 j2 with hle | hle
    · have hsub : h1 = chainElem h2 (j2 - j1) := by
        simp only [chainElem] at heq ⊢
        have hpow : 2 ^ j2 = 2 ^ j1 * 2 ^ (j2 - j1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow, mul_assoc] at heq
        have hmul : h1 - 1 = 2 ^ (j2 - j1) * (h2 - 1) :=
          Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ j1) (by omega)
        have h1pos : 1 ≤ h1 := (hP h1 h1P).1.one_lt.le
        omega
      by_cases hj : j1 = j2
      · subst hj
        rw [Nat.sub_self, chainElem_zero h2 (hP h2 h2P).1.one_lt.le] at hsub
        exact hne hsub
      · have hd : j2 - j1 = (j2 - j1 - 1) + 1 := by omega
        rw [hd] at hsub
        have hprev : (1 + h1) / 2 = chainElem h2 (j2 - j1 - 1) := by
          rw [hsub]
          exact half_succ_chainElem h2 (j2 - j1 - 1)
        have hmemP : chainElem h2 (j2 - j1 - 1) ∈ P := hchain_mem h2 h2P _ (by omega)
        rw [← hprev] at hmemP
        exact h1hd hmemP
    · have hsub : h2 = chainElem h1 (j1 - j2) := by
        simp only [chainElem] at heq ⊢
        have hpow : 2 ^ j1 = 2 ^ j2 * 2 ^ (j1 - j2) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow, mul_assoc] at heq
        have hmul : h2 - 1 = 2 ^ (j1 - j2) * (h1 - 1) :=
          Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ j2) (by omega)
        have h2pos : 1 ≤ h2 := (hP h2 h2P).1.one_lt.le
        omega
      by_cases hj : j2 = j1
      · subst hj
        rw [Nat.sub_self, chainElem_zero h1 (hP h1 h1P).1.one_lt.le] at hsub
        exact hne hsub.symm
      · have hd : j1 - j2 = (j1 - j2 - 1) + 1 := by omega
        rw [hd] at hsub
        have hprev : (1 + h2) / 2 = chainElem h1 (j1 - j2 - 1) := by
          rw [hsub]
          exact half_succ_chainElem h1 (j1 - j2 - 1)
        have hmemP : chainElem h1 (j1 - j2 - 1) ∈ P := hchain_mem h1 h1P _ (by omega)
        rw [← hprev] at hmemP
        exact h2hd hmemP
  have hprod_eq : ∏ p ∈ P, (1 + (p : ℝ)⁻¹ ^ e p) =
      ∏ h ∈ heads, ∏ p ∈ chainSet h, (1 + (p : ℝ)⁻¹ ^ e p) := by
    rw [hPeq, Finset.prod_biUnion hdisj]
  let f : ℕ → ℝ := fun h => ∏ p ∈ chainSet h, (1 + (p : ℝ)⁻¹ ^ e p)
  have hfT : ∀ h ∈ heads, InT (f h) := by
    intro h hh
    have hhP : h ∈ P := (mem_filter.mp hh).1
    have hh3 : 3 ≤ h := by
      have := (hP h hhP).1.two_le
      have := (hP h hhP).2.1
      omega
    have hpos : 1 ≤ len h := hlen_pos h hhP
    have hle : len h ≤ h - 1 := hlen_le h hhP
    right
    refine ⟨h, len h - 1, fun j => if 1 ≤ e (chainElem h j) then e (chainElem h j) else 1,
      hh3, by omega, fun j => by dsimp only; split_ifs <;> omega, ?_⟩
    simp only [f, chainSet, Nat.sub_add_cancel hpos]
    rw [Finset.prod_image (fun i _ j _ hij => chainElem_injective (by omega) hij)]
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hmemP : chainElem h j ∈ P := hchain_mem h hhP j (mem_range.mp hj)
    have hepos : 1 ≤ e (chainElem h j) := (hP _ hmemP).2.2
    simp [hepos]
  let eList := heads.toList
  have hlen_list : eList.length ≤ C := by
    simpa [eList] using hcard
  let a : Fin C → ℝ := fun i =>
    if hi : i.1 < eList.length then f (eList[i.1]'hi) else 1
  refine ⟨a, ?_, ?_⟩
  · intro i
    simp only [a]
    split_ifs with hi
    · exact hfT _ (mem_toList.mp (List.getElem_mem hi))
    · left; rfl
  · rw [hprod_eq]
    have hlist : ∏ h ∈ heads, f h = (eList.map f).prod := by
      have htf : eList.toFinset = heads := by simp [eList]
      rw [← htf, List.prod_toFinset f (heads.nodup_toList)]
    rw [hlist]
    have hsum : ∏ i : Fin C, a i =
        ∏ i ∈ range C, (if hi : i < eList.length then f (eList[i]'hi) else 1) := by
      exact Fin.prod_univ_eq_prod_range
        (fun i => if hi : i < eList.length then f (eList[i]'hi) else 1) C
    rw [hsum]
    have hsplit : range C = range eList.length ∪ (range C \ range eList.length) := by
      ext x
      simp only [mem_union, mem_range, mem_sdiff]
      omega
    have hdisj' : Disjoint (range eList.length) (range C \ range eList.length) :=
      disjoint_sdiff_self_right
    rw [hsplit, Finset.prod_union hdisj']
    have htail : ∏ i ∈ range C \ range eList.length,
        (if hi : i < eList.length then f (eList[i]'hi) else 1) = 1 := by
      refine Finset.prod_eq_one ?_
      intro i hi
      have hge : ¬ i < eList.length := by
        have := (mem_sdiff.mp hi).2
        simpa [mem_range] using this
      simp [hge]
    rw [htail, mul_one]
    have hhead : ∏ i ∈ range eList.length,
        (if hi : i < eList.length then f (eList[i]'hi) else 1) =
        ∏ i : Fin eList.length, f (eList[i.1]'i.2) := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl ?_
      intro i _
      simp [i.2]
    rw [hhead]
    have hlprod : ∀ l : List ℕ, ∏ i : Fin l.length, f l[i.1] = (l.map f).prod := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        rw [List.map_cons, List.prod_cons]
        simp [Fin.prod_univ_succ, ih]
    exact (hlprod eList).symm

private lemma ratio_eq_prod {P : Finset ℕ} {e : ℕ → ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ 0 < e p) :
    ((∏ p ∈ P, (1 + p ^ e p) : ℕ) : ℝ) / ((∏ p ∈ P, p ^ e p : ℕ) : ℝ) =
      ∏ p ∈ P, (1 + (p : ℝ)⁻¹ ^ e p) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
  rw [inv_pow]
  field_simp [hp0]
  ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R43_H2_R1_H2_R1.H1 := by
  intro C
  by_contra h
  push Not at h
  choose P e hP hhead hlt hge using h
  have hQ : ∀ n : ℕ, ∃ a : Fin C → ℝ, (∀ i, InT (a i)) ∧
      ∏ p ∈ P n, (1 + (p : ℝ)⁻¹ ^ e n p) = ∏ i : Fin C, a i :=
    fun n => exists_chain_decomp (hP n) (hhead n)
  choose a ha hprod using hQ
  obtain ⟨φ, hφsm, hφanti⟩ := exists_antitone_subseq_prod C a ha
  let Q : ℕ → ℝ := fun n => ∏ i : Fin C, a n i
  have hMpos : ∀ n : ℕ, (0 : ℝ) < ((∏ p ∈ P n, p ^ e n p : ℕ) : ℝ) := by
    intro n
    exact_mod_cast Finset.prod_pos (fun p hp => pow_pos (hP n p hp).1.pos _)
  have hQlt : ∀ n : ℕ, Q n < 2 := by
    intro n
    change ∏ i : Fin C, a n i < 2
    rw [← hprod n, ← ratio_eq_prod (hP n)]
    exact (div_lt_iff₀ (hMpos n)).mpr (by exact_mod_cast hlt n)
  have hQge : ∀ n : ℕ, 2 * (n : ℝ) ≤ ((n : ℝ) + 1) * Q n := by
    intro n
    have hcast : ((n : ℝ) + 1) * ((∏ p ∈ P n, (1 + p ^ e n p) : ℕ) : ℝ) ≥
        (n : ℝ) * (2 * ((∏ p ∈ P n, p ^ e n p : ℕ) : ℝ)) := by
      exact_mod_cast hge n
    have hdiv := (div_le_div_iff_of_pos_right (hMpos n)).mpr hcast
    have h1 : ((n : ℝ) + 1) * (((∏ p ∈ P n, (1 + p ^ e n p) : ℕ) : ℝ) /
        ((∏ p ∈ P n, p ^ e n p : ℕ) : ℝ)) =
        (((n : ℝ) + 1) * ((∏ p ∈ P n, (1 + p ^ e n p) : ℕ) : ℝ)) /
        ((∏ p ∈ P n, p ^ e n p : ℕ) : ℝ) := by ring
    have h2 : ((n : ℝ) * (2 * ((∏ p ∈ P n, p ^ e n p : ℕ) : ℝ))) /
        ((∏ p ∈ P n, p ^ e n p : ℕ) : ℝ) = 2 * (n : ℝ) := by
      rw [mul_left_comm, ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt (hMpos n))]
    change 2 * (n : ℝ) ≤ ((n : ℝ) + 1) * ∏ i : Fin C, a n i
    rw [← hprod n, ← ratio_eq_prod (hP n), h1]
    rw [h2] at hdiv
    exact hdiv
  have hgap : 0 < 2 - Q (φ 0) := by linarith [hQlt (φ 0)]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (2 - Q (φ 0)))
  have hφge : N ≤ φ N := hφsm.id_le N
  have h1 : Q (φ N) ≤ Q (φ 0) := hφanti (Nat.zero_le N)
  have h2 : 2 * (φ N : ℝ) ≤ ((φ N : ℝ) + 1) * Q (φ N) := hQge (φ N)
  have h3 : (2 : ℝ) < ((φ N : ℝ) + 1) * (2 - Q (φ 0)) := by
    have := (div_lt_iff₀ hgap).mp hN
    have hle : (N : ℝ) ≤ (φ N : ℝ) := by exact_mod_cast hφge
    nlinarith
  nlinarith

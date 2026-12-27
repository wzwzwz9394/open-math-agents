import OMAReductions.R_oeis_a218797_R1_H2_R2

-- Step oeis-a218797.R1.H2.R2.H2: hypothesis H2 of reduction oeis-a218797.R1.H2.R2
-- Credit: @ebastos

-- Part 1: Pure Nat proof of oeis-a218797.R1.H2.R2.H2 for all n >= 3_000_000

namespace A218797Part1

open Finset
open scoped Classical

private def Q (n d : ℕ) : ℕ := 9 + 2 * (n - 2) ^ 2 + 2 * d ^ 2
private def M (n : ℕ) : ℕ := 9 + 2 * (n - 2) ^ 2

private lemma Q_eq (n d : ℕ) : Q n d = M n + 2 * d ^ 2 := rfl

private lemma Q_inj (n : ℕ) : Function.Injective (Q n) := by
  intro a b hab
  unfold Q at hab
  have hsq : a ^ 2 = b ^ 2 := by omega
  nlinarith

private lemma Q_bounds {n d : ℕ} (hn : 4 ≤ n) (hd : d < n - 4) :
    M n ≤ Q n d ∧ Q n d < 2 * M n := by
  unfold Q M
  constructor
  · omega
  · have : d < n - 2 := by omega
    nlinarith

private lemma M_le_two_sq {n : ℕ} (hn : 10 ≤ n) : M n ≤ 2 * n ^ 2 := by
  unfold M
  have h1 : n - 2 + 2 = n := by omega
  nlinarith

private lemma pow_mod8_eq3 {b k : ℕ} (h : b ^ k % 8 = 3) :
    k % 2 = 1 ∧ b % 8 = 3 := by
  have hodd_b : b % 2 = 1 := by
    by_contra hb
    have hb2 : 2 ∣ b := by omega
    have hk0 : k ≠ 0 := by
      intro hk0; subst hk0; simp at h
    have hdvd : 2 ∣ b ^ k := dvd_pow hb2 hk0
    omega
  have hsq : b ^ 2 % 8 = 1 := by
    rw [pow_two, Nat.mul_mod]
    have hlt : b % 8 < 8 := Nat.mod_lt _ (by decide)
    have hpar : (b % 8) % 2 = 1 := by omega
    generalize hr : b % 8 = r at hlt hpar ⊢
    interval_cases r <;> omega
  have hpow : ∀ m : ℕ, b ^ (2 * m) % 8 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, Nat.mul_mod, ih, hsq]
  have hodd_k : k % 2 = 1 := by
    by_contra hk
    have heven : k = 2 * (k / 2) := by omega
    rw [heven, hpow] at h
    omega
  refine ⟨hodd_k, ?_⟩
  have hk' : k = 2 * (k / 2) + 1 := by omega
  rw [hk', pow_succ, Nat.mul_mod, hpow, one_mul, Nat.mod_mod] at h
  exact h

-- CRT mod 165 = 3 * 5 * 11 for k = 3
private def isValid3 (m u : ℕ) : Bool :=
  decide (∃ d : Fin 3, ((8 * u + 3) ^ 3) % 3 = (m + 2 * d.val ^ 2) % 3)

private def isValid5 (m u : ℕ) : Bool :=
  decide (∃ d : Fin 5, ((8 * u + 3) ^ 3) % 5 = (m + 2 * d.val ^ 2) % 5)

private def isValid11 (m u : ℕ) : Bool :=
  decide (∃ d : Fin 11, ((8 * u + 3) ^ 3) % 11 = (m + 2 * d.val ^ 2) % 11)

private lemma card_valid3 : ∀ m : Fin 3, m.val ≠ 1 →
    ((Finset.range 3).filter (fun u => isValid3 m.val u)).card ≤ 2 := by
  decide

private lemma card_valid5 : ∀ m : Fin 5,
    ((Finset.range 5).filter (fun u => isValid5 m.val u)).card ≤ 3 := by
  decide

private lemma card_valid11 : ∀ m : Fin 11,
    ((Finset.range 11).filter (fun u => isValid11 m.val u)).card ≤ 6 := by
  decide

private lemma M_mod3_ne1 (n : ℕ) : M n % 3 ≠ 1 := by
  unfold M
  have h : (n - 2) % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [pow_two, Nat.add_mod, Nat.mul_mod 2 _ 3, Nat.mul_mod (n - 2) (n - 2) 3]
  generalize hr : (n - 2) % 3 = r at h ⊢
  interval_cases r <;> decide

private lemma valid_of_eq_cube {n u d : ℕ} (heq : M n + 2 * d ^ 2 = (8 * u + 3) ^ 3) :
    isValid3 (M n % 3) (u % 3) = true ∧
    isValid5 (M n % 5) (u % 5) = true ∧
    isValid11 (M n % 11) (u % 11) = true := by
  refine ⟨?_, ?_, ?_⟩
  · unfold isValid3
    rw [decide_eq_true_iff]
    refine ⟨⟨d % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
    dsimp only
    have hmod := congrArg (· % 3) heq.symm
    have h1 : (8 * (u % 3) + 3) ^ 3 % 3 = (8 * u + 3) ^ 3 % 3 := by
      simp only [Nat.pow_mod, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have h2 : (M n % 3 + 2 * (d % 3) ^ 2) % 3 = (M n + 2 * d ^ 2) % 3 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
    omega
  · unfold isValid5
    rw [decide_eq_true_iff]
    refine ⟨⟨d % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
    dsimp only
    have hmod := congrArg (· % 5) heq.symm
    have h1 : (8 * (u % 5) + 3) ^ 3 % 5 = (8 * u + 3) ^ 3 % 5 := by
      simp only [Nat.pow_mod, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have h2 : (M n % 5 + 2 * (d % 5) ^ 2) % 5 = (M n + 2 * d ^ 2) % 5 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
    omega
  · unfold isValid11
    rw [decide_eq_true_iff]
    refine ⟨⟨d % 11, Nat.mod_lt _ (by decide)⟩, ?_⟩
    dsimp only
    have hmod := congrArg (· % 11) heq.symm
    have h1 : (8 * (u % 11) + 3) ^ 3 % 11 = (8 * u + 3) ^ 3 % 11 := by
      simp only [Nat.pow_mod, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have h2 : (M n % 11 + 2 * (d % 11) ^ 2) % 11 = (M n + 2 * d ^ 2) % 11 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
    omega

private lemma block165_card (n a : ℕ) :
    ((Finset.Ico a (a + 165)).filter (fun u => ∃ d, M n + 2 * d ^ 2 = (8 * u + 3) ^ 3)).card ≤ 36 := by
  let A3 := (Finset.range 3).filter (fun r => isValid3 (M n % 3) r)
  let A5 := (Finset.range 5).filter (fun r => isValid5 (M n % 5) r)
  let A11 := (Finset.range 11).filter (fun r => isValid11 (M n % 11) r)
  let S := (Finset.Ico a (a + 165)).filter (fun u => ∃ d, M n + 2 * d ^ 2 = (8 * u + 3) ^ 3)
  have hinj : Set.InjOn (fun u => (u % 3, u % 5, u % 11)) (S : Set ℕ) := by
    intro x hx y hy hxy
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx hy
    simp only [Prod.mk.injEq] at hxy
    omega
  have hmaps : Set.MapsTo (fun u => (u % 3, u % 5, u % 11)) (S : Set ℕ)
      ((A3 ×ˢ (A5 ×ˢ A11) : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) := by
    intro u hu
    simp only [S, Finset.mem_coe, Finset.mem_filter] at hu
    obtain ⟨_, d, hd⟩ := hu
    obtain ⟨h3, h5, h11⟩ := valid_of_eq_cube hd
    simp only [Finset.mem_coe, Finset.mem_product, A3, A5, A11, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt _ (by decide), h3⟩, ⟨Nat.mod_lt _ (by decide), h5⟩, ⟨Nat.mod_lt _ (by decide), h11⟩⟩
  have hcard : S.card ≤ (A3 ×ˢ (A5 ×ˢ A11)).card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Finset.card_product] at hcard
  have hc3 : A3.card ≤ 2 := card_valid3 ⟨M n % 3, Nat.mod_lt _ (by decide)⟩ (M_mod3_ne1 n)
  have hc5 : A5.card ≤ 3 := card_valid5 ⟨M n % 5, Nat.mod_lt _ (by decide)⟩
  have hc11 : A11.card ≤ 6 := card_valid11 ⟨M n % 11, Nat.mod_lt _ (by decide)⟩
  calc S.card ≤ A3.card * (A5.card * A11.card) := hcard
    _ ≤ 2 * (3 * 6) := Nat.mul_le_mul hc3 (Nat.mul_le_mul hc5 hc11)
    _ = 36 := by decide

private lemma blocks165_card (n a K : ℕ) :
    ((Finset.Ico a (a + 165 * K)).filter (fun u => ∃ d, M n + 2 * d ^ 2 = (8 * u + 3) ^ 3)).card ≤
      36 * K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.Ico a (a + 165 * (K + 1)) =
        Finset.Ico a (a + 165 * K) ∪ Finset.Ico (a + 165 * K) (a + 165 * K + 165) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.filter_union]
    calc ((Finset.Ico a (a + 165 * K)).filter _ ∪
            (Finset.Ico (a + 165 * K) (a + 165 * K + 165)).filter _).card
        ≤ ((Finset.Ico a (a + 165 * K)).filter _).card +
          ((Finset.Ico (a + 165 * K) (a + 165 * K + 165)).filter _).card := Finset.card_union_le _ _
      _ ≤ 36 * K + 36 := Nat.add_le_add ih (block165_card n (a + 165 * K))
      _ = 36 * (K + 1) := by ring

-- Least B with m <= B^(max k 1)
private lemma exists_pow_ge (m k : ℕ) : ∃ B : ℕ, m ≤ B ^ max k 1 :=
  ⟨m + 1, by
    calc m ≤ m + 1 := Nat.le_succ m
      _ = (m + 1) ^ 1 := (pow_one _).symm
      _ ≤ (m + 1) ^ max k 1 := Nat.pow_le_pow_right (by omega) (le_max_right k 1)⟩

private noncomputable def ceilRoot (m k : ℕ) : ℕ :=
  Nat.find (exists_pow_ge m k)

private lemma ceilRoot_spec {m k : ℕ} (hk : 1 ≤ k) :
    m ≤ (ceilRoot m k) ^ k ∧ ∀ b < ceilRoot m k, b ^ k < m := by
  have hmax : max k 1 = k := max_eq_left hk
  unfold ceilRoot
  constructor
  · have h := Nat.find_spec (exists_pow_ge m k)
    exact (congrArg (fun e => (Nat.find (exists_pow_ge m k)) ^ e) hmax) ▸ h
  · intro b hb
    have h := Nat.lt_of_not_ge (Nat.find_min (exists_pow_ge m k) hb)
    rwa [hmax] at h

private lemma ceilRoot_pos {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : 1 ≤ ceilRoot m k := by
  by_contra h
  have h0 : ceilRoot m k = 0 := by omega
  have hle := (ceilRoot_spec hk (m := m)).1
  rw [h0, zero_pow (by omega)] at hle
  omega

private lemma ceilRoot_mono_exp {m k₁ k₂ : ℕ} (hm : 1 ≤ m) (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    ceilRoot m k₂ ≤ ceilRoot m k₁ := by
  by_contra hgt
  have hlt : ceilRoot m k₁ < ceilRoot m k₂ := by omega
  have h1 := (ceilRoot_spec (by omega : 1 ≤ k₂) (m := m)).2 _ hlt
  have h2 := (ceilRoot_spec hk₁ (m := m)).1
  have hpos := ceilRoot_pos hm hk₁
  have h3 : (ceilRoot m k₁) ^ k₁ ≤ (ceilRoot m k₁) ^ k₂ := Nat.pow_le_pow_right hpos hle
  omega

private lemma ceilRoot_lt_upper {m k b c : ℕ} (hk : 1 ≤ k)
    (hc : 2 * 100 ^ k ≤ c ^ k) (hb : b ^ k < 2 * m) :
    100 * b < c * ceilRoot m k := by
  have hB := (ceilRoot_spec hk (m := m)).1
  have hpow : (100 * b) ^ k < (c * ceilRoot m k) ^ k := by
    rw [mul_pow, mul_pow]
    calc 100 ^ k * b ^ k < 100 ^ k * (2 * m) := Nat.mul_lt_mul_of_pos_left hb (by positivity)
      _ = 2 * 100 ^ k * m := by ring
      _ ≤ c ^ k * m := Nat.mul_le_mul_right m hc
      _ ≤ c ^ k * (ceilRoot m k) ^ k := Nat.mul_le_mul_left _ hB
  by_contra hge
  have hle : c * ceilRoot m k ≤ 100 * b := by omega
  have := Nat.pow_le_pow_left hle k
  omega

private lemma pow_111_ge {k : ℕ} (hk : 7 ≤ k) : 2 * 100 ^ k ≤ 111 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    calc 2 * (100 ^ k * 100) = (2 * 100 ^ k) * 100 := by ring
      _ ≤ 111 ^ k * 100 := Nat.mul_le_mul_right 100 ih
      _ ≤ 111 ^ k * 111 := Nat.mul_le_mul_left _ (by decide)

-- Count solutions for k = 3 via CRT mod 165
private lemma count_k3_bound {n : ℕ} (hn : 10 ≤ n) :
    ((Finset.range (n - 4)).filter (fun d => ∃ b, b % 8 = 3 ∧ Q n d = b ^ 3)).card ≤
      36 * ((26 * ceilRoot (M n) 3) / 132000 + 1) := by
  set B3 := ceilRoot (M n) 3
  let S := (Finset.range (n - 4)).filter (fun d => ∃ b, b % 8 = 3 ∧ Q n d = b ^ 3)
  let uLo := (B3 + 4) / 8
  let K := (26 * B3) / 132000 + 1
  let U := (Finset.Ico uLo (uLo + 165 * K)).filter (fun u => ∃ d, M n + 2 * d ^ 2 = (8 * u + 3) ^ 3)
  have hcard : S.card ≤ U.card := by
    have hex : ∀ d ∈ S, ∃ u ∈ U, M n + 2 * d ^ 2 = (8 * u + 3) ^ 3 := by
      intro d hd
      simp only [S, Finset.mem_filter, Finset.mem_range] at hd
      obtain ⟨hdlt, b, hb8, hq⟩ := hd
      have hqb := Q_bounds (by omega) hdlt
      have hb_ge : B3 ≤ b := by
        by_contra hlt
        have := (ceilRoot_spec (by decide : 1 ≤ 3) (m := M n)).2 b (by omega)
        omega
      have hb_lt : 100 * b < 126 * B3 :=
        ceilRoot_lt_upper (by decide : 1 ≤ 3) (by decide : 2 * 100 ^ 3 ≤ 126 ^ 3) (by omega)
      refine ⟨b / 8, ?_, ?_⟩
      · simp only [U, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, d, ?_⟩
        rw [← Q_eq, hq]; congr 1; omega
      · rw [← Q_eq, hq]; congr 1; omega
    choose f hfU hfeq using hex
    have hinj : Set.InjOn (fun d => if h : d ∈ S then f d h else 0) (S : Set ℕ) := by
      intro d1 hd1 d2 hd2 hEq
      simp only [Finset.mem_coe] at hd1 hd2
      simp only [dif_pos hd1, dif_pos hd2] at hEq
      have h1 := hfeq d1 hd1
      have h2 := hfeq d2 hd2
      rw [hEq] at h1
      exact Q_inj n (by rw [Q_eq, Q_eq, h1, h2])
    have hmaps : Set.MapsTo (fun d => if h : d ∈ S then f d h else 0) (S : Set ℕ) (U : Set ℕ) := by
      intro d hd
      simp only [Finset.mem_coe] at hd ⊢
      simp only [dif_pos hd]
      exact hfU d hd
    exact Finset.card_le_card_of_injOn _ hmaps hinj
  exact hcard.trans (blocks165_card n uLo K)

-- Generic fixed-exponent count bound for any k >= 1 with 2 * 100^k <= (100 + delta)^k
private lemma count_fixed_k_bound {n k delta : ℕ} (hn : 10 ≤ n) (hk : 1 ≤ k)
    (hc : 2 * 100 ^ k ≤ (100 + delta) ^ k) :
    ((Finset.range (n - 4)).filter (fun d => ∃ b, b % 8 = 3 ∧ Q n d = b ^ k)).card ≤
      (delta * ceilRoot (M n) k) / 800 + 1 := by
  set Bk := ceilRoot (M n) k
  let S := (Finset.range (n - 4)).filter (fun d => ∃ b, b % 8 = 3 ∧ Q n d = b ^ k)
  let uLo := (Bk + 4) / 8
  let len := (delta * Bk) / 800 + 1
  let U := Finset.Ico uLo (uLo + len)
  have hex : ∀ d ∈ S, ∃ u ∈ U, M n + 2 * d ^ 2 = (8 * u + 3) ^ k := by
    intro d hd
    simp only [S, Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hdlt, b, hb8, hq⟩ := hd
    have hqb := Q_bounds (by omega) hdlt
    have hb_ge : Bk ≤ b := by
      by_contra hlt
      have := (ceilRoot_spec hk (m := M n)).2 b (by omega)
      omega
    have hb_lt : 100 * b < (100 + delta) * Bk :=
      ceilRoot_lt_upper hk hc (by omega)
    have hb_lt' : 100 * b < 100 * Bk + delta * Bk := by linarith
    refine ⟨b / 8, ?_, ?_⟩
    · simp only [U, Finset.mem_Ico]
      constructor <;> omega
    · rw [← Q_eq, hq]; congr 1; omega
  choose f hfU hfeq using hex
  have hinj : Set.InjOn (fun d => if h : d ∈ S then f d h else 0) (S : Set ℕ) := by
    intro d1 hd1 d2 hd2 hEq
    simp only [Finset.mem_coe] at hd1 hd2
    simp only [dif_pos hd1, dif_pos hd2] at hEq
    have h1 := hfeq d1 hd1
    have h2 := hfeq d2 hd2
    rw [hEq] at h1
    exact Q_inj n (by rw [Q_eq, Q_eq, h1, h2])
  have hmaps : Set.MapsTo (fun d => if h : d ∈ S then f d h else 0) (S : Set ℕ) (U : Set ℕ) := by
    intro d hd
    simp only [Finset.mem_coe] at hd ⊢
    simp only [dif_pos hd]
    exact hfU d hd
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa [U, len] using hcard

-- Count solutions for all odd k >= 7
private lemma count_ge7_bound {n : ℕ} (hn : 100 ≤ n) :
    ((Finset.range (n - 4)).filter (fun d =>
      ∃ b k, b % 8 = 3 ∧ 7 ≤ k ∧ k % 2 = 1 ∧ Q n d = b ^ k)).card ≤
      (Nat.log 3 (n / 23) + 1) * ((11 * ceilRoot (M n) 7) / 800 + 1) := by
  let J := Nat.log 3 (n / 23) + 1
  let S := (Finset.range (n - 4)).filter (fun d =>
    ∃ b k, b % 8 = 3 ∧ 7 ≤ k ∧ k % 2 = 1 ∧ Q n d = b ^ k)
  let F (j : ℕ) := (Finset.range (n - 4)).filter (fun d =>
    ∃ b, b % 8 = 3 ∧ Q n d = b ^ (7 + 2 * j))
  have hsub : S ⊆ (Finset.range J).biUnion F := by
    intro d hd
    simp only [S, Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hdlt, b, k, hb8, hk7, hkodd, hq⟩ := hd
    have hqb := Q_bounds (by omega) hdlt
    have hM := M_le_two_sq (by omega : 10 ≤ n)
    have hb3 : 3 ≤ b := by omega
    let j := (k - 7) / 2
    have hkj : k = 7 + 2 * j := by omega
    have hpow : 3 ^ (7 + 2 * j) < 4 * n ^ 2 := by
      calc 3 ^ (7 + 2 * j) ≤ b ^ (7 + 2 * j) := Nat.pow_le_pow_left hb3 _
        _ = b ^ k := by rw [hkj]
        _ = Q n d := hq.symm
        _ < 2 * M n := hqb.2
        _ ≤ 4 * n ^ 2 := by omega
    have hj_bound : 23 * 3 ^ j < n := by
      have h1 : 4 * (23 * 3 ^ j) ^ 2 < 4 * n ^ 2 := by
        have heq1 : 4 * (23 * 3 ^ j) ^ 2 = 2116 * 9 ^ j := by
          have : (3 ^ j) ^ 2 = 9 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          nlinarith
        have heq2 : 3 ^ (7 + 2 * j) = 2187 * 9 ^ j := by
          rw [pow_add, pow_mul]; norm_num
        have h9pos : 1 ≤ 9 ^ j := Nat.one_le_pow j 9 (by decide)
        omega
      have h2 : (23 * 3 ^ j) ^ 2 < n ^ 2 := by omega
      nlinarith
    have hj_le : 3 ^ j ≤ n / 23 := by omega
    have hj_lt : j < J := by
      have hlog := Nat.le_log_of_pow_le (by decide : 1 < 3) hj_le
      omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    simp only [F, Finset.mem_filter, Finset.mem_range]
    exact ⟨hdlt, b, hb8, by rwa [← hkj]⟩
  calc S.card ≤ ((Finset.range J).biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range J, (F j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range J, ((11 * ceilRoot (M n) 7) / 800 + 1) := by
        apply Finset.sum_le_sum
        intro j _
        have h1 := count_fixed_k_bound (n := n) (k := 7 + 2 * j) (delta := 11)
          (by omega) (by omega) (pow_111_ge (by omega))
        have h2 : ceilRoot (M n) (7 + 2 * j) ≤ ceilRoot (M n) 7 :=
          ceilRoot_mono_exp (by unfold M; omega) (by decide) (by omega)
        have h3 : (11 * ceilRoot (M n) (7 + 2 * j)) / 800 ≤ (11 * ceilRoot (M n) 7) / 800 :=
          Nat.div_le_div_right (Nat.mul_le_mul_left 11 h2)
        exact h1.trans (Nat.add_le_add_right h3 1)
    _ = J * ((11 * ceilRoot (M n) 7) / 800 + 1) := by simp

private lemma pow3_ge_four_pow6 {m : ℕ} (hm : 12 ≤ m) : 4 * m ^ 6 ≤ 23 * 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (m + 1) ^ 6 ≤ 3 * m ^ 6 := by
      have h1 : 12 * (m + 1) ≤ 13 * m := by omega
      have h2 : (12 * (m + 1)) ^ 6 ≤ (13 * m) ^ 6 := Nat.pow_le_pow_left h1 6
      rw [mul_pow, mul_pow] at h2
      have h3 : 13 ^ 6 ≤ 3 * 12 ^ 6 := by decide
      have h4 : 12 ^ 6 * (m + 1) ^ 6 ≤ 3 * 12 ^ 6 * m ^ 6 :=
        h2.trans (Nat.mul_le_mul_right _ h3)
      have h5 : 0 < 12 ^ 6 := by decide
      nlinarith
    rw [pow_succ 3 m]
    nlinarith

-- Clean standalone sub-budgets for large_n_bound (fast, zero context bloat!)
private lemma nt_relation {n : ℕ} (hn : 3000000 ≤ n) :
    let t := (n * n.sqrt).sqrt
    72080 ≤ t ∧ 500 * n ^ 3 ≤ 501 * t ^ 4 := by
  set s := n.sqrt
  set t := (n * s).sqrt
  have hs_ge : 1732 ≤ s := by rw [Nat.le_sqrt]; nlinarith
  have ht_ge : 72080 ≤ t := by
    rw [Nat.le_sqrt]
    have h1 : 3000000 * 1732 ≤ n * s := Nat.mul_le_mul hn hs_ge
    omega
  refine ⟨ht_ge, ?_⟩
  have hns_lt : n < (s + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt n
  have hnt_lt : n * s < (t + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt (n * s)
  have hs1 : 1732 * (s + 1) ≤ 1733 * s := by omega
  have hs2 : 1732 ^ 2 * n ≤ 1733 ^ 2 * s ^ 2 := by
    have hsq : (1732 * (s + 1)) ^ 2 ≤ (1733 * s) ^ 2 := Nat.pow_le_pow_left hs1 2
    rw [mul_pow, mul_pow] at hsq
    nlinarith
  have hs3 : 1732 ^ 2 * n ^ 3 ≤ 1733 ^ 2 * (n * s) ^ 2 := by
    have := Nat.mul_le_mul_left (n ^ 2) hs2
    have heq1 : n ^ 2 * (1732 ^ 2 * n) = 1732 ^ 2 * n ^ 3 := by ring
    have heq2 : n ^ 2 * (1733 ^ 2 * s ^ 2) = 1733 ^ 2 * (n * s) ^ 2 := by ring
    linarith
  have ht1 : (n * s) ^ 2 ≤ (t + 1) ^ 4 := by
    have := Nat.pow_le_pow_left hnt_lt.le 2
    simpa [← pow_mul] using this
  have ht2 : 72080 * (t + 1) ≤ 72081 * t := by omega
  have ht3 : 72080 ^ 4 * (t + 1) ^ 4 ≤ 72081 ^ 4 * t ^ 4 := by
    have := Nat.pow_le_pow_left ht2 4; simpa [mul_pow] using this
  have hcomb : 1732 ^ 2 * 72080 ^ 4 * n ^ 3 ≤ 1733 ^ 2 * 72081 ^ 4 * t ^ 4 := by
    calc 1732 ^ 2 * 72080 ^ 4 * n ^ 3
        = 72080 ^ 4 * (1732 ^ 2 * n ^ 3) := by ring
      _ ≤ 72080 ^ 4 * (1733 ^ 2 * (n * s) ^ 2) := Nat.mul_le_mul_left _ hs3
      _ ≤ 72080 ^ 4 * (1733 ^ 2 * (t + 1) ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht1)
      _ = 1733 ^ 2 * (72080 ^ 4 * (t + 1) ^ 4) := by ring
      _ ≤ 1733 ^ 2 * (72081 ^ 4 * t ^ 4) := Nat.mul_le_mul_left _ ht3
      _ = 1733 ^ 2 * 72081 ^ 4 * t ^ 4 := by ring
  have hconst : 500 * (1733 ^ 2 * 72081 ^ 4) ≤ 501 * (1732 ^ 2 * 72080 ^ 4) := by decide
  have hmul := Nat.mul_le_mul_left 500 hcomb
  have hmul2 := Nat.mul_le_mul_right (t ^ 4) hconst
  have hpos : 0 < 1732 ^ 2 * 72080 ^ 4 := by decide
  nlinarith

private lemma budget3_lemma {n t : ℕ} (hn : 3000000 ≤ n) (ht_ge : 72080 ≤ t)
    (hn6 : 500 ^ 2 * n ^ 6 ≤ 501 ^ 2 * t ^ 8) :
    25600 * (36 * ((26 * ceilRoot (M n) 3) / 132000 + 1)) ≤ 82 * t := by
  set B3 := ceilRoot (M n) 3
  have hM_le : M n ≤ 2 * n ^ 2 := M_le_two_sq (by omega)
  have hM_ge : 2 * 2999998 ^ 2 ≤ M n := by
    unfold M
    have : 2999998 ≤ n - 2 := by omega
    nlinarith
  have hB3_ge : 2620 ≤ B3 := by
    by_contra hlt
    have h1 : M n ≤ B3 ^ 3 := (ceilRoot_spec (by decide : 1 ≤ 3) (m := M n)).1
    have h2 : B3 ^ 3 ≤ 2619 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : 2619 ^ 3 < 2 * 2999998 ^ 2 := by decide
    omega
  have hB3_cube : 1000 * B3 ^ 3 ≤ 2003 * n ^ 2 := by
    have hprev : (B3 - 1) ^ 3 < M n := (ceilRoot_spec (by decide : 1 ≤ 3) (m := M n)).2 (B3 - 1) (by omega)
    have h1 : 2619 * B3 ≤ 2620 * (B3 - 1) := by omega
    have h2 : 2619 ^ 3 * B3 ^ 3 ≤ 2620 ^ 3 * (2 * n ^ 2) := by
      have := Nat.pow_le_pow_left h1 3
      rw [mul_pow, mul_pow] at this
      exact this.trans (Nat.mul_le_mul_left _ (by omega))
    have hconst : 1000 * (2620 ^ 3 * 2) ≤ 2003 * 2619 ^ 3 := by decide
    have hpos : 0 < 2619 ^ 3 := by decide
    nlinarith
  have hB3_9 : B3 ^ 9 ≤ 9 * t ^ 8 := by
    have h1 : 1000 ^ 3 * B3 ^ 9 ≤ 2003 ^ 3 * n ^ 6 := by
      have h := Nat.pow_le_pow_left hB3_cube 3
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h
      exact h
    have h3 : 500 ^ 2 * 1000 ^ 3 * B3 ^ 9 ≤ 2003 ^ 3 * 501 ^ 2 * t ^ 8 := by
      calc 500 ^ 2 * 1000 ^ 3 * B3 ^ 9
          = 500 ^ 2 * (1000 ^ 3 * B3 ^ 9) := by ring
        _ ≤ 500 ^ 2 * (2003 ^ 3 * n ^ 6) := Nat.mul_le_mul_left _ h1
        _ = 2003 ^ 3 * (500 ^ 2 * n ^ 6) := by ring
        _ ≤ 2003 ^ 3 * (501 ^ 2 * t ^ 8) := Nat.mul_le_mul_left _ hn6
        _ = 2003 ^ 3 * 501 ^ 2 * t ^ 8 := by ring
    have hconst : 2003 ^ 3 * 501 ^ 2 ≤ 9 * (500 ^ 2 * 1000 ^ 3) := by decide
    exact Nat.le_of_mul_le_mul_left
      (h3.trans (Nat.mul_le_mul_right _ hconst |>.trans_eq (by ring))) (by decide : 0 < 500 ^ 2 * 1000 ^ 3)
  have h91B3 : 91 * B3 ≤ 34 * t := by
    by_contra hgt
    have h1 : 34 * t < 91 * B3 := by omega
    have h2 : (34 * t) ^ 9 < (91 * B3) ^ 9 := Nat.pow_lt_pow_left h1 (by decide)
    rw [mul_pow, mul_pow] at h2
    have h3 : 91 ^ 9 * B3 ^ 9 ≤ 91 ^ 9 * (9 * t ^ 8) := Nat.mul_le_mul_left _ hB3_9
    have hconst : 91 ^ 9 * 9 ≤ 34 ^ 9 * 72080 := by decide
    have h4 : 91 ^ 9 * (9 * t ^ 8) ≤ 34 ^ 9 * t ^ 9 := by
      calc 91 ^ 9 * (9 * t ^ 8) = (91 ^ 9 * 9) * t ^ 8 := by ring
        _ ≤ 34 ^ 9 * 72080 * t ^ 8 := Nat.mul_le_mul_right _ hconst
        _ ≤ 34 ^ 9 * t * t ^ 8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht_ge)
        _ = 34 ^ 9 * t ^ 9 := by ring
    omega
  have hdiv : 132000 * ((26 * B3) / 132000) ≤ 26 * B3 := Nat.mul_div_le _ _
  omega

private lemma budget5_lemma {n t : ℕ} (hn : 3000000 ≤ n) (ht_ge : 72080 ≤ t)
    (hn6 : 500 ^ 2 * n ^ 6 ≤ 501 ^ 2 * t ^ 8) :
    25600 * ((15 * ceilRoot (M n) 5) / 800 + 1) ≤ 5 * t := by
  set B5 := ceilRoot (M n) 5
  have hM_le : M n ≤ 2 * n ^ 2 := M_le_two_sq (by omega)
  have hM_ge : 2 * 2999998 ^ 2 ≤ M n := by
    unfold M
    have : 2999998 ≤ n - 2 := by omega
    nlinarith
  have hB5_ge : 440 ≤ B5 := by
    by_contra hlt
    have h1 : M n ≤ B5 ^ 5 := (ceilRoot_spec (by decide : 1 ≤ 5) (m := M n)).1
    have h2 : B5 ^ 5 ≤ 439 ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h3 : 439 ^ 5 < 2 * 2999998 ^ 2 := by decide
    omega
  have hB5_pow5 : B5 ^ 5 ≤ 3 * n ^ 2 := by
    have hprev : (B5 - 1) ^ 5 < M n := (ceilRoot_spec (by decide : 1 ≤ 5) (m := M n)).2 (B5 - 1) (by omega)
    have h1 : 439 * B5 ≤ 440 * (B5 - 1) := by omega
    have h2 : 439 ^ 5 * B5 ^ 5 ≤ 440 ^ 5 * (2 * n ^ 2) := by
      have := Nat.pow_le_pow_left h1 5
      rw [mul_pow, mul_pow] at this
      exact this.trans (Nat.mul_le_mul_left _ (by omega))
    have hconst : 440 ^ 5 * 2 ≤ 3 * 439 ^ 5 := by decide
    exact Nat.le_of_mul_le_mul_left
      (h2.trans (by calc 440 ^ 5 * (2 * n ^ 2) = (440 ^ 5 * 2) * n ^ 2 := by ring
        _ ≤ (3 * 439 ^ 5) * n ^ 2 := Nat.mul_le_mul_right _ hconst
        _ = 439 ^ 5 * (3 * n ^ 2) := by ring)) (by decide : 0 < 439 ^ 5)
  have hB5_15 : B5 ^ 15 ≤ 28 * t ^ 8 := by
    have h1 : B5 ^ 15 ≤ 27 * n ^ 6 := by
      have h := Nat.pow_le_pow_left hB5_pow5 3
      rw [← pow_mul, mul_pow, ← pow_mul] at h
      exact h
    have h3 : 500 ^ 2 * B5 ^ 15 ≤ 27 * 501 ^ 2 * t ^ 8 := by
      calc 500 ^ 2 * B5 ^ 15 ≤ 500 ^ 2 * (27 * n ^ 6) := Nat.mul_le_mul_left _ h1
        _ = 27 * (500 ^ 2 * n ^ 6) := by ring
        _ ≤ 27 * (501 ^ 2 * t ^ 8) := Nat.mul_le_mul_left _ hn6
        _ = 27 * 501 ^ 2 * t ^ 8 := by ring
    have hconst : 27 * 501 ^ 2 ≤ 28 * 500 ^ 2 := by decide
    exact Nat.le_of_mul_le_mul_left
      (h3.trans (Nat.mul_le_mul_right _ hconst |>.trans_eq (by ring))) (by decide : 0 < 500 ^ 2)
  have h1030B5 : 1030 * B5 ≤ 9 * t := by
    by_contra hgt
    have h1 : 9 * t < 1030 * B5 := by omega
    have h2 : (9 * t) ^ 15 < (1030 * B5) ^ 15 := Nat.pow_lt_pow_left h1 (by decide)
    rw [mul_pow, mul_pow] at h2
    have h3 : 1030 ^ 15 * B5 ^ 15 ≤ 1030 ^ 15 * (28 * t ^ 8) := Nat.mul_le_mul_left _ hB5_15
    have hconst : 1030 ^ 15 * 28 ≤ 9 ^ 15 * 72080 ^ 7 := by decide
    have ht7 : 72080 ^ 7 ≤ t ^ 7 := Nat.pow_le_pow_left ht_ge 7
    have h4 : 1030 ^ 15 * (28 * t ^ 8) ≤ 9 ^ 15 * t ^ 15 := by
      calc 1030 ^ 15 * (28 * t ^ 8) = (1030 ^ 15 * 28) * t ^ 8 := by ring
        _ ≤ 9 ^ 15 * 72080 ^ 7 * t ^ 8 := Nat.mul_le_mul_right _ hconst
        _ ≤ 9 ^ 15 * t ^ 7 * t ^ 8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht7)
        _ = 9 ^ 15 * t ^ 15 := by ring
    omega
  have hdiv : 800 * ((15 * B5) / 800) ≤ 15 * B5 := Nat.mul_div_le _ _
  omega

private lemma budget7_lemma {n t : ℕ} (hn : 3000000 ≤ n) (ht_eq : t = (n * n.sqrt).sqrt)
    (ht_ge : 72080 ≤ t) (hnt : 500 * n ^ 3 ≤ 501 * t ^ 4)
    (hn6 : 500 ^ 2 * n ^ 6 ≤ 501 ^ 2 * t ^ 8) :
    25600 * ((Nat.log 3 (n / 23) + 1) * ((11 * ceilRoot (M n) 7) / 800 + 1)) ≤ 13 * t := by
  set B7 := ceilRoot (M n) 7
  set J := Nat.log 3 (n / 23) + 1
  have hM_le : M n ≤ 2 * n ^ 2 := M_le_two_sq (by omega)
  have hM_ge : 2 * 2999998 ^ 2 ≤ M n := by
    unfold M
    have : 2999998 ≤ n - 2 := by omega
    nlinarith
  have hB7_ge : 79 ≤ B7 := by
    by_contra hlt
    have h1 : M n ≤ B7 ^ 7 := (ceilRoot_spec (by decide : 1 ≤ 7) (m := M n)).1
    have h2 : B7 ^ 7 ≤ 78 ^ 7 := Nat.pow_le_pow_left (by omega) 7
    have h3 : 78 ^ 7 < 2 * 2999998 ^ 2 := by decide
    omega
  have hB7_pow7 : B7 ^ 7 ≤ 3 * n ^ 2 := by
    have hprev : (B7 - 1) ^ 7 < M n := (ceilRoot_spec (by decide : 1 ≤ 7) (m := M n)).2 (B7 - 1) (by omega)
    have h1 : 78 * B7 ≤ 79 * (B7 - 1) := by omega
    have h2 : 78 ^ 7 * B7 ^ 7 ≤ 79 ^ 7 * (2 * n ^ 2) := by
      have := Nat.pow_le_pow_left h1 7
      rw [mul_pow, mul_pow] at this
      exact this.trans (Nat.mul_le_mul_left _ (by omega))
    have hconst : 79 ^ 7 * 2 ≤ 3 * 78 ^ 7 := by decide
    exact Nat.le_of_mul_le_mul_left
      (h2.trans (by calc 79 ^ 7 * (2 * n ^ 2) = (79 ^ 7 * 2) * n ^ 2 := by ring
        _ ≤ (3 * 78 ^ 7) * n ^ 2 := Nat.mul_le_mul_right _ hconst
        _ = 78 ^ 7 * (3 * n ^ 2) := by ring)) (by decide : 0 < 78 ^ 7)
  have hB7_21 : B7 ^ 21 ≤ 28 * t ^ 8 := by
    have h1 : B7 ^ 21 ≤ 27 * n ^ 6 := by
      have h := Nat.pow_le_pow_left hB7_pow7 3
      rw [← pow_mul, mul_pow, ← pow_mul] at h
      exact h
    have h3 : 500 ^ 2 * B7 ^ 21 ≤ 27 * 501 ^ 2 * t ^ 8 := by
      calc 500 ^ 2 * B7 ^ 21 ≤ 500 ^ 2 * (27 * n ^ 6) := Nat.mul_le_mul_left _ h1
        _ = 27 * (500 ^ 2 * n ^ 6) := by ring
        _ ≤ 27 * (501 ^ 2 * t ^ 8) := Nat.mul_le_mul_left _ hn6
        _ = 27 * 501 ^ 2 * t ^ 8 := by ring
    have hconst : 27 * 501 ^ 2 ≤ 28 * 500 ^ 2 := by decide
    exact Nat.le_of_mul_le_mul_left
      (h3.trans (Nat.mul_le_mul_right _ hconst |>.trans_eq (by ring))) (by decide : 0 < 500 ^ 2)
  have hdiv : 800 * ((11 * B7) / 800) ≤ 11 * B7 := Nat.mul_div_le _ _
  have hstep : 25600 * ((11 * B7) / 800 + 1) ≤ 352 * B7 + 25600 := by omega
  have hmul7 : 25600 * (J * ((11 * B7) / 800 + 1)) ≤ J * (352 * B7 + 25600) := by
    calc 25600 * (J * ((11 * B7) / 800 + 1)) = J * (25600 * ((11 * B7) / 800 + 1)) := by ring
      _ ≤ J * (352 * B7 + 25600) := Nat.mul_le_mul_left _ hstep
  refine hmul7.trans ?_
  by_cases hJ : J ≤ 12
  · have h528B7 : 528 * B7 ≤ t := by
      by_contra hgt
      have h1 : t < 528 * B7 := by omega
      have h2 : t ^ 21 < (528 * B7) ^ 21 := Nat.pow_lt_pow_left h1 (by decide)
      rw [mul_pow] at h2
      have h3 : 528 ^ 21 * B7 ^ 21 ≤ 528 ^ 21 * (28 * t ^ 8) := Nat.mul_le_mul_left _ hB7_21
      have hconst : 528 ^ 21 * 28 ≤ 72080 ^ 13 := by decide
      have ht13 : 72080 ^ 13 ≤ t ^ 13 := Nat.pow_le_pow_left ht_ge 13
      have h4 : 528 ^ 21 * (28 * t ^ 8) ≤ t ^ 21 := by
        calc 528 ^ 21 * (28 * t ^ 8) = (528 ^ 21 * 28) * t ^ 8 := by ring
          _ ≤ 72080 ^ 13 * t ^ 8 := Nat.mul_le_mul_right _ hconst
          _ ≤ t ^ 13 * t ^ 8 := Nat.mul_le_mul_right _ ht13
          _ = t ^ 21 := by ring
      exact absurd h2 (not_lt_of_ge (h3.trans h4))
    have h1 : J * (352 * B7 + 25600) ≤ 12 * (352 * B7 + 25600) := Nat.mul_le_mul_right _ hJ
    linarith [h1, h528B7, ht_ge]
  · have hpow_le : 3 ^ (J - 1) ≤ n / 23 := by
      have : J - 1 = Nat.log 3 (n / 23) := by omega
      rw [this]; exact Nat.pow_log_le_self 3 (by omega)
    have hn_ge13 : 23 * 3 ^ (J - 1) ≤ n := by omega
    have hJ_pow6 : 2 * J ^ 6 ≤ n := by
      have h1 := pow3_ge_four_pow6 (by omega : 12 ≤ J - 1)
      have h2 : 12 * J ≤ 13 * (J - 1) := by omega
      have h3 : 12 ^ 6 * J ^ 6 ≤ 13 ^ 6 * (J - 1) ^ 6 := by
        have := Nat.pow_le_pow_left h2 6; simpa [mul_pow] using this
      have h4 : 2 * 13 ^ 6 ≤ 4 * 12 ^ 6 := by decide
      have h5 : 12 ^ 6 * (2 * J ^ 6) ≤ 12 ^ 6 * (4 * (J - 1) ^ 6) := by
        calc 12 ^ 6 * (2 * J ^ 6) = 2 * (12 ^ 6 * J ^ 6) := by ring
          _ ≤ 2 * (13 ^ 6 * (J - 1) ^ 6) := Nat.mul_le_mul_left 2 h3
          _ = (2 * 13 ^ 6) * (J - 1) ^ 6 := by ring
          _ ≤ (4 * 12 ^ 6) * (J - 1) ^ 6 := Nat.mul_le_mul_right _ h4
          _ = 12 ^ 6 * (4 * (J - 1) ^ 6) := by ring
      have h6 : 2 * J ^ 6 ≤ 4 * (J - 1) ^ 6 := Nat.le_of_mul_le_mul_left h5 (by decide)
      omega
    have ht_ge13 : 206717 ≤ t := by
      have hn12 : 12223143 ≤ n := by
        have : 23 * 3 ^ 12 ≤ 23 * 3 ^ (J - 1) :=
          Nat.mul_le_mul_left 23 (Nat.pow_le_pow_right (by decide) (by omega))
        have hval : 23 * 3 ^ 12 = 12223143 := by decide
        omega
      have hs12 : 3496 ≤ n.sqrt := by rw [Nat.le_sqrt]; nlinarith
      rw [ht_eq, Nat.le_sqrt]
      have := Nat.mul_le_mul hn12 hs12
      omega
    have h5120J : 5120 * J ≤ t := by
      have hJ18 : 7 * J ^ 18 ≤ t ^ 4 := by
        have h1 : 8 * J ^ 18 ≤ n ^ 3 := by
          have h := Nat.pow_le_pow_left hJ_pow6 3
          rw [mul_pow, ← pow_mul] at h; exact h
        have h2 : 500 * (8 * J ^ 18) ≤ 501 * t ^ 4 :=
          (Nat.mul_le_mul_left 500 h1).trans hnt
        omega
      by_contra hgt
      have h1 : t < 5120 * J := by omega
      have h2 : t ^ 18 < (5120 * J) ^ 18 := Nat.pow_lt_pow_left h1 (by decide)
      rw [mul_pow] at h2
      have h3 : 7 * t ^ 18 < 5120 ^ 18 * (7 * J ^ 18) := by
        have := Nat.mul_lt_mul_of_pos_left h2 (by decide : 0 < 7)
        linarith
      have h4 : 7 * t ^ 18 < 5120 ^ 18 * t ^ 4 := lt_of_lt_of_le h3 (Nat.mul_le_mul_left _ hJ18)
      have hconst : 5120 ^ 18 ≤ 7 * 206717 ^ 14 := by decide
      have ht14 : 206717 ^ 14 ≤ t ^ 14 := Nat.pow_le_pow_left ht_ge13 14
      have h5 : 5120 ^ 18 * t ^ 4 ≤ 7 * t ^ 18 := by
        calc 5120 ^ 18 * t ^ 4 ≤ 7 * 206717 ^ 14 * t ^ 4 := Nat.mul_le_mul_right _ hconst
          _ ≤ 7 * t ^ 14 * t ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 ht14)
          _ = 7 * t ^ 18 := by ring
      omega
    have h44JB7 : 44 * (J * B7) ≤ t := by
      have hJB42 : (J * B7) ^ 42 ≤ 729 * n ^ 19 := by
        have hJ6 : J ^ 6 ≤ n := by omega
        have h1 : J ^ 42 ≤ n ^ 7 := by
          have h := Nat.pow_le_pow_left hJ6 7; rw [← pow_mul] at h; exact h
        have h2 : B7 ^ 42 ≤ 729 * n ^ 12 := by
          have h := Nat.pow_le_pow_left hB7_pow7 6
          rw [← pow_mul, mul_pow, ← pow_mul] at h; exact h
        calc (J * B7) ^ 42 = J ^ 42 * B7 ^ 42 := mul_pow _ _ _
          _ ≤ n ^ 7 * (729 * n ^ 12) := Nat.mul_le_mul h1 h2
          _ = 729 * n ^ 19 := by ring
      have hJB126 : (J * B7) ^ 126 ≤ 10 ^ 9 * t ^ 76 := by
        have h1 : (J * B7) ^ 126 ≤ 729 ^ 3 * n ^ 57 := by
          calc (J * B7) ^ 126 = ((J * B7) ^ 42) ^ 3 := by ring
            _ ≤ (729 * n ^ 19) ^ 3 := Nat.pow_le_pow_left hJB42 3
            _ = 729 ^ 3 * n ^ 57 := by ring
        have hn57 : 500 ^ 19 * n ^ 57 ≤ 501 ^ 19 * t ^ 76 := by
          have := Nat.pow_le_pow_left hnt 19; simpa [mul_pow, ← pow_mul] using this
        have h2 : 500 ^ 19 * (J * B7) ^ 126 ≤ 729 ^ 3 * 501 ^ 19 * t ^ 76 := by
          calc 500 ^ 19 * (J * B7) ^ 126
              ≤ 500 ^ 19 * (729 ^ 3 * n ^ 57) := Nat.mul_le_mul_left _ h1
            _ = 729 ^ 3 * (500 ^ 19 * n ^ 57) := by ring
            _ ≤ 729 ^ 3 * (501 ^ 19 * t ^ 76) := Nat.mul_le_mul_left _ hn57
            _ = 729 ^ 3 * 501 ^ 19 * t ^ 76 := by ring
        have hconst : 729 ^ 3 * 501 ^ 19 ≤ 10 ^ 9 * 500 ^ 19 := by decide
        exact Nat.le_of_mul_le_mul_left
          (h2.trans (Nat.mul_le_mul_right _ hconst |>.trans_eq (by ring))) (by positivity)
      by_contra hgt
      have h1 : t < 44 * (J * B7) := by omega
      have h2 : t ^ 126 < (44 * (J * B7)) ^ 126 := Nat.pow_lt_pow_left h1 (by decide)
      rw [mul_pow] at h2
      have h3 : t ^ 126 < 44 ^ 126 * (10 ^ 9 * t ^ 76) :=
        lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ hJB126)
      have hconst : 44 ^ 126 * 10 ^ 9 ≤ 206717 ^ 50 := by decide
      have ht50 : 206717 ^ 50 ≤ t ^ 50 := Nat.pow_le_pow_left ht_ge13 50
      have h4 : 44 ^ 126 * (10 ^ 9 * t ^ 76) ≤ t ^ 126 := by
        calc 44 ^ 126 * (10 ^ 9 * t ^ 76) = (44 ^ 126 * 10 ^ 9) * t ^ 76 := by ring
          _ ≤ 206717 ^ 50 * t ^ 76 := Nat.mul_le_mul_right _ hconst
          _ ≤ t ^ 50 * t ^ 76 := Nat.mul_le_mul_right _ ht50
          _ = t ^ 126 := by ring
      exact absurd h3 (not_lt_of_ge h4)
    have hfinal7 : J * (352 * B7 + 25600) = 8 * (44 * (J * B7)) + 5 * (5120 * J) := by ring
    linarith [hfinal7, h44JB7, h5120J]

-- Main Part 1 theorem for all n >= 3_000_000
private theorem large_n_bound (n : ℕ) (hn : 3000000 ≤ n) :
    ((Finset.range (n - 4)).filter (fun d =>
      Q n d % 8 = 3 ∧ ∃ b k : ℕ, 2 ≤ b ∧ 3 ≤ k ∧ Q n d = b ^ k)).card ≤
      Nat.sqrt (n * n.sqrt) / 256 := by
  set t := (n * n.sqrt).sqrt
  obtain ⟨ht_ge, hnt⟩ := nt_relation hn
  have hn6 : 500 ^ 2 * n ^ 6 ≤ 501 ^ 2 * t ^ 8 := by
    have := Nat.pow_le_pow_left hnt 2
    simpa [mul_pow, ← pow_mul] using this
  let S := (Finset.range (n - 4)).filter (fun d =>
    Q n d % 8 = 3 ∧ ∃ b k : ℕ, 2 ≤ b ∧ 3 ≤ k ∧ Q n d = b ^ k)
  let S3 := (Finset.range (n - 4)).filter (fun d => ∃ b, b % 8 = 3 ∧ Q n d = b ^ 3)
  let S5 := (Finset.range (n - 4)).filter (fun d => ∃ b, b % 8 = 3 ∧ Q n d = b ^ 5)
  let S7 := (Finset.range (n - 4)).filter (fun d =>
    ∃ b k, b % 8 = 3 ∧ 7 ≤ k ∧ k % 2 = 1 ∧ Q n d = b ^ k)
  have hsub : S ⊆ S3 ∪ (S5 ∪ S7) := by
    intro d hd
    simp only [S, Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hdlt, hmod8, b, k, _, hk3, hq⟩ := hd
    rw [hq] at hmod8
    obtain ⟨hkodd, hb8⟩ := pow_mod8_eq3 hmod8
    simp only [Finset.mem_union, S3, S5, S7, Finset.mem_filter, Finset.mem_range]
    by_cases h3 : k = 3
    · left; exact ⟨hdlt, b, hb8, h3 ▸ hq⟩
    · by_cases h5 : k = 5
      · right; left; exact ⟨hdlt, b, hb8, h5 ▸ hq⟩
      · right; right; exact ⟨hdlt, b, k, hb8, by omega, hkodd, hq⟩
  have hcard_split : S.card ≤ S3.card + S5.card + S7.card := by
    calc S.card ≤ (S3 ∪ (S5 ∪ S7)).card := Finset.card_le_card hsub
      _ ≤ S3.card + (S5 ∪ S7).card := Finset.card_union_le _ _
      _ ≤ S3.card + (S5.card + S7.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = S3.card + S5.card + S7.card := by omega
  have hc3 : S3.card ≤ 36 * ((26 * ceilRoot (M n) 3) / 132000 + 1) := count_k3_bound (by omega)
  have hc5 : S5.card ≤ (15 * ceilRoot (M n) 5) / 800 + 1 :=
    count_fixed_k_bound (n := n) (k := 5) (delta := 15) (by omega) (by decide) (by decide)
  have hc7 : S7.card ≤ (Nat.log 3 (n / 23) + 1) * ((11 * ceilRoot (M n) 7) / 800 + 1) :=
    count_ge7_bound (by omega)
  have hb3 : 25600 * S3.card ≤ 82 * t :=
    (Nat.mul_le_mul_left 25600 hc3).trans (budget3_lemma hn ht_ge hn6)
  have hb5 : 25600 * S5.card ≤ 5 * t :=
    (Nat.mul_le_mul_left 25600 hc5).trans (budget5_lemma hn ht_ge hn6)
  have hb7 : 25600 * S7.card ≤ 13 * t :=
    (Nat.mul_le_mul_left 25600 hc7).trans (budget7_lemma hn rfl ht_ge hnt hn6)
  have htot : 256 * S.card ≤ t := by
    have := Nat.mul_le_mul_left 25600 hcard_split
    omega
  change S.card ≤ t / 256
  omega

end A218797Part1

-- Core lemmas for Parts 2 and 3: Pratt primality, q-witness SOS exclusion, pure-Z normReps

namespace A218797Core

open Finset

-- 1. Binary modular exponentiation
def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, a, e, m, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * a) % m else acc
      modPowAux fuel ((a * a) % m) (e / 2) m acc'

def modPow (a e m : ℕ) : ℕ :=
  modPowAux 32 (a % m) e m (1 % m)

lemma modPowAux_spec : ∀ (fuel a e m acc : ℕ), e < 2 ^ fuel → acc % m = acc →
    modPowAux fuel a e m acc = (acc * a ^ e) % m
  | 0, a, e, m, acc, he, hacc => by
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simpa [modPowAux] using hacc.symm
  | fuel + 1, a, e, m, acc, he, hacc => by
    unfold modPowAux
    by_cases he0 : e = 0
    · subst he0
      simpa using hacc.symm
    · have hbe : (e == 0) = false := beq_false_of_ne he0
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      by_cases hpar : e % 2 = 1
      · have hbp : (e % 2 == 1) = true := beq_iff_eq.mpr hpar
        simp only [hbp, ↓reduceIte]
        rw [modPowAux_spec fuel _ _ m _ he2 (Nat.mod_mod _ _)]
        have heq : e = 2 * (e / 2) + 1 := by omega
        calc ((acc * a) % m * ((a * a) % m) ^ (e / 2)) % m
            = (acc * a * (a * a) ^ (e / 2)) % m := by
                simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
          _ = (acc * a ^ e) % m := by
                congr 1
                conv_rhs => rw [heq]
                rw [pow_succ, pow_mul, pow_two]; ring
      · have hbp : (e % 2 == 1) = false := beq_false_of_ne hpar
        simp only [hbp, Bool.false_eq_true, ↓reduceIte]
        rw [modPowAux_spec fuel _ _ m _ he2 hacc]
        have heq : e = 2 * (e / 2) := by omega
        calc (acc * ((a * a) % m) ^ (e / 2)) % m
            = (acc * (a * a) ^ (e / 2)) % m := by
                simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
          _ = (acc * a ^ e) % m := by
                congr 1
                conv_rhs => rw [heq]
                rw [pow_mul, pow_two]

lemma modPow_eq {a e m : ℕ} (he : e < 2 ^ 32) :
    modPow a e m = a ^ e % m := by
  unfold modPow
  rw [modPowAux_spec 32 (a % m) e m (1 % m) he (Nat.mod_mod _ _)]
  calc (1 % m * (a % m) ^ e) % m
      = (1 * a ^ e) % m := by simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
    _ = a ^ e % m := by rw [one_mul]

-- 2. Trial division primality for p <= 1000
def trialPrime (p : ℕ) : Bool :=
  2 ≤ p && p ≤ 1000 &&
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all fun d =>
    p ≤ d || p % d != 0

lemma prime_of_trialPrime {p : ℕ} (h : trialPrime p = true) : p.Prime := by
  unfold trialPrime at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨hp2, hp1000⟩, hall⟩ := h
  by_contra hnp
  have hd_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hd_sq : p.minFac ^ 2 ≤ p := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hd_le31 : p.minFac ≤ 31 := by nlinarith
  have hd_lt : p.minFac < p := by
    have h1 := hd_prime.two_le; nlinarith
  have hd_mem : p.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
    interval_cases hd : p.minFac <;> first | decide | exact absurd hd_prime (by decide)
  rcases hall p.minFac hd_mem with hge | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hd_dvd)

-- 3. Pratt primality theorem
lemma prime_dvd_prod_list {q : ℕ} (hq : q.Prime) :
    ∀ (fs : List (ℕ × ℕ)), q ∣ (fs.map fun x => x.1 ^ x.2).prod →
      ∃ x ∈ fs, q ∣ x.1
  | [], h => by
    simp only [List.map_nil, List.prod_nil] at h
    have := Nat.le_of_dvd (by decide) h
    have := hq.two_le; omega
  | x :: xs, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact ⟨x, List.mem_cons_self, hq.dvd_of_dvd_pow h1⟩
    · obtain ⟨y, hy, hdy⟩ := prime_dvd_prod_list hq xs h2
      exact ⟨y, List.mem_cons_of_mem x hy, hdy⟩

lemma prime_of_totient_ge {p : ℕ} (hp : 2 ≤ p) (ht : p - 1 ≤ p.totient) : p.Prime := by
  by_contra hnp
  have hd_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hd_sq : p.minFac ^ 2 ≤ p := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hd_ge2 : 2 ≤ p.minFac := hd_prime.two_le
  have hd_lt : p.minFac < p := by nlinarith
  have hnotcop : ¬ p.Coprime p.minFac := by
    intro hc
    have h1 := hc.gcd_eq_one
    rw [Nat.gcd_eq_right hd_dvd] at h1
    omega
  have hnotcop0 : ¬ p.Coprime 0 := by
    intro hc; have := hc.gcd_eq_one; simp at this; omega
  have hsub : (Finset.range p).filter p.Coprime ⊆ ((Finset.range p).erase 0).erase p.minFac := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, ?_, hx.1⟩
    · intro heq; subst heq; exact hnotcop hx.2
    · intro heq; subst heq; exact hnotcop0 hx.2
  have hcard : p.totient ≤ (((Finset.range p).erase 0).erase p.minFac).card := by
    rw [Nat.totient_eq_card_coprime]; exact Finset.card_le_card hsub
  have h0mem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hdmem : p.minFac ∈ (Finset.range p).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hd_lt⟩
  rw [Finset.card_erase_of_mem hdmem, Finset.card_erase_of_mem h0mem, Finset.card_range] at hcard
  omega

lemma prime_of_pratt {p g : ℕ} (hp : 3 ≤ p) (fs : List (ℕ × ℕ))
    (hprod : (fs.map fun x => x.1 ^ x.2).prod = p - 1)
    (hprimes : ∀ x ∈ fs, x.1.Prime)
    (hpow : g ^ (p - 1) % p = 1)
    (hneq : ∀ x ∈ fs, g ^ ((p - 1) / x.1) % p ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have hcast : ∀ k : ℕ, ((g : ZMod p) ^ k = 1) ↔ g ^ k % p = 1 := by
    intro k
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff']
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hg1 : (g : ZMod p) ^ (p - 1) = 1 := (hcast (p - 1)).mpr hpow
  let u : (ZMod p)ˣ :=
    ⟨(g : ZMod p), (g : ZMod p) ^ (p - 2),
      by rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hg1],
      by rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, hg1]⟩
  have hu_pow : ∀ k : ℕ, ((u ^ k : (ZMod p)ˣ) : ZMod p) = (g : ZMod p) ^ k := by
    intro k; simp [u]
  have hu1 : u ^ (p - 1) = 1 := by
    apply Units.ext; rw [hu_pow]; exact hg1
  have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu1
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hpos_o : 0 < orderOf u := orderOf_pos u
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
    obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by nlinarith
    let q := k.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_k : q ∣ k := Nat.minFac_dvd k
    have hq_dvd_pm1 : q ∣ p - 1 := dvd_trans hq_dvd_k ⟨orderOf u, by rw [hk, mul_comm]⟩
    rw [← hprod] at hq_dvd_pm1
    obtain ⟨x, hx, hqx⟩ := prime_dvd_prod_list hq_prime fs hq_dvd_pm1
    have hq_eq : q = x.1 := ((Nat.prime_dvd_prime_iff_eq hq_prime (hprimes x hx)).mp hqx)
    obtain ⟨m, hm⟩ := hq_dvd_k
    have hdiv_eq : (p - 1) / x.1 = orderOf u * m := by
      rw [← hq_eq, hk, hm]
      have hqpos : 0 < q := hq_prime.pos
      have : orderOf u * (q * m) = (orderOf u * m) * q := by ring
      rw [this, Nat.mul_div_cancel _ hqpos]
    have hu_q : u ^ ((p - 1) / x.1) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hg_q : (g : ZMod p) ^ ((p - 1) / x.1) = 1 := by
      rw [← hu_pow, hu_q, Units.val_one]
    exact hneq x hx ((hcast _).mp hg_q)
  have hcard_dvd : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord_eq, ZMod.card_units_eq_totient] at hcard_dvd
  have htot_ge : p - 1 ≤ p.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hcard_dvd
  exact prime_of_totient_ge (by omega) htot_ge

-- 4. Sum-of-two-squares exclusion (q-witness, no primality needed on q!)
lemma prime_mod4_eq3_dvd_sq_add_sq {p u d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hdvd : p ∣ u ^ 2 + d ^ 2) : p ∣ u ∧ p ∣ d := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((u : ZMod p) ^ 2 + (d : ZMod p) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hpu : p ∣ u := by
    by_contra hnu
    have hu0 : (u : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    let x : ZMod p := (d : ZMod p) * (u : ZMod p)⁻¹
    have hx2 : x ^ 2 = -1 := by
      dsimp [x]
      rw [mul_pow, inv_pow]
      have hd2 : (d : ZMod p) ^ 2 = -((u : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_right h0
      rw [hd2, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hu0)]
    have hx0 : x ≠ 0 := by
      intro h; rw [h, zero_pow (by decide)] at hx2
      have : (1 : ZMod p) = 0 := by
        have := congrArg Neg.neg hx2; simpa using this.symm
      exact one_ne_zero this
    have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
    have hpow : x ^ (p - 1) = (-1 : ZMod p) ^ ((p - 1) / 2) := by
      conv_lhs => rw [show p - 1 = 2 * ((p - 1) / 2) by omega]
      rw [pow_mul, hx2]
    have hneg : (-1 : ZMod p) ^ ((p - 1) / 2) = -1 := by
      conv_lhs => rw [show (p - 1) / 2 = 2 * ((p - 1) / 4) + 1 by omega]
      rw [pow_succ, pow_mul]; norm_num
    rw [hpow, hneg] at hflt
    have h20 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [hflt]
        _ = 0 := sub_self 1
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have := Nat.le_of_dvd (by decide) hp2
    omega
  refine ⟨hpu, ?_⟩
  have hpu2 : p ∣ u ^ 2 := dvd_trans hpu (dvd_pow_self u (by decide))
  have hpd2 : p ∣ d ^ 2 := (Nat.dvd_add_right hpu2).mp hdvd
  exact hp.dvd_of_dvd_pow hpd2

lemma exists_odd_prime3_of_mod4_eq3 : ∀ q : ℕ, q % 4 = 3 →
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ ∃ e, p ^ (2 * e + 1) ∣ q ∧ ¬ p ^ (2 * e + 2) ∣ q := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq4
    have hq2 : 2 ≤ q := by omega
    let p := q.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ q := Nat.minFac_dvd q
    have hp_odd : p % 2 = 1 := by
      by_contra he
      have hp2 : p = 2 := by
        have := hp.eq_two_or_odd; omega
      rw [hp2] at hp_dvd
      omega
    by_cases hp4 : p % 4 = 1
    · obtain ⟨r, hr⟩ := hp_dvd
      have hr_lt : r < q := by
        have := hp.two_le; nlinarith
      have hr4 : r % 4 = 3 := by
        have := congrArg (· % 4) hr
        rw [Nat.mul_mod, hp4, one_mul, Nat.mod_mod] at this
        omega
      obtain ⟨p', hp', hp'4, e, hd1, hd2⟩ := ih r hr_lt hr4
      have hne : p' ≠ p := by omega
      refine ⟨p', hp', hp'4, e, dvd_trans hd1 ⟨p, by rw [hr, mul_comm]⟩, ?_⟩
      intro hbig
      rw [hr] at hbig
      have hcop : Nat.Coprime (p' ^ (2 * e + 2)) p :=
        (hp'.coprime_iff_not_dvd.mpr (by
          intro h; exact hne ((Nat.prime_dvd_prime_iff_eq hp' hp).mp h))).pow_left _
      exact hd2 (hcop.dvd_of_dvd_mul_left hbig)
    · have hp3 : p % 4 = 3 := by omega
      by_cases hsq : p ^ 2 ∣ q
      · obtain ⟨r, hr⟩ := hsq
        have hr_lt : r < q := by
          have hp2 : 2 ≤ p := hp.two_le
          have hp4' : 4 ≤ p ^ 2 := by nlinarith
          have hr1 : 1 ≤ r := by nlinarith
          nlinarith
        have hr4 : r % 4 = 3 := by
          have h1 := congrArg (· % 4) hr
          rw [Nat.mul_mod, pow_two, Nat.mul_mod p p 4, hp3] at h1
          omega
        obtain ⟨p', hp', hp'4, e, hd1, hd2⟩ := ih r hr_lt hr4
        by_cases heq : p' = p
        · subst heq
          refine ⟨p, hp, hp'4, e + 1, ?_, ?_⟩
          · rw [hr, show 2 * (e + 1) + 1 = 2 + (2 * e + 1) by omega, pow_add]
            exact mul_dvd_mul_left (p ^ 2) hd1
          · intro hbig
            rw [hr, show 2 * (e + 1) + 2 = 2 + (2 * e + 2) by omega, pow_add] at hbig
            exact hd2 ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)).mp hbig)
        · refine ⟨p', hp', hp'4, e, dvd_trans hd1 ⟨p ^ 2, by rw [hr, mul_comm]⟩, ?_⟩
          intro hbig
          rw [hr] at hbig
          have hcop : Nat.Coprime (p' ^ (2 * e + 2)) (p ^ 2) :=
            ((hp'.coprime_iff_not_dvd.mpr (by
              intro h; exact heq ((Nat.prime_dvd_prime_iff_eq hp' hp).mp h))).pow_left _).pow_right _
          exact hd2 (hcop.dvd_of_dvd_mul_left hbig)
      · exact ⟨p, hp, hp3, 0, by simpa using hp_dvd, by simpa using hsq⟩

lemma sos_even_val_prime3 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    ∀ m u d e : ℕ, u ^ 2 + d ^ 2 = m → p ^ (2 * e + 1) ∣ m → p ^ (2 * e + 2) ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro u d e hsum hdvd
    by_cases hm0 : m = 0
    · subst hm0; exact dvd_zero _
    have hp_dvd_m : p ∣ m := dvd_trans (dvd_pow_self p (by omega)) hdvd
    rw [← hsum] at hp_dvd_m
    obtain ⟨⟨u', rfl⟩, ⟨d', rfl⟩⟩ := prime_mod4_eq3_dvd_sq_add_sq hp hp4 hp_dvd_m
    have hsum' : u' ^ 2 + d' ^ 2 = m / p ^ 2 := by
      have : p ^ 2 * (u' ^ 2 + d' ^ 2) = m := by nlinarith
      rw [← this, Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
    have hm_eq : m = p ^ 2 * (m / p ^ 2) := by
      have : p ^ 2 * (u' ^ 2 + d' ^ 2) = m := by nlinarith
      rw [← hsum', this]
    cases e with
    | zero =>
      rw [show 2 * 0 + 2 = 2 by decide]
      exact ⟨m / p ^ 2, hm_eq⟩
    | succ e =>
      have hm_lt : m / p ^ 2 < m := Nat.div_lt_self (by omega) (by have := hp.two_le; nlinarith)
      have hdvd' : p ^ (2 * e + 1) ∣ m / p ^ 2 := by
        rw [hm_eq, show 2 * (e + 1) + 1 = 2 + (2 * e + 1) by omega, pow_add] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)).mp hdvd
      have hres := ih (m / p ^ 2) hm_lt u' d' e hsum' hdvd'
      rw [hm_eq, show 2 * (e + 1) + 2 = 2 + (2 * e + 2) by omega, pow_add]
      exact mul_dvd_mul_left (p ^ 2) hres

lemma not_sos_of_q_witness {q m u d : ℕ} (hq4 : q % 4 = 3) (hdvd : q ∣ m)
    (hcop : Nat.Coprime q (m / q)) : u ^ 2 + d ^ 2 ≠ m := by
  intro hsum
  obtain ⟨p, hp, hp4, e, hp1, hp2⟩ := exists_odd_prime3_of_mod4_eq3 q hq4
  have hpm1 : p ^ (2 * e + 1) ∣ m := dvd_trans hp1 hdvd
  have hpm2 : p ^ (2 * e + 2) ∣ m := sos_even_val_prime3 hp hp4 m u d e hsum hpm1
  have hm_eq : m = q * (m / q) := (Nat.mul_div_cancel' hdvd).symm
  rw [hm_eq] at hpm2
  have hp_cop : Nat.Coprime (p ^ (2 * e + 2)) (m / q) := by
    have hp_dvd_q : p ∣ q := dvd_trans (dvd_pow_self p (by omega)) hp1
    have h1 : Nat.Coprime p (m / q) := Nat.Coprime.coprime_dvd_left hp_dvd_q hcop
    exact h1.pow_left _
  exact hp2 (hp_cop.dvd_of_dvd_mul_right hpm2)

-- 5. Pure-Z sum-of-two-squares enumeration (zero GaussianInt needed!)
def normPair (a b : ℕ) : ℕ × ℕ :=
  if a ≤ b then (b, a) else (a, b)

lemma normPair_symm (a b : ℕ) : normPair a b = normPair b a := by
  unfold normPair
  split_ifs <;> try rfl
  all_goals congr 1 <;> omega

lemma step_two_sos {m u d : ℕ} (h : u ^ 2 + d ^ 2 = 2 * m) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = m ∧
      normPair u d = normPair (a + b) (if a ≤ b then b - a else a - b) := by
  have hpar : (u + d) % 2 = 0 := by
    have h2 : (u ^ 2 + d ^ 2) % 2 = 0 := by omega
    rw [pow_two, pow_two] at h2
    have h2' : ((u % 2) * (u % 2) + (d % 2) * (d % 2)) % 2 = 0 := by
      simpa [Nat.add_mod, Nat.mul_mod] using h2
    have hu : u % 2 < 2 := Nat.mod_lt _ (by decide)
    have hd : d % 2 < 2 := Nat.mod_lt _ (by decide)
    generalize hu' : u % 2 = ru at hu h2'
    generalize hd' : d % 2 = rd at hd h2'
    interval_cases ru <;> interval_cases rd <;> omega
  by_cases hud : u ≤ d
  · set a := (d + u) / 2
    set b := (d - u) / 2
    have ha : 2 * a = d + u := by omega
    have hb : 2 * b = d - u := by omega
    refine ⟨a, b, ?_, ?_⟩
    · have hz : (2 * (a : ℤ)) ^ 2 + (2 * (b : ℤ)) ^ 2 = 4 * (m : ℤ) := by
        have h1 : 2 * (a : ℤ) = (d : ℤ) + (u : ℤ) := by exact_mod_cast ha
        have h2 : 2 * (b : ℤ) = (d : ℤ) - (u : ℤ) := by omega
        have h3 : (u : ℤ) ^ 2 + (d : ℤ) ^ 2 = 2 * (m : ℤ) := by exact_mod_cast h
        rw [h1, h2]; linarith
      have hm4 : (4 : ℤ) * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) = 4 * (m : ℤ) := by linarith
      have : 4 * (a ^ 2 + b ^ 2) = 4 * m := by exact_mod_cast hm4
      omega
    · have hadd : a + b = d := by omega
      have hsub : a - b = u := by omega
      simp only [normPair]
      split_ifs <;> first | rfl | (congr 1 <;> omega)
  · set a := (u + d) / 2
    set b := (u - d) / 2
    have ha : 2 * a = u + d := by omega
    have hb : 2 * b = u - d := by omega
    refine ⟨a, b, ?_, ?_⟩
    · have hz : (2 * (a : ℤ)) ^ 2 + (2 * (b : ℤ)) ^ 2 = 4 * (m : ℤ) := by
        have h1 : 2 * (a : ℤ) = (u : ℤ) + (d : ℤ) := by exact_mod_cast ha
        have h2 : 2 * (b : ℤ) = (u : ℤ) - (d : ℤ) := by omega
        have h3 : (u : ℤ) ^ 2 + (d : ℤ) ^ 2 = 2 * (m : ℤ) := by exact_mod_cast h
        rw [h1, h2]; linarith
      have hm4 : (4 : ℤ) * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) = 4 * (m : ℤ) := by linarith
      have : 4 * (a ^ 2 + b ^ 2) = 4 * m := by exact_mod_cast hm4
      omega
    · have hadd : a + b = u := by omega
      have hsub : a - b = d := by omega
      simp only [normPair]
      split_ifs <;> first | rfl | (congr 1 <;> omega)

lemma step_prime1_sos {x y m u d : ℕ} (hp : (x ^ 2 + y ^ 2).Prime)
    (h : u ^ 2 + d ^ 2 = (x ^ 2 + y ^ 2) * m) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = m ∧
      (normPair u d = normPair (a * x + b * y) (if a * y ≤ b * x then b * x - a * y else a * y - b * x) ∨
       normPair u d = normPair (if a * x ≤ b * y then b * y - a * x else a * x - b * y) (a * y + b * x)) := by
  let p : ℕ := x ^ 2 + y ^ 2
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hz : (u : ℤ) ^ 2 + (d : ℤ) ^ 2 = (p : ℤ) * (m : ℤ) := by exact_mod_cast h
  have hpxy : (p : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by exact_mod_cast rfl
  have hdvd_prod : (p : ℤ) ∣ ((u : ℤ) * x + (d : ℤ) * y) * ((u : ℤ) * x - (d : ℤ) * y) := by
    refine ⟨(u : ℤ) ^ 2 - (y : ℤ) ^ 2 * (m : ℤ), ?_⟩
    calc ((u : ℤ) * x + (d : ℤ) * y) * ((u : ℤ) * x - (d : ℤ) * y)
        = (u : ℤ) ^ 2 * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) - (y : ℤ) ^ 2 * ((u : ℤ) ^ 2 + (d : ℤ) ^ 2) := by ring
      _ = (u : ℤ) ^ 2 * (p : ℤ) - (y : ℤ) ^ 2 * ((p : ℤ) * (m : ℤ)) := by rw [← hpxy, hz]
      _ = (p : ℤ) * ((u : ℤ) ^ 2 - (y : ℤ) ^ 2 * (m : ℤ)) := by ring
  rcases hpz.dvd_or_dvd hdvd_prod with h1 | h2
  · obtain ⟨A, hA⟩ := h1
    have hbrah : ((u : ℤ) * x + (d : ℤ) * y) ^ 2 + ((u : ℤ) * y - (d : ℤ) * x) ^ 2 =
        (p : ℤ) ^ 2 * (m : ℤ) := by
      calc ((u : ℤ) * x + (d : ℤ) * y) ^ 2 + ((u : ℤ) * y - (d : ℤ) * x) ^ 2
          = ((u : ℤ) ^ 2 + (d : ℤ) ^ 2) * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) := by ring
        _ = ((p : ℤ) * (m : ℤ)) * (p : ℤ) := by rw [hz, ← hpxy]
        _ = (p : ℤ) ^ 2 * (m : ℤ) := by ring
    have hdvd_sq : (p : ℤ) ∣ ((u : ℤ) * y - (d : ℤ) * x) ^ 2 := by
      refine ⟨(p : ℤ) * (m : ℤ) - (p : ℤ) * A ^ 2, ?_⟩
      rw [hA] at hbrah; linarith
    obtain ⟨B, hB⟩ := hpz.dvd_of_dvd_pow hdvd_sq
    have hAB : A ^ 2 + B ^ 2 = (m : ℤ) := by
      have hsq : (p : ℤ) ^ 2 * (A ^ 2 + B ^ 2) = (p : ℤ) ^ 2 * (m : ℤ) := by
        rw [hA, hB] at hbrah; linarith
      exact mul_left_cancel₀ (pow_ne_zero 2 hp_pos.ne') hsq
    have hA_nonneg : 0 ≤ A := by
      have h0 : 0 ≤ (p : ℤ) * A := by rw [← hA]; positivity
      exact nonneg_of_mul_nonneg_right h0 hp_pos
    let a : ℕ := A.natAbs
    let b : ℕ := B.natAbs
    have ha : (a : ℤ) = A := Int.natAbs_of_nonneg hA_nonneg
    have hab_m : a ^ 2 + b ^ 2 = m := by
      have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (m : ℤ) := by
        rw [ha, Int.natAbs_sq]; exact hAB
      exact_mod_cast this
    have hu_inv : (u : ℤ) = A * x + B * y := by
      have : (p : ℤ) * (u : ℤ) = (p : ℤ) * (A * x + B * y) := by
        calc (p : ℤ) * (u : ℤ) = ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * (u : ℤ) := by rw [hpxy]
          _ = ((u : ℤ) * x + (d : ℤ) * y) * x + ((u : ℤ) * y - (d : ℤ) * x) * y := by ring
          _ = ((p : ℤ) * A) * x + ((p : ℤ) * B) * y := by rw [hA, hB]
          _ = (p : ℤ) * (A * x + B * y) := by ring
      exact mul_left_cancel₀ hp_pos.ne' this
    have hd_inv : (d : ℤ) = A * y - B * x := by
      have : (p : ℤ) * (d : ℤ) = (p : ℤ) * (A * y - B * x) := by
        calc (p : ℤ) * (d : ℤ) = ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * (d : ℤ) := by rw [hpxy]
          _ = ((u : ℤ) * x + (d : ℤ) * y) * y - ((u : ℤ) * y - (d : ℤ) * x) * x := by ring
          _ = ((p : ℤ) * A) * y - ((p : ℤ) * B) * x := by rw [hA, hB]
          _ = (p : ℤ) * (A * y - B * x) := by ring
      exact mul_left_cancel₀ hp_pos.ne' this
    refine ⟨a, b, hab_m, ?_⟩
    by_cases hB0 : 0 ≤ B
    · left
      have hb : (b : ℤ) = B := Int.natAbs_of_nonneg hB0
      have hu_eq : u = a * x + b * y := by
        have : (u : ℤ) = (a * x + b * y : ℕ) := by push_cast; rw [ha, hb]; exact hu_inv
        exact_mod_cast this
      have hd_eq : d = a * y - b * x ∧ b * x ≤ a * y := by
        have hdz : (d : ℤ) = (a : ℤ) * y - (b : ℤ) * x := by rw [ha, hb]; exact hd_inv
        omega
      rw [hu_eq, hd_eq.1]
      by_cases hle : a * y ≤ b * x
      · have : a * y = b * x := le_antisymm hle hd_eq.2; simp [this]
      · rw [if_neg hle]
    · right
      have hb : (b : ℤ) = -B := Int.ofNat_natAbs_of_nonpos (by omega)
      have hd_eq : d = a * y + b * x := by
        have : (d : ℤ) = (a * y + b * x : ℕ) := by push_cast; rw [ha, hb]; linarith
        exact_mod_cast this
      have hu_eq : u = a * x - b * y ∧ b * y ≤ a * x := by
        have huz : (u : ℤ) = (a : ℤ) * x - (b : ℤ) * y := by rw [ha, hb]; linarith
        omega
      rw [hu_eq.1, hd_eq]
      by_cases hle : a * x ≤ b * y
      · have : a * x = b * y := le_antisymm hle hu_eq.2; simp [this]
      · rw [if_neg hle]
  · obtain ⟨A, hA⟩ := h2
    have hbrah : ((u : ℤ) * x - (d : ℤ) * y) ^ 2 + ((u : ℤ) * y + (d : ℤ) * x) ^ 2 =
        (p : ℤ) ^ 2 * (m : ℤ) := by
      calc ((u : ℤ) * x - (d : ℤ) * y) ^ 2 + ((u : ℤ) * y + (d : ℤ) * x) ^ 2
          = ((u : ℤ) ^ 2 + (d : ℤ) ^ 2) * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) := by ring
        _ = ((p : ℤ) * (m : ℤ)) * (p : ℤ) := by rw [hz, ← hpxy]
        _ = (p : ℤ) ^ 2 * (m : ℤ) := by ring
    have hdvd_sq : (p : ℤ) ∣ ((u : ℤ) * y + (d : ℤ) * x) ^ 2 := by
      refine ⟨(p : ℤ) * (m : ℤ) - (p : ℤ) * A ^ 2, ?_⟩
      rw [hA] at hbrah; linarith
    obtain ⟨B, hB⟩ := hpz.dvd_of_dvd_pow hdvd_sq
    have hAB : A ^ 2 + B ^ 2 = (m : ℤ) := by
      have hsq : (p : ℤ) ^ 2 * (A ^ 2 + B ^ 2) = (p : ℤ) ^ 2 * (m : ℤ) := by
        rw [hA, hB] at hbrah; linarith
      exact mul_left_cancel₀ (pow_ne_zero 2 hp_pos.ne') hsq
    have hB_nonneg : 0 ≤ B := by
      have h0 : 0 ≤ (p : ℤ) * B := by rw [← hB]; positivity
      exact nonneg_of_mul_nonneg_right h0 hp_pos
    let a : ℕ := A.natAbs
    let b : ℕ := B.natAbs
    have hb : (b : ℤ) = B := Int.natAbs_of_nonneg hB_nonneg
    have hab_m : a ^ 2 + b ^ 2 = m := by
      have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (m : ℤ) := by
        rw [hb, Int.natAbs_sq]; exact hAB
      exact_mod_cast this
    have hu_inv : (u : ℤ) = A * x + B * y := by
      have : (p : ℤ) * (u : ℤ) = (p : ℤ) * (A * x + B * y) := by
        calc (p : ℤ) * (u : ℤ) = ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * (u : ℤ) := by rw [hpxy]
          _ = ((u : ℤ) * x - (d : ℤ) * y) * x + ((u : ℤ) * y + (d : ℤ) * x) * y := by ring
          _ = ((p : ℤ) * A) * x + ((p : ℤ) * B) * y := by rw [hA, hB]
          _ = (p : ℤ) * (A * x + B * y) := by ring
      exact mul_left_cancel₀ hp_pos.ne' this
    have hd_inv : (d : ℤ) = B * x - A * y := by
      have : (p : ℤ) * (d : ℤ) = (p : ℤ) * (B * x - A * y) := by
        calc (p : ℤ) * (d : ℤ) = ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * (d : ℤ) := by rw [hpxy]
          _ = ((u : ℤ) * y + (d : ℤ) * x) * x - ((u : ℤ) * x - (d : ℤ) * y) * y := by ring
          _ = ((p : ℤ) * B) * x - ((p : ℤ) * A) * y := by rw [hA, hB]
          _ = (p : ℤ) * (B * x - A * y) := by ring
      exact mul_left_cancel₀ hp_pos.ne' this
    refine ⟨a, b, hab_m, ?_⟩
    by_cases hA0 : 0 ≤ A
    · left
      have ha : (a : ℤ) = A := Int.natAbs_of_nonneg hA0
      have hu_eq : u = a * x + b * y := by
        have : (u : ℤ) = (a * x + b * y : ℕ) := by push_cast; rw [ha, hb]; exact hu_inv
        exact_mod_cast this
      have hd_eq : d = b * x - a * y ∧ a * y ≤ b * x := by
        have hdz : (d : ℤ) = (b : ℤ) * x - (a : ℤ) * y := by rw [ha, hb]; exact hd_inv
        omega
      rw [hu_eq, hd_eq.1, if_pos hd_eq.2]
    · right
      have ha : (a : ℤ) = -A := Int.ofNat_natAbs_of_nonpos (by omega)
      have hd_eq : d = a * y + b * x := by
        have : (d : ℤ) = (a * y + b * x : ℕ) := by push_cast; rw [ha, hb]; linarith
        exact_mod_cast this
      have hu_eq : u = b * y - a * x ∧ a * x ≤ b * y := by
        have huz : (u : ℤ) = (b : ℤ) * y - (a : ℤ) * x := by rw [ha, hb]; linarith
        omega
      rw [hu_eq.1, hd_eq, if_pos hu_eq.2]



-- Balanced BST certificates for oeis-a218797.R1.H2.R2.H2

private inductive PrattBST where
  | empty
  | node (p g : Nat) (fs : List (Nat × Nat)) (l r : PrattBST)

private def prattBST : PrattBST :=
  (.node 162553 10 [(2, 3), (3, 1), (13, 1), (521, 1)]
  (.node 5113 19 [(2, 3), (3, 2), (71, 1)]
    (.node 1753 7 [(2, 3), (3, 1), (73, 1)]
      (.node 1283 2 [(2, 1), (641, 1)]
        (.node 1109 2 [(2, 2), (277, 1)]
          (.node 1039 3 [(2, 1), (3, 1), (173, 1)]
            (.node 1019 2 [(2, 1), (509, 1)]
              (.node 1009 11 [(2, 4), (3, 2), (7, 1)] .empty .empty)
              (.node 1031 14 [(2, 1), (5, 1), (103, 1)] .empty .empty))
            (.node 1087 3 [(2, 1), (3, 1), (181, 1)]
              (.node 1049 3 [(2, 3), (131, 1)] .empty .empty)
              (.node 1093 5 [(2, 2), (3, 1), (7, 1), (13, 1)] .empty .empty)))
          (.node 1237 2 [(2, 2), (3, 1), (103, 1)]
            (.node 1213 2 [(2, 2), (3, 1), (101, 1)]
              (.node 1187 2 [(2, 1), (593, 1)] .empty .empty)
              (.node 1229 2 [(2, 2), (307, 1)] .empty .empty))
            (.node 1277 2 [(2, 2), (11, 1), (29, 1)]
              (.node 1249 7 [(2, 5), (3, 1), (13, 1)] .empty .empty)
              .empty)))
        (.node 1583 5 [(2, 1), (7, 1), (113, 1)]
          (.node 1399 13 [(2, 1), (3, 1), (233, 1)]
            (.node 1321 13 [(2, 3), (3, 1), (5, 1), (11, 1)]
              (.node 1301 2 [(2, 2), (5, 2), (13, 1)] .empty .empty)
              (.node 1373 2 [(2, 2), (7, 3)] .empty .empty))
            (.node 1549 2 [(2, 2), (3, 2), (43, 1)]
              (.node 1459 3 [(2, 1), (3, 6)] .empty .empty)
              (.node 1571 2 [(2, 1), (5, 1), (157, 1)] .empty .empty)))
          (.node 1669 2 [(2, 2), (3, 1), (139, 1)]
            (.node 1621 2 [(2, 2), (3, 4), (5, 1)]
              (.node 1619 2 [(2, 1), (809, 1)] .empty .empty)
              (.node 1627 3 [(2, 1), (3, 1), (271, 1)] .empty .empty))
            (.node 1747 2 [(2, 1), (3, 2), (97, 1)]
              (.node 1699 3 [(2, 1), (3, 1), (283, 1)] .empty .empty)
              .empty))))
      (.node 3793 5 [(2, 4), (3, 1), (79, 1)]
        (.node 2689 19 [(2, 7), (3, 1), (7, 1)]
          (.node 2137 10 [(2, 3), (3, 1), (89, 1)]
            (.node 2017 5 [(2, 5), (3, 2), (7, 1)]
              (.node 1867 2 [(2, 1), (3, 1), (311, 1)] .empty .empty)
              (.node 2099 2 [(2, 1), (1049, 1)] .empty .empty))
            (.node 2341 7 [(2, 2), (3, 2), (5, 1), (13, 1)]
              (.node 2293 2 [(2, 2), (3, 1), (191, 1)] .empty .empty)
              (.node 2617 5 [(2, 3), (3, 1), (109, 1)] .empty .empty)))
          (.node 3169 7 [(2, 5), (3, 2), (11, 1)]
            (.node 2801 3 [(2, 4), (5, 2), (7, 1)]
              (.node 2741 2 [(2, 2), (5, 1), (137, 1)] .empty .empty)
              (.node 3011 2 [(2, 1), (5, 1), (7, 1), (43, 1)] .empty .empty))
            (.node 3581 2 [(2, 2), (5, 1), (179, 1)]
              (.node 3221 10 [(2, 2), (5, 1), (7, 1), (23, 1)] .empty .empty)
              .empty)))
        (.node 4327 3 [(2, 1), (3, 1), (7, 1), (103, 1)]
          (.node 4111 12 [(2, 1), (3, 1), (5, 1), (137, 1)]
            (.node 4027 3 [(2, 1), (3, 1), (11, 1), (61, 1)]
              (.node 3797 2 [(2, 2), (13, 1), (73, 1)] .empty .empty)
              (.node 4057 5 [(2, 3), (3, 1), (13, 2)] .empty .empty))
            (.node 4243 2 [(2, 1), (3, 1), (7, 1), (101, 1)]
              (.node 4157 2 [(2, 2), (1039, 1)] .empty .empty)
              .empty))
          (.node 4483 2 [(2, 1), (3, 3), (83, 1)]
            (.node 4409 3 [(2, 3), (19, 1), (29, 1)]
              (.node 4337 3 [(2, 4), (271, 1)] .empty .empty)
              (.node 4481 3 [(2, 7), (5, 1), (7, 1)] .empty .empty))
            (.node 4969 11 [(2, 3), (3, 3), (23, 1)]
              (.node 4561 11 [(2, 4), (3, 1), (5, 1), (19, 1)] .empty .empty)
              .empty)))))
    (.node 22349 2 [(2, 2), (37, 1), (151, 1)]
      (.node 8581 6 [(2, 2), (3, 1), (5, 1), (11, 1), (13, 1)]
        (.node 6761 3 [(2, 3), (5, 1), (13, 2)]
          (.node 5659 2 [(2, 1), (3, 1), (23, 1), (41, 1)]
            (.node 5179 2 [(2, 1), (3, 1), (863, 1)]
              (.node 5153 5 [(2, 5), (7, 1), (23, 1)] .empty .empty)
              (.node 5441 3 [(2, 6), (5, 1), (17, 1)] .empty .empty))
            (.node 6011 2 [(2, 1), (5, 1), (601, 1)]
              (.node 5741 2 [(2, 2), (5, 1), (7, 1), (41, 1)] .empty .empty)
              (.node 6581 14 [(2, 2), (5, 1), (7, 1), (47, 1)] .empty .empty)))
          (.node 7577 3 [(2, 3), (947, 1)]
            (.node 7321 7 [(2, 3), (3, 1), (5, 1), (61, 1)]
              (.node 7127 5 [(2, 1), (7, 1), (509, 1)] .empty .empty)
              (.node 7561 13 [(2, 3), (3, 3), (5, 1), (7, 1)] .empty .empty))
            (.node 8419 3 [(2, 1), (3, 1), (23, 1), (61, 1)]
              (.node 7951 6 [(2, 1), (3, 1), (5, 2), (53, 1)] .empty .empty)
              .empty)))
        (.node 15913 5 [(2, 3), (3, 2), (13, 1), (17, 1)]
          (.node 10301 2 [(2, 2), (5, 2), (103, 1)]
            (.node 9221 2 [(2, 2), (5, 1), (461, 1)]
              (.node 8893 5 [(2, 2), (3, 2), (13, 1), (19, 1)] .empty .empty)
              (.node 9967 3 [(2, 1), (3, 1), (11, 1), (151, 1)] .empty .empty))
            (.node 12973 14 [(2, 2), (3, 1), (23, 1), (47, 1)]
              (.node 11131 2 [(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)] .empty .empty)
              .empty))
          (.node 20809 7 [(2, 3), (3, 2), (17, 2)]
            (.node 17257 5 [(2, 3), (3, 1), (719, 1)]
              (.node 16477 2 [(2, 2), (3, 1), (1373, 1)] .empty .empty)
              (.node 17761 19 [(2, 5), (3, 1), (5, 1), (37, 1)] .empty .empty))
            (.node 21937 7 [(2, 4), (3, 1), (457, 1)]
              (.node 21277 6 [(2, 2), (3, 3), (197, 1)] .empty .empty)
              .empty))))
      (.node 87977 3 [(2, 3), (7, 1), (1571, 1)]
        (.node 43271 13 [(2, 1), (5, 1), (4327, 1)]
          (.node 23669 2 [(2, 2), (61, 1), (97, 1)]
            (.node 22961 6 [(2, 4), (5, 1), (7, 1), (41, 1)]
              (.node 22409 3 [(2, 3), (2801, 1)] .empty .empty)
              (.node 23497 5 [(2, 3), (3, 1), (11, 1), (89, 1)] .empty .empty))
            (.node 29671 6 [(2, 1), (3, 1), (5, 1), (23, 1), (43, 1)]
              (.node 29473 5 [(2, 5), (3, 1), (307, 1)] .empty .empty)
              (.node 36217 19 [(2, 3), (3, 2), (503, 1)] .empty .empty)))
          (.node 67213 2 [(2, 2), (3, 2), (1867, 1)]
            (.node 55897 5 [(2, 3), (3, 1), (17, 1), (137, 1)]
              (.node 47657 3 [(2, 3), (7, 1), (23, 1), (37, 1)] .empty .empty)
              (.node 60413 2 [(2, 2), (11, 1), (1373, 1)] .empty .empty))
            (.node 87613 2 [(2, 2), (3, 1), (7, 2), (149, 1)]
              (.node 75611 2 [(2, 1), (5, 1), (7561, 1)] .empty .empty)
              .empty)))
        (.node 124339 3 [(2, 1), (3, 1), (17, 1), (23, 1), (53, 1)]
          (.node 104089 7 [(2, 3), (3, 1), (4337, 1)]
            (.node 93937 15 [(2, 4), (3, 1), (19, 1), (103, 1)]
              (.node 90373 5 [(2, 2), (3, 1), (17, 1), (443, 1)] .empty .empty)
              (.node 99181 7 [(2, 2), (3, 2), (5, 1), (19, 1), (29, 1)] .empty .empty))
            (.node 112757 2 [(2, 2), (7, 1), (4027, 1)]
              (.node 108217 5 [(2, 3), (3, 4), (167, 1)] .empty .empty)
              .empty))
          (.node 149113 5 [(2, 3), (3, 2), (19, 1), (109, 1)]
            (.node 135221 2 [(2, 2), (5, 1), (6761, 1)]
              (.node 131777 3 [(2, 6), (29, 1), (71, 1)] .empty .empty)
              (.node 140557 5 [(2, 2), (3, 1), (13, 1), (17, 1), (53, 1)] .empty .empty))
            (.node 161341 2 [(2, 2), (3, 1), (5, 1), (2689, 1)]
              (.node 152681 3 [(2, 3), (5, 1), (11, 1), (347, 1)] .empty .empty)
              .empty))))))
  (.node 13396483 2 [(2, 1), (3, 3), (11, 1), (19, 1), (1187, 1)]
    (.node 1601381 2 [(2, 2), (5, 1), (11, 1), (29, 1), (251, 1)]
      (.node 432869 2 [(2, 2), (108217, 1)]
        (.node 336529 13 [(2, 4), (3, 3), (19, 1), (41, 1)]
          (.node 216481 7 [(2, 5), (3, 1), (5, 1), (11, 1), (41, 1)]
            (.node 204521 3 [(2, 3), (5, 1), (5113, 1)]
              (.node 170509 7 [(2, 2), (3, 1), (13, 1), (1093, 1)] .empty .empty)
              (.node 213133 2 [(2, 2), (3, 1), (17761, 1)] .empty .empty))
            (.node 260549 2 [(2, 2), (53, 1), (1229, 1)]
              (.node 244157 3 [(2, 2), (11, 1), (31, 1), (179, 1)] .empty .empty)
              (.node 311027 2 [(2, 1), (41, 1), (3793, 1)] .empty .empty)))
          (.node 394169 3 [(2, 3), (29, 1), (1699, 1)]
            (.node 369991 3 [(2, 1), (3, 2), (5, 1), (4111, 1)]
              (.node 350453 2 [(2, 2), (87613, 1)] .empty .empty)
              (.node 384641 3 [(2, 7), (5, 1), (601, 1)] .empty .empty))
            (.node 411937 5 [(2, 5), (3, 1), (7, 1), (613, 1)]
              (.node 409043 2 [(2, 1), (204521, 1)] .empty .empty)
              .empty)))
        (.node 885257 3 [(2, 3), (239, 1), (463, 1)]
          (.node 797161 17 [(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (73, 1)]
            (.node 473381 2 [(2, 2), (5, 1), (23669, 1)]
              (.node 442609 14 [(2, 4), (3, 1), (9221, 1)] .empty .empty)
              (.node 778879 3 [(2, 1), (3, 2), (43271, 1)] .empty .empty))
            (.node 867337 5 [(2, 3), (3, 1), (71, 1), (509, 1)]
              (.node 825413 2 [(2, 2), (7, 1), (41, 1), (719, 1)] .empty .empty)
              .empty))
          (.node 1369009 7 [(2, 4), (3, 3), (3169, 1)]
            (.node 1074473 5 [(2, 3), (7, 2), (2741, 1)]
              (.node 921787 3 [(2, 1), (3, 1), (67, 1), (2293, 1)] .empty .empty)
              (.node 1315849 11 [(2, 3), (3, 1), (109, 1), (503, 1)] .empty .empty))
            (.node 1564049 3 [(2, 4), (67, 1), (1459, 1)]
              (.node 1519619 2 [(2, 1), (467, 1), (1627, 1)] .empty .empty)
              .empty))))
      (.node 4483009 7 [(2, 6), (3, 2), (43, 1), (181, 1)]
        (.node 3220033 5 [(2, 6), (3, 1), (31, 1), (541, 1)]
          (.node 2657341 13 [(2, 2), (3, 3), (5, 1), (7, 1), (19, 1), (37, 1)]
            (.node 2084393 3 [(2, 3), (260549, 1)]
              (.node 1736437 11 [(2, 2), (3, 1), (13, 1), (11131, 1)] .empty .empty)
              (.node 2452673 3 [(2, 6), (19, 1), (2017, 1)] .empty .empty))
            (.node 2704421 2 [(2, 2), (5, 1), (135221, 1)]
              (.node 2673089 6 [(2, 6), (11, 1), (3797, 1)] .empty .empty)
              (.node 2902147 3 [(2, 1), (3, 1), (13, 1), (29, 1), (1283, 1)] .empty .empty)))
          (.node 3807889 11 [(2, 4), (3, 1), (7, 2), (1619, 1)]
            (.node 3499333 2 [(2, 2), (3, 1), (331, 1), (881, 1)]
              (.node 3481493 2 [(2, 2), (7, 1), (124339, 1)] .empty .empty)
              (.node 3604021 2 [(2, 2), (3, 1), (5, 1), (7, 1), (8581, 1)] .empty .empty))
            (.node 4273957 2 [(2, 2), (3, 2), (227, 1), (523, 1)]
              (.node 4205437 2 [(2, 2), (3, 1), (350453, 1)] .empty .empty)
              .empty)))
        (.node 8894497 5 [(2, 5), (3, 1), (13, 1), (7127, 1)]
          (.node 7906621 2 [(2, 2), (3, 1), (5, 1), (131777, 1)]
            (.node 5443993 5 [(2, 3), (3, 2), (75611, 1)]
              (.node 4696961 6 [(2, 7), (5, 1), (41, 1), (179, 1)] .empty .empty)
              (.node 5848537 5 [(2, 3), (3, 1), (197, 1), (1237, 1)] .empty .empty))
            (.node 8891261 2 [(2, 2), (5, 1), (7, 1), (41, 1), (1549, 1)]
              (.node 8638247 5 [(2, 1), (1039, 1), (4157, 1)] .empty .empty)
              .empty))
          (.node 11608589 2 [(2, 2), (2902147, 1)]
            (.node 10398433 7 [(2, 5), (3, 1), (11, 1), (43, 1), (229, 1)]
              (.node 9743581 18 [(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (19, 1), (37, 1)] .empty .empty)
              (.node 11332589 2 [(2, 2), (19, 1), (149113, 1)] .empty .empty))
            (.node 13196093 2 [(2, 2), (7, 2), (13, 1), (5179, 1)]
              (.node 12180901 7 [(2, 2), (3, 1), (5, 2), (19, 1), (2137, 1)] .empty .empty)
              .empty)))))
    (.node 114049561 11 [(2, 3), (3, 1), (5, 1), (857, 1), (1109, 1)]
      (.node 32763769 21 [(2, 3), (3, 1), (1093, 1), (1249, 1)]
        (.node 23157809 3 [(2, 4), (17, 1), (19, 1), (4481, 1)]
          (.node 17039821 14 [(2, 2), (3, 1), (5, 1), (7, 1), (29, 1), (1399, 1)]
            (.node 15327469 7 [(2, 2), (3, 5), (13, 1), (1213, 1)]
              (.node 14799641 3 [(2, 3), (5, 1), (369991, 1)] .empty .empty)
              (.node 15659081 3 [(2, 3), (5, 1), (353, 1), (1109, 1)] .empty .empty))
            (.node 19168069 6 [(2, 2), (3, 1), (761, 1), (2099, 1)]
              (.node 17881957 2 [(2, 2), (3, 2), (59, 1), (8419, 1)] .empty .empty)
              (.node 23157373 2 [(2, 2), (3, 1), (7, 1), (31, 1), (8893, 1)] .empty .empty)))
          (.node 27914437 2 [(2, 2), (3, 3), (11, 1), (23497, 1)]
            (.node 25457807 5 [(2, 1), (11, 1), (17, 1), (43, 1), (1583, 1)]
              (.node 24354821 10 [(2, 2), (5, 1), (7, 1), (41, 1), (4243, 1)] .empty .empty)
              (.node 25532401 7 [(2, 4), (3, 1), (5, 2), (21277, 1)] .empty .empty))
            (.node 32725409 3 [(2, 5), (17, 1), (43, 1), (1399, 1)]
              (.node 32187821 2 [(2, 2), (5, 1), (7, 1), (223, 1), (1031, 1)] .empty .empty)
              .empty)))
        (.node 49614241 7 [(2, 5), (3, 1), (5, 1), (13, 1), (7951, 1)]
          (.node 40501709 2 [(2, 2), (13, 1), (778879, 1)]
            (.node 38927237 2 [(2, 2), (1619, 1), (6011, 1)]
              (.node 34842629 2 [(2, 2), (1753, 1), (4969, 1)] .empty .empty)
              (.node 39297109 2 [(2, 2), (3, 1), (37, 1), (67, 1), (1321, 1)] .empty .empty))
            (.node 47227153 10 [(2, 4), (3, 1), (7, 1), (140557, 1)]
              (.node 42558937 10 [(2, 3), (3, 1), (7, 1), (19, 1), (67, 1), (199, 1)] .empty .empty)
              .empty))
          (.node 70568821 2 [(2, 2), (3, 4), (5, 1), (7, 3), (127, 1)]
            (.node 53585933 2 [(2, 2), (13396483, 1)]
              (.node 50923777 19 [(2, 8), (3, 1), (61, 1), (1087, 1)] .empty .empty)
              (.node 68295433 5 [(2, 3), (3, 1), (523, 1), (5441, 1)] .empty .empty))
            (.node 102626893 2 [(2, 2), (3, 3), (17, 1), (55897, 1)]
              (.node 71527829 2 [(2, 2), (17881957, 1)] .empty .empty)
              .empty))))
      (.node 435491933 2 [(2, 2), (19, 1), (61, 1), (93937, 1)]
        (.node 176696617 17 [(2, 3), (3, 1), (1301, 1), (5659, 1)]
          (.node 132737329 17 [(2, 4), (3, 2), (921787, 1)]
            (.node 128649181 2 [(2, 2), (3, 1), (5, 1), (11, 1), (421, 1), (463, 1)]
              (.node 115148437 2 [(2, 2), (3, 1), (13, 1), (19, 1), (53, 1), (733, 1)] .empty .empty)
              (.node 131835937 15 [(2, 5), (3, 1), (43, 1), (109, 1), (293, 1)] .empty .empty))
            (.node 148370477 2 [(2, 2), (89, 1), (409, 1), (1019, 1)]
              (.node 143165989 2 [(2, 2), (3, 3), (7, 1), (19, 1), (9967, 1)] .empty .empty)
              (.node 159305989 2 [(2, 2), (3, 1), (3011, 1), (4409, 1)] .empty .empty)))
          (.node 222053833 23 [(2, 3), (3, 3), (7, 1), (11, 1), (13, 2), (79, 1)]
            (.node 195308941 2 [(2, 2), (3, 1), (5, 1), (37, 1), (87977, 1)]
              (.node 193181437 2 [(2, 2), (3, 4), (7, 1), (19, 1), (4483, 1)] .empty .empty)
              (.node 215184433 5 [(2, 4), (3, 1), (4483009, 1)] .empty .empty))
            (.node 393165229 2 [(2, 2), (3, 1), (32763769, 1)]
              (.node 242817937 5 [(2, 4), (3, 1), (17, 1), (337, 1), (883, 1)] .empty .empty)
              .empty)))
        (.node 1178973841 14 [(2, 4), (3, 1), (5, 1), (11, 1), (61, 1), (7321, 1)]
          (.node 836223097 10 [(2, 3), (3, 1), (34842629, 1)]
            (.node 567313249 7 [(2, 5), (3, 1), (19, 1), (311027, 1)]
              (.node 504513509 2 [(2, 2), (83, 1), (1519619, 1)] .empty .empty)
              (.node 786518869 2 [(2, 2), (3, 1), (47, 2), (29671, 1)] .empty .empty))
            (.node 941826433 10 [(2, 7), (3, 1), (2452673, 1)]
              (.node 887978461 7 [(2, 2), (3, 1), (5, 1), (14799641, 1)] .empty .empty)
              .empty))
          (.node 1969520317 2 [(2, 2), (3, 1), (19, 1), (8638247, 1)]
            (.node 1527468421 10 [(2, 2), (3, 1), (5, 1), (25457807, 1)]
              (.node 1452920737 13 [(2, 5), (3, 1), (37, 1), (409043, 1)] .empty .empty)
              (.node 1711235417 3 [(2, 3), (11, 1), (1747, 1), (11131, 1)] .empty .empty))
            (.node 2250148721 6 [(2, 4), (5, 1), (19, 1), (43, 1), (173, 1), (199, 1)]
              (.node 2028859933 2 [(2, 2), (3, 1), (11, 1), (71, 1), (216481, 1)] .empty .empty)
              .empty)))))))

private inductive VCert where
  | bad (v q : Nat)
  | sos (v e2 : Nat) (p1s : List (Nat × Nat)) (q3s : List Nat)

private inductive CertBST where
  | empty
  | node (c : VCert) (l r : CertBST)

private def certsBST : CertBST :=
  (.node (.bad 827936019 11)
  (.node (.sos 170953875 0 [(46, 15), (59, 24)] [3])
    (.node (.bad 52521875 127)
      (.node (.sos 22665187 0 [(3170, 1133)] [])
        (.node (.sos 14348907 0 [(756, 475)] [3])
          (.node (.sos 10503459 0 [(2, 1), (2, 1), (4, 1), (37, 2)] [3])
            (.node (.bad 8365427 191)
              (.node (.sos 7414875 0 [(471, 436)] [3]) .empty .empty)
              (.node (.sos 9393931 0 [(1945, 956)] []) .empty .empty))
            (.node (.bad 12977875 11)
              (.node (.sos 11697083 0 [(2324, 669)] []) .empty .empty)
              .empty))
          (.node (.bad 19034163 47)
            (.node (.bad 17373979 23)
              (.node (.sos 15813251 0 [(2811, 70)] []) .empty .empty)
              .empty)
            (.node (.sos 20796875 0 [(2388, 2167)] [])
              (.node (.sos 19487171 0 [(2634, 1675)] []) .empty .empty)
              .empty)))
        (.node (.bad 36264691 307)
          (.node (.sos 28934443 0 [(8, 5), (403, 12)] [])
            (.node (.sos 26730899 0 [(2, 1), (1633, 80)] [])
              (.node (.sos 24642171 0 [(1160, 153)] [3]) .empty .empty)
              .empty)
            (.node (.bad 33698267 1331)
              (.node (.sos 31255875 0 [(1294, 249)] [3]) .empty .empty)
              .empty))
          (.node (.sos 44738875 0 [(4, 1), (893, 720)] [])
            (.node (.sos 41781923 0 [(7, 2), (488, 395)] [])
              (.node (.sos 38958219 0 [(2, 1), (655, 62)] [3]) .empty .empty)
              .empty)
            (.node (.sos 51064811 0 [(5049, 200)] [])
              (.node (.sos 47832147 0 [(1630, 21)] [3]) .empty .empty)
              .empty))))
      (.node (.sos 107171875 0 [(5597, 4718)] [])
        (.node (.sos 77854483 0 [(6239, 46)] [])
          (.node (.sos 65450827 0 [(5300, 2153)] [])
            (.node (.sos 57960603 0 [(1793, 72)] [3])
              (.node (.sos 54439939 0 [(2, 1), (2267, 552)] []) .empty .empty)
              (.node (.bad 61629875 59) .empty .empty))
            (.node (.bad 73560059 179)
              (.node (.bad 69426531 11) .empty .empty)
              .empty))
          (.node (.sos 91733851 0 [(13, 10), (403, 90)] [])
            (.node (.bad 86938307 23)
              (.node (.sos 82312875 0 [(34, 11), (59, 10)] [3]) .empty .empty)
              .empty)
            (.node (.sos 101847563 0 [(7036, 1191)] [])
              (.node (.sos 96702579 0 [(2, 1), (1028, 133)] [3]) .empty .empty)
              .empty)))
        (.node (.sos 136590875 0 [(6397, 5232)] [])
          (.node (.bad 124251499 11)
            (.node (.sos 118370771 0 [(4, 1), (1447, 1178)] [])
              (.node (.sos 112678587 0 [(5, 4), (380, 91)] [3]) .empty .empty)
              .empty)
            (.node (.sos 130323843 0 [(8, 3), (285, 134)] [3])
              (.node (.sos 129140163 0 [(3, 2), (60, 31)] [3, 11]) .empty .empty)
              .empty))
          (.node (.bad 149721291 67)
            (.node (.bad 147008443 19)
              (.node (.sos 143055667 0 [(8455, 202)] []) .empty .empty)
              .empty)
            (.node (.bad 163667323 619)
              (.node (.sos 156590819 0 [(2, 1), (3920, 541)] []) .empty .empty)
              .empty)))))
    (.node (.sos 416832723 0 [(4578, 1483)] [3])
      (.node (.bad 286191179 67)
        (.node (.sos 228099131 0 [(7869, 7220)] [])
          (.node (.bad 202262003 11)
            (.node (.bad 186169411 2179)
              (.node (.bad 178453547 5591) .empty .empty)
              (.node (.bad 194104539 103) .empty .empty))
            (.node (.sos 219256227 0 [(3474, 335)] [3])
              (.node (.bad 210644875 499) .empty .empty)
              .empty))
          (.node (.bad 256047875 1259)
            (.node (.bad 246491883 23)
              (.node (.bad 237176659 67) .empty .empty)
              .empty)
            (.node (.sos 275894451 0 [(3795, 962)] [3])
              (.node (.bad 265847707 47) .empty .empty)
              .empty)))
        (.node (.sos 345025251 0 [(4050, 1663)] [3])
          (.node (.sos 318611987 0 [(11985, 3958)] [])
            (.node (.bad 307546875 11)
              (.node (.sos 296740963 0 [(12179, 206)] []) .empty .empty)
              .empty)
            (.node (.sos 341532099 0 [(2, 1), (25, 6), (70, 29)] [3])
              (.node (.sos 329939371 0 [(6, 5), (1286, 1025)] []) .empty .empty)
              .empty))
          (.node (.sos 377933067 0 [(28, 15), (125, 72)] [3])
            (.node (.bad 365525875 307)
              (.node (.sos 353393243 0 [(10299, 8404)] []) .empty .empty)
              .empty)
            (.node (.bad 403583419 523)
              (.node (.sos 390617891 0 [(11565, 7846)] []) .empty .empty)
              .empty))))
      (.node (.bad 616295051 11)
        (.node (.bad 517781627 103)
          (.node (.sos 472729139 0 [(2, 1), (17, 2), (330, 229)] [])
            (.node (.bad 444194947 11)
              (.node (.sos 430368875 0 [(13488, 5767)] []) .empty .empty)
              (.node (.sos 458314011 0 [(7, 2), (8, 3), (70, 41)] [3]) .empty .empty))
            (.node (.sos 502459875 0 [(4769, 2274)] [3])
              (.node (.sos 487443403 0 [(16, 5), (931, 24)] []) .empty .empty)
              .empty))
          (.node (.bad 565609283 239)
            (.node (.sos 549353259 0 [(2, 1), (2, 1), (2, 1), (494, 11)] [3])
              (.node (.bad 533411731 23) .empty .empty)
              .empty)
            (.node (.bad 599077107 151)
              (.node (.sos 582182875 0 [(55, 14), (218, 207)] []) .empty .empty)
              .empty)))
        (.node (.sos 714924299 0 [(2, 1), (4, 1), (2046, 139)] [])
          (.node (.sos 669921875 0 [(5, 2), (26, 5), (114, 59)] [])
            (.node (.bad 651714363 59)
              (.node (.bad 633839779 311) .empty .empty)
              .empty)
            (.node (.sos 707347971 0 [(5753, 2490)] [3])
              (.node (.bad 688465387 7103) .empty .empty)
              .empty))
          (.node (.sos 766060875 0 [(6501, 544)] [3])
            (.node (.sos 746142643 0 [(101, 10), (156, 109)] [])
              (.node (.sos 726572699 0 [(2, 1), (4, 1), (2031, 386)] []) .empty .empty)
              .empty)
            (.node (.bad 806954491 523)
              (.node (.sos 786330467 0 [(19530, 3427)] []) .empty .empty)
              .empty))))))
  (.node (.sos 2273930875 0 [(8, 7), (20, 7), (140, 53)] [])
    (.node (.bad 1386195875 11)
      (.node (.sos 1108717875 0 [(4, 1), (4, 1), (402, 227)] [3])
        (.node (.bad 961504803 103)
          (.node (.sos 893871739 0 [(2, 1), (4, 1), (15, 2), (145, 44)] [])
            (.node (.sos 870983875 0 [(18827, 9002)] [])
              (.node (.bad 849278123 7951) .empty .empty)
              (.node (.sos 893056347 0 [(6225, 3296)] [3]) .empty .empty))
            (.node (.bad 938313739 1543)
              (.node (.sos 915498611 0 [(64, 59), (242, 43)] []) .empty .empty)
              .empty))
          (.node (.sos 1033364331 0 [(51, 4), (124, 81)] [3])
            (.node (.sos 1009027027 0 [(16465, 15278)] [])
              (.node (.bad 985074875 23) .empty .empty)
              .empty)
            (.node (.bad 1083206683 11)
              (.node (.bad 1058089859 47) .empty .empty)
              .empty)))
        (.node (.bad 1242296875 1451)
          (.node (.bad 1162261467 1871)
            (.node (.bad 1160935651 2383)
              (.node (.sos 1134626507 0 [(17615, 16032)] []) .empty .empty)
              .empty)
            (.node (.bad 1214767763 67)
              (.node (.sos 1187648379 0 [(2, 1), (2693, 2438)] [3]) .empty .empty)
              .empty))
          (.node (.sos 1327373299 0 [(2, 1), (10920, 3673)] [])
            (.node (.sos 1298596571 0 [(8, 3), (2316, 1879)] [])
              (.node (.sos 1270238787 0 [(7210, 4311)] [3]) .empty .empty)
              .empty)
            (.node (.bad 1356572043 547)
              (.node (.bad 1350125107 7) .empty .empty)
              .empty))))
      (.node (.sos 1811386459 0 [(2, 1), (2, 1), (39, 10), (125, 82)] [])
        (.node (.sos 1605723211 0 [(4, 1), (6847, 588)] [])
          (.node (.bad 1509003523 919)
            (.node (.bad 1446731091 787)
              (.node (.sos 1416247867 0 [(6, 5), (2467, 2350)] []) .empty .empty)
              (.node (.sos 1477648619 0 [(2, 1), (5, 4), (1895, 114)] []) .empty .empty))
            (.node (.sos 1573037747 0 [(20238, 19415)] [])
              (.node (.bad 1540798875 67) .empty .empty)
              .empty))
          (.node (.bad 1706489875 67)
            (.node (.sos 1672446203 0 [(28816, 2421)] [])
              (.node (.bad 1638858339 23) .empty .empty)
              .empty)
            (.node (.sos 1775956931 0 [(29790, 731)] [])
              (.node (.bad 1740992427 11) .empty .empty)
              .empty)))
        (.node (.bad 2033901163 107)
          (.node (.bad 1920495907 71)
            (.node (.sos 1883652875 0 [(26628, 15257)] [])
              (.node (.sos 1847284083 0 [(8387, 5682)] [3]) .empty .empty)
              .empty)
            (.node (.sos 1995616979 0 [(2, 1), (23, 8), (577, 60)] [])
              (.node (.bad 1957816251 467) .empty .empty)
              .empty))
          (.node (.sos 2151685171 0 [(2981, 70)] [11])
            (.node (.bad 2111932187 83)
              (.node (.sos 2072671875 0 [(10281, 3074)] [3]) .empty .empty)
              .empty)
            (.node (.sos 2232681443 0 [(4, 1), (31, 4), (242, 93)] [])
              (.node (.sos 2191933899 0 [(2, 1), (3745, 3214)] [3]) .empty .empty)
              .empty)))))
    (.node (.sos 3422470843 0 [(41051, 5104)] [])
      (.node (.sos 2809189531 0 [(148, 87), (211, 56)] [])
        (.node (.bad 2532139147 23)
          (.node (.bad 2400721219 59)
            (.node (.sos 2357947691 0 [(30729, 15320)] [])
              (.node (.sos 2315685267 0 [(8130, 7909)] [3]) .empty .empty)
              (.node (.sos 2373046875 0 [(9129, 6964)] [3]) .empty .empty))
            (.node (.sos 2487813875 0 [(8, 3), (3786, 1645)] [])
              (.node (.sos 2444008923 0 [(17, 8), (545, 296)] [3]) .empty .empty)
              .empty))
          (.node (.sos 2668267603 0 [(23, 18), (1232, 215)] [])
            (.node (.bad 2622362939 11)
              (.node (.sos 2576987811 0 [(11958, 415)] [3]) .empty .empty)
              .empty)
            (.node (.bad 2761677827 103)
              (.node (.bad 2714704875 47) .empty .empty)
              .empty)))
        (.node (.sos 3105745579 0 [(2, 1), (10, 7), (1348, 517)] [])
          (.node (.sos 2954987875 0 [(38, 15), (931, 136)] [])
            (.node (.sos 2905841483 0 [(37164, 8471)] [])
              (.node (.sos 2857243059 0 [(2, 1), (2, 1), (6, 5), (317, 60)] [3]) .empty .empty)
              .empty)
            (.node (.sos 3054936851 0 [(30414, 24545)] [])
              (.node (.sos 3004685307 0 [(4, 1), (20, 13), (101, 84)] [3]) .empty .empty)
              .empty))
          (.node (.bad 3261545587 34327)
            (.node (.bad 3209046875 151)
              (.node (.bad 3157114563 11) .empty .empty)
              .empty)
            (.node (.sos 3368254499 0 [(2, 1), (20, 19), (625, 228)] [])
              (.node (.sos 3314613771 0 [(17, 10), (641, 250)] [3]) .empty .empty)
              .empty))))
      (.node (.bad 4119083227 67)
        (.node (.sos 3818360547 0 [(16, 1), (862, 287)] [3])
          (.node (.sos 3645153819 0 [(2, 1), (4978, 3965)] [3])
            (.node (.bad 3532642667 439)
              (.node (.sos 3477265875 0 [(12619, 5826)] [3]) .empty .empty)
              (.node (.sos 3588604291 0 [(123, 28), (314, 119)] []) .empty .empty))
            (.node (.bad 3760028875 11)
              (.node (.sos 3702294323 0 [(1462, 1167)] [23]) .empty .empty)
              .empty))
          (.node (.sos 3939040643 0 [(35834, 26181)] [])
            (.node (.sos 3936827539 0 [(2, 1), (4, 1), (4420, 1903)] [])
              (.node (.sos 3877292411 0 [(5, 2), (68, 23), (83, 78)] []) .empty .empty)
              .empty)
            (.node (.sos 4057719875 0 [(38538, 23317)] [])
              (.node (.sos 3996969003 0 [(13652, 5973)] [3]) .empty .empty)
              .empty)))
        (.node (.sos 4500297451 0 [(44764, 15695)] [])
          (.node (.bad 4306878883 103)
            (.node (.sos 4243659659 0 [(2, 1), (2, 1), (7, 2), (1265, 34)] [])
              (.node (.sos 4181062131 0 [(6, 5), (1545, 1192)] [3]) .empty .empty)
              .empty)
            (.node (.bad 4435194707 11)
              (.node (.sos 4370722875 0 [(13441, 7884)] [3]) .empty .empty)
              .empty))
          (.node (.sos 4699421875 0 [(8, 3), (4550, 3389)] [])
            (.node (.bad 4632407963 2111)
              (.node (.bad 4566034179 367) .empty .empty)
              .empty)
            (.node (.bad 4835382371 67)
              (.node (.bad 4767078987 911) .empty .empty)
              .empty)))))))

private inductive WitBST where
  | empty
  | node (v q : Nat) (l r : WitBST)

private def wits35kBST : WitBST :=
  (.node 6240321451 67
  (.node 4566034179 367
    (.node 3261545587 34327
      (.node 2761677827 103
        (.node 2622362939 11
          (.node 2532139147 23 .empty .empty)
          (.node 2714704875 47 .empty .empty))
        (.node 3209046875 151
          (.node 3157114563 11 .empty .empty)
          .empty))
      (.node 4119083227 67
        (.node 3760028875 11
          (.node 3532642667 439 .empty .empty)
          .empty)
        (.node 4435194707 11
          (.node 4306878883 103 .empty .empty)
          .empty)))
    (.node 5331859723 919
      (.node 4835382371 67
        (.node 4767078987 911
          (.node 4632407963 2111 .empty .empty)
          .empty)
        (.node 5186700891 11
          (.node 5115120067 131 .empty .empty)
          .empty))
      (.node 5706550403 46559
        (.node 5630252139 431
          (.node 5554637011 47 .empty .empty)
          .empty)
        (.node 6018636259 11
          (.node 5939574731 59 .empty .empty)
          .empty))))
  (.node 8132727331 167
    (.node 7200237491 271
      (.node 6676532387 439
        (.node 6341898051 179
          (.node 6260024107 27631 .empty .empty)
          (.node 6507781363 499 .empty .empty))
        (.node 7022735875 23
          (.node 6935089643 11 .empty .empty)
          .empty))
      (.node 7750636739 479
        (.node 7380705123 83
          (.node 7290099019 367 .empty .empty)
          .empty)
        (.node 8036054027 40163
          (.node 7940149875 11 .empty .empty)
          .empty)))
    (.node 9247776299 23
      (.node 8627738651 151
        (.node 8527173507 2903
          (.node 8230172859 3499 .empty .empty)
          .empty)
        (.node 9142439571 251
          (.node 9037905787 11 .empty .empty)
          .empty))
      (.node 9568634867 107
        (.node 9509900499 8719
          (.node 9353919043 64919 .empty .empty)
          .empty)
        (.node 9896830523 47
          (.node 9786611619 67 .empty .empty)
          .empty)))))

private def vec17 : ℕ → ℕ
  | 0 => 79228162515417540573127512065
  | 1 => 4723519404374268841985
  | 2 => 19347535480316936440516609
  | 3 => 19342813113834135531556864
  | 4 => 79228162514264619068537438209
  | 5 => 79228162515417259166887055360
  | 6 => 4722366764413358178304
  | 7 => 19342814267037115115110400
  | 8 => 4723519685917948248065
  | 9 => 79247510050897857578304278529
  | 10 => 19347536633519916024074240
  | 11 => 79247510050897576103310786560
  | 12 => 79247510049744936004961173504
  | 13 => 79247505328531093164962873345
  | 14 => 79228167236630820463205945344
  | 15 => 79247505327378171729058725889
  | 16 => 281543696191489
  | _ => 0

private def vec11 : ℕ → ℕ
  | 0 => 3599131035634557106248430806148785487095757694641533306480604458089470064537190296255232548883112791032228397064003414016594296515152277199960639420586541415661569
  | 1 => 34175792574734561318320347298712939145934940914893142237180349395912353061244076076261803722539008
  | 2 => 34175792574734561318320347298712939145934940914893142237180349395587834507585649349478647701962753
  | 3 => 11090678776483259438313656736572368989538323036064584621029217035292318874494860198604216777082283792423730992521141437865308192768
  | 4 => 3599131035634557106248430806148796577774534177900971620137341030424283810285491799521533230801435249517459619566495573914218713073464666764804485034873857312292864
  | 5 => 3599131035634557106248430806148796577774534177900971620137341030458459602860226360839853578100148083351102891924202018233371378798295663823636307108458094682701824
  | 6 => 3599131035634557106248430806148785487095757694641533306480604458123645857111924857573552896181825519553580000864523160417719278569875473917355487671842680495669249
  | 7 => 11090678776483259438313656736572334813745748301503266300681918322563797522891059678857815652100228744708459939246163398570207608833
  | 8 => 3599131035634557106248430806148796577774534177900971620137341030458459602860226360839853578100147978038811223367015320315343695127863344928540906559346840371724289
  | 9 => 3599131035634557106248430806148785487095757694641533306480604458089470064537190296255232548883112685719936728506816716098566612844395439751206812144692131084107776
  | 10 => 11090678776483259438313656736572334813745748301503266300681918322458485231222502492159897624416558636908118502272341070471917207553
  | _ => 0

-- Tail of Part23.lean: Part 3 (1828 < n < 35000) and Part 2 (35000 <= n < 3000000)

private def Q23 (n d : ℕ) : ℕ := 9 + 2 * (n - 2) ^ 2 + 2 * d ^ 2
private def M23 (n : ℕ) : ℕ := 9 + 2 * (n - 2) ^ 2

private lemma Q23_inj (n : ℕ) : Function.Injective (Q23 n) := by
  intro a b hab
  unfold Q23 at hab
  have hsq : a ^ 2 = b ^ 2 := by omega
  nlinarith

private lemma Q23_bounds {n d : ℕ} (hn : 4 ≤ n) (hd : d < n - 4) :
    M23 n ≤ Q23 n d ∧ Q23 n d < 2 * M23 n := by
  unfold Q23 M23
  constructor
  · omega
  · have hlt : d < n - 2 := by omega
    nlinarith

private lemma M23_mono {a b : ℕ} (h : a ≤ b) : M23 a ≤ M23 b := by
  unfold M23
  have : a - 2 ≤ b - 2 := by omega
  nlinarith

private lemma rhs_mono {a b : ℕ} (h : a ≤ b) :
    Nat.sqrt (a * a.sqrt) / 256 ≤ Nat.sqrt (b * b.sqrt) / 256 :=
  Nat.div_le_div_right (Nat.sqrt_le_sqrt (Nat.mul_le_mul h (Nat.sqrt_le_sqrt h)))

private lemma rhs_ge_of_sq_le {n rhs : ℕ} (hn : 1 ≤ n)
    (hs : (((256 * rhs) ^ 2 + n - 1) / n) ^ 2 ≤ n) :
    rhs ≤ Nat.sqrt (n * n.sqrt) / 256 := by
  have hs_le : ((256 * rhs) ^ 2 + n - 1) / n ≤ n.sqrt :=
    Nat.le_sqrt.mpr (by simpa [pow_two] using hs)
  have hmul : (256 * rhs) ^ 2 ≤ n * (((256 * rhs) ^ 2 + n - 1) / n) := by
    have hdiv := Nat.div_add_mod ((256 * rhs) ^ 2 + n - 1) n
    have hmod : ((256 * rhs) ^ 2 + n - 1) % n < n := Nat.mod_lt _ (by omega)
    omega
  have hsq : (256 * rhs) ^ 2 ≤ n * n.sqrt :=
    hmul.trans (Nat.mul_le_mul_left n hs_le)
  have hrt : 256 * rhs ≤ Nat.sqrt (n * n.sqrt) :=
    Nat.le_sqrt.mpr (by simpa [pow_two] using hsq)
  omega

private lemma pow_mod8_eq3_23 {b k : ℕ} (h : b ^ k % 8 = 3) :
    k % 2 = 1 ∧ b % 8 = 3 := by
  have hodd_b : b % 2 = 1 := by
    by_contra hb
    have hb2 : 2 ∣ b := by omega
    have hk0 : k ≠ 0 := by intro hk0; subst hk0; simp at h
    have := dvd_pow hb2 hk0; omega
  have hsq : b ^ 2 % 8 = 1 := by
    rw [pow_two, Nat.mul_mod]
    have hlt : b % 8 < 8 := Nat.mod_lt _ (by decide)
    have hpar : (b % 8) % 2 = 1 := by omega
    generalize hr : b % 8 = r at hlt hpar ⊢
    interval_cases r <;> omega
  have hpow : ∀ m : ℕ, b ^ (2 * m) % 8 = 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, Nat.mul_mod, ih, hsq]
  have hodd_k : k % 2 = 1 := by
    by_contra hk
    have heven : k = 2 * (k / 2) := by omega
    rw [heven, hpow] at h; omega
  refine ⟨hodd_k, ?_⟩
  have hk' : k = 2 * (k / 2) + 1 := by omega
  rw [hk', pow_succ, Nat.mul_mod, hpow, one_mul, Nat.mod_mod] at h
  exact h

private lemma pow_odd_mod8_eq3 {b m : ℕ} (hb : b % 8 = 3) (hm : m % 2 = 1) :
    b ^ m % 8 = 3 := by
  have hsq : b ^ 2 % 8 = 1 := by rw [pow_two, Nat.mul_mod, hb]
  have hpow : ∀ r : ℕ, b ^ (2 * r) % 8 = 1 := by
    intro r; induction r with
    | zero => simp
    | succ r ih => rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, Nat.mul_mod, ih, hsq]
  rw [show m = 2 * (m / 2) + 1 by omega, pow_succ, Nat.mul_mod, hpow, one_mul, Nat.mod_mod, hb]

-- Any odd power b^k < 18 + 4 * 3000000^2 with b % 8 = 3 reduces to k in [3,5,7,11,13,17,19,23,29]
private lemma odd_pow_reduce_le3M {b k : ℕ} (hb : b % 8 = 3) (hk3 : 3 ≤ k) (hkodd : k % 2 = 1)
    (hlt : b ^ k < 18 + 4 * 3000000 ^ 2) :
    (∃ u : ℕ, (8 * u + 3) ^ 3 = b ^ k) ∨
    (∃ u < 66, (8 * u + 3) ^ 5 = b ^ k) ∨
    (∃ u < 12, (8 * u + 3) ^ 7 = b ^ k) ∨
    (∃ u < 3, (8 * u + 3) ^ 11 = b ^ k) ∨
    (∃ u < 3, (8 * u + 3) ^ 13 = b ^ k) ∨
    (∃ u < 3, (8 * u + 3) ^ 17 = b ^ k) ∨
    (∃ u < 3, (8 * u + 3) ^ 19 = b ^ k) ∨
    (∃ u < 3, (8 * u + 3) ^ 23 = b ^ k) ∨
    (∃ u < 3, (8 * u + 3) ^ 29 = b ^ k) := by
  have hb3 : 3 ≤ b := by omega
  have hk_le : k ≤ 29 := by
    by_contra hgt
    have h31 : 31 ≤ k := by omega
    have h1 : 3 ^ 31 ≤ b ^ k :=
      (Nat.pow_le_pow_right (by decide) h31).trans (Nat.pow_le_pow_left hb3 k)
    have h2 : 18 + 4 * 3000000 ^ 2 ≤ 3 ^ 31 := by decide
    omega
  have hu_eq : 8 * (b / 8) + 3 = b := by omega
  have hlt_pow : ∀ (e lim : ℕ), k = e → 18 + 4 * 3000000 ^ 2 ≤ (8 * lim + 3) ^ e → b / 8 < lim := by
    intro e lim hke hlim
    rw [hke] at hlt
    by_contra hge
    have hle : 8 * lim + 3 ≤ b := by omega
    have := Nat.pow_le_pow_left hle e
    omega
  interval_cases k
  · left; exact ⟨b / 8, by rw [hu_eq]⟩
  · omega
  · right; left; exact ⟨b / 8, hlt_pow 5 66 rfl (by decide), by rw [hu_eq]⟩
  · omega
  · right; right; left; exact ⟨b / 8, hlt_pow 7 12 rfl (by decide), by rw [hu_eq]⟩
  · omega
  · left
    have h8 : b ^ 3 % 8 = 3 := pow_odd_mod8_eq3 hb (by decide)
    refine ⟨b ^ 3 / 8, ?_⟩
    rw [show 8 * (b ^ 3 / 8) + 3 = b ^ 3 by omega, ← pow_mul]
  · omega
  · right; right; right; left; exact ⟨b / 8, hlt_pow 11 3 rfl (by decide), by rw [hu_eq]⟩
  · omega
  · right; right; right; right; left; exact ⟨b / 8, hlt_pow 13 3 rfl (by decide), by rw [hu_eq]⟩
  · omega
  · left
    have h8 : b ^ 5 % 8 = 3 := pow_odd_mod8_eq3 hb (by decide)
    refine ⟨b ^ 5 / 8, ?_⟩
    rw [show 8 * (b ^ 5 / 8) + 3 = b ^ 5 by omega, ← pow_mul]
  · omega
  · right; right; right; right; right; left; exact ⟨b / 8, hlt_pow 17 3 rfl (by decide), by rw [hu_eq]⟩
  · omega
  · right; right; right; right; right; right; left; exact ⟨b / 8, hlt_pow 19 3 rfl (by decide), by rw [hu_eq]⟩
  · omega
  · left
    have h8 : b ^ 7 % 8 = 3 := pow_odd_mod8_eq3 hb (by decide)
    refine ⟨b ^ 7 / 8, ?_⟩
    rw [show 8 * (b ^ 7 / 8) + 3 = b ^ 7 by omega, ← pow_mul]
  · omega
  · right; right; right; right; right; right; right; left; exact ⟨b / 8, hlt_pow 23 3 rfl (by decide), by rw [hu_eq]⟩
  · omega
  · right; left
    have h8 : b ^ 5 % 8 = 3 := pow_odd_mod8_eq3 hb (by decide)
    have hlt5 : (b ^ 5) ^ 5 < 18 + 4 * 3000000 ^ 2 := by rwa [← pow_mul]
    have hlim : 18 + 4 * 3000000 ^ 2 ≤ (8 * 66 + 3) ^ 5 := by decide
    have hb5_lt : b ^ 5 / 8 < 66 := by
      by_contra hge
      have hle : 8 * 66 + 3 ≤ b ^ 5 := by omega
      have := Nat.pow_le_pow_left hle 5
      omega
    refine ⟨b ^ 5 / 8, hb5_lt, ?_⟩
    rw [show 8 * (b ^ 5 / 8) + 3 = b ^ 5 by omega, ← pow_mul]
  · omega
  · left
    have h8 : b ^ 9 % 8 = 3 := pow_odd_mod8_eq3 hb (by decide)
    refine ⟨b ^ 9 / 8, ?_⟩
    rw [show 8 * (b ^ 9 / 8) + 3 = b ^ 9 by omega, ← pow_mul]
  · omega
  · right; right; right; right; right; right; right; right; exact ⟨b / 8, hlt_pow 29 3 rfl (by decide), by rw [hu_eq]⟩

-- ======================== PART 3: PrattBST + CertBST + CountTrie ========================

private def PrattBST.mem (q : ℕ) : PrattBST → Bool
  | .empty => false
  | .node p _ _ l r =>
    if q == p then true
    else if q < p then l.mem q
    else r.mem q

private def listProdPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: rest => x.1 ^ x.2 * listProdPow rest

private lemma listProdPow_eq (fs : List (ℕ × ℕ)) :
    listProdPow fs = (fs.map fun x => x.1 ^ x.2).prod := by
  induction fs with
  | nil => rfl
  | cons x rest ih => simp [listProdPow, ih]

private def checkPrattNode (root : PrattBST) (p g : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  3 ≤ p && p < 4294967296 &&
  listProdPow fs == p - 1 &&
  fs.all (fun x => 2 ≤ x.1 && x.1 < p && (trialPrime x.1 || root.mem x.1)) &&
  modPow g (p - 1) p == 1 &&
  fs.all (fun x => modPow g ((p - 1) / x.1) p != 1)

private def PrattBST.checkAll (root : PrattBST) : PrattBST → Bool
  | .empty => true
  | .node p g fs l r =>
    checkPrattNode root p g fs && PrattBST.checkAll root l && PrattBST.checkAll root r

private def PrattBST.left : PrattBST → PrattBST
  | .empty => .empty
  | .node _ _ _ l _ => l

private def PrattBST.right : PrattBST → PrattBST
  | .empty => .empty
  | .node _ _ _ _ r => r

private def PrattBST.checkTop2 (root : PrattBST) : PrattBST → Bool
  | .empty => true
  | .node p g fs l r =>
    checkPrattNode root p g fs &&
    (match l with | .empty => true | .node pl gl fsl _ _ => checkPrattNode root pl gl fsl) &&
    (match r with | .empty => true | .node pr gr fsr _ _ => checkPrattNode root pr gr fsr)

private lemma PrattBST.checkAll_of_parts (root t : PrattBST)
    (htop : PrattBST.checkTop2 root t = true)
    (hll : PrattBST.checkAll root t.left.left = true)
    (hlr : PrattBST.checkAll root t.left.right = true)
    (hrl : PrattBST.checkAll root t.right.left = true)
    (hrr : PrattBST.checkAll root t.right.right = true) :
    PrattBST.checkAll root t = true := by
  cases t with
  | empty => rfl
  | node p g fs l r =>
    cases l <;> cases r <;>
      simp_all [PrattBST.checkAll, PrattBST.checkTop2, PrattBST.left, PrattBST.right]

private lemma pratt_top : PrattBST.checkTop2 prattBST prattBST = true := by decide
private lemma pratt_ll : PrattBST.checkAll prattBST prattBST.left.left = true := by decide
private lemma pratt_lr : PrattBST.checkAll prattBST prattBST.left.right = true := by decide
private lemma pratt_rl : PrattBST.checkAll prattBST prattBST.right.left = true := by decide
private lemma pratt_rr : PrattBST.checkAll prattBST prattBST.right.right = true := by decide

private lemma prattBST_valid : PrattBST.checkAll prattBST prattBST = true :=
  PrattBST.checkAll_of_parts prattBST prattBST pratt_top pratt_ll pratt_lr pratt_rl pratt_rr

private lemma PrattBST.mem_implies_node {root : PrattBST} :
    ∀ (t : PrattBST) {q : ℕ}, PrattBST.checkAll root t = true → t.mem q = true →
      ∃ g fs, checkPrattNode root q g fs = true
  | .empty, _, _, hm => by simp [PrattBST.mem] at hm
  | .node p g fs l r, q, hchk, hm => by
    simp only [PrattBST.checkAll, Bool.and_eq_true] at hchk
    simp only [PrattBST.mem] at hm
    by_cases hqp : (q == p) = true
    · have heq : q = p := by simpa using hqp
      subst heq; exact ⟨g, fs, hchk.1.1⟩
    · rw [if_neg hqp] at hm
      split_ifs at hm
      · exact PrattBST.mem_implies_node l hchk.1.2 hm
      · exact PrattBST.mem_implies_node r hchk.2 hm

private lemma PrattBST.prime_of_mem {root : PrattBST} (hchk : PrattBST.checkAll root root = true) :
    ∀ p : ℕ, root.mem p = true → p.Prime := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hm
    obtain ⟨g, fs, hnode⟩ := PrattBST.mem_implies_node root hchk hm
    unfold checkPrattNode at hnode
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne] at hnode
    obtain ⟨⟨⟨⟨⟨hp3, hp32⟩, hprod⟩, hfs⟩, hpow⟩, hneq⟩ := hnode
    rw [listProdPow_eq] at hprod
    have hpm1_lt : p - 1 < 2 ^ 32 := by omega
    apply prime_of_pratt hp3 fs hprod
    · intro x hx
      obtain ⟨⟨_, hltp⟩, ht | hr⟩ := hfs x hx
      · exact prime_of_trialPrime ht
      · exact ih x.1 hltp hr
    · rwa [modPow_eq hpm1_lt] at hpow
    · intro x hx
      have hdiv_lt : (p - 1) / x.1 < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hpm1_lt
      have h1 := hneq x hx
      rwa [modPow_eq hdiv_lt] at h1

private def isCertPrime (p : ℕ) : Bool :=
  trialPrime p || prattBST.mem p

private lemma prime_of_isCertPrime {p : ℕ} (h : isCertPrime p = true) : p.Prime := by
  unfold isCertPrime at h
  simp only [Bool.or_eq_true] at h
  rcases h with ht | hm
  · exact prime_of_trialPrime ht
  · exact PrattBST.prime_of_mem prattBST_valid p hm

private def absSub (r s : ℕ) : ℕ := if r ≤ s then s - r else r - s

private lemma absSub_comm (r s : ℕ) : absSub r s = absSub s r := by
  unfold absSub; split_ifs <;> omega

private def stepTwoList (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (L.map fun ab => normPair (ab.1 + ab.2) (absSub ab.1 ab.2)).eraseDups

private def stepPrime1List (xy : ℕ × ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (L.flatMap fun ab =>
    [normPair (ab.1 * xy.1 + ab.2 * xy.2) (absSub (ab.1 * xy.2) (ab.2 * xy.1)),
     normPair (absSub (ab.1 * xy.1) (ab.2 * xy.2)) (ab.1 * xy.2 + ab.2 * xy.1)]).eraseDups

private def repsP1 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(1, 0)]
  | xy :: rest => stepPrime1List xy (repsP1 rest)

private def repsTwo : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | e + 1, L => stepTwoList (repsTwo e L)

private def repsQ3 : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], L => L
  | q :: rest, L => (repsQ3 rest L).map fun ab => (ab.1 * q, ab.2 * q)

private def allReps (e2 : ℕ) (p1s : List (ℕ × ℕ)) (q3s : List ℕ) : List (ℕ × ℕ) :=
  repsQ3 q3s (repsTwo e2 (repsP1 p1s))

private def listProdSq : List ℕ → ℕ
  | [] => 1
  | q :: rest => q * q * listProdSq rest

private def listProdP1 : List (ℕ × ℕ) → ℕ
  | [] => 1
  | xy :: rest => (xy.1 * xy.1 + xy.2 * xy.2) * listProdP1 rest

private def facProd (e2 : ℕ) (p1s : List (ℕ × ℕ)) (q3s : List ℕ) : ℕ :=
  listProdSq q3s * (2 ^ e2 * listProdP1 p1s)

private lemma listProdSq_eq (qs : List ℕ) :
    listProdSq qs = (qs.map fun q => q ^ 2).prod := by
  induction qs with
  | nil => rfl
  | cons q rest ih => simp [listProdSq, pow_two, ih]

private lemma listProdP1_eq (p1s : List (ℕ × ℕ)) :
    listProdP1 p1s = (p1s.map fun xy => xy.1 ^ 2 + xy.2 ^ 2).prod := by
  induction p1s with
  | nil => rfl
  | cons xy rest ih => simp [listProdP1, pow_two, ih]

private lemma mem_repsP1 : ∀ (p1s : List (ℕ × ℕ)),
    (∀ xy ∈ p1s, (xy.1 ^ 2 + xy.2 ^ 2).Prime) →
    ∀ u d : ℕ, u ^ 2 + d ^ 2 = (p1s.map fun xy => xy.1 ^ 2 + xy.2 ^ 2).prod →
      normPair u d ∈ repsP1 p1s
  | [], _, u, d, h => by
    simp only [List.map_nil, List.prod_nil] at h
    have hu : u ≤ 1 := by nlinarith
    have hd : d ≤ 1 := by nlinarith
    unfold repsP1 normPair
    interval_cases u <;> interval_cases d <;> simp at h ⊢
  | xy :: rest, hp, u, d, h => by
    simp only [List.map_cons, List.prod_cons] at h
    have hxy : (xy.1 ^ 2 + xy.2 ^ 2).Prime := hp xy List.mem_cons_self
    obtain ⟨a, b, hab, hcases⟩ := step_prime1_sos hxy h
    have hrec : normPair a b ∈ repsP1 rest :=
      mem_repsP1 rest (fun z hz => hp z (List.mem_cons_of_mem xy hz)) a b hab
    unfold repsP1 stepPrime1List
    rw [List.mem_eraseDups, List.mem_flatMap]
    refine ⟨normPair a b, hrec, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    by_cases hle : a ≤ b
    · have hnp : normPair a b = (b, a) := by unfold normPair; simp [hle]
      rw [hnp]
      rcases hcases with h1 | h2
      · right
        rw [h1, normPair_symm]
        congr 1
        · rw [absSub_comm]; rfl
        · rw [add_comm]
      · left
        rw [h2, normPair_symm]
        congr 1
        · rw [add_comm]
        · rw [absSub_comm]; rfl
    · have hnp : normPair a b = (a, b) := by unfold normPair; simp [hle]
      rw [hnp]
      rcases hcases with h1 | h2
      · left; exact h1
      · right; exact h2

private lemma mem_repsTwo : ∀ (e : ℕ) (L : List (ℕ × ℕ)) (m : ℕ),
    (∀ u d : ℕ, u ^ 2 + d ^ 2 = m → normPair u d ∈ L) →
    ∀ u d : ℕ, u ^ 2 + d ^ 2 = 2 ^ e * m → normPair u d ∈ repsTwo e L
  | 0, L, m, hL, u, d, h => by
    simp only [pow_zero, one_mul] at h
    exact hL u d h
  | e + 1, L, m, hL, u, d, h => by
    have h2 : u ^ 2 + d ^ 2 = 2 * (2 ^ e * m) := by
      rw [pow_succ' 2 e] at h; linarith
    obtain ⟨a, b, hab, hnp⟩ := step_two_sos h2
    have hrec : normPair a b ∈ repsTwo e L := mem_repsTwo e L m hL a b hab
    unfold repsTwo stepTwoList
    rw [List.mem_eraseDups, List.mem_map]
    refine ⟨normPair a b, hrec, ?_⟩
    by_cases hle : a ≤ b
    · have h1 : normPair a b = (b, a) := by unfold normPair; simp [hle]
      rw [h1, hnp, add_comm b a, absSub_comm b a]; rfl
    · have h1 : normPair a b = (a, b) := by unfold normPair; simp [hle]
      rw [h1, hnp]; rfl

private lemma mem_repsQ3 : ∀ (q3s : List ℕ) (L : List (ℕ × ℕ)) (m : ℕ),
    (∀ q ∈ q3s, q.Prime ∧ q % 4 = 3) →
    (∀ u d : ℕ, u ^ 2 + d ^ 2 = m → normPair u d ∈ L) →
    ∀ u d : ℕ, u ^ 2 + d ^ 2 = (q3s.map fun q => q ^ 2).prod * m →
      normPair u d ∈ repsQ3 q3s L
  | [], L, m, _, hL, u, d, h => by
    simp only [List.map_nil, List.prod_nil, one_mul] at h
    exact hL u d h
  | q :: rest, L, m, hq, hL, u, d, h => by
    simp only [List.map_cons, List.prod_cons] at h
    have ⟨hqp, hq4⟩ := hq q List.mem_cons_self
    have hdvd : q ∣ u ^ 2 + d ^ 2 := by
      rw [h]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self q two_ne_zero) _) m
    obtain ⟨⟨u', rfl⟩, ⟨d', rfl⟩⟩ := prime_mod4_eq3_dvd_sq_add_sq hqp hq4 hdvd
    have hsub : u' ^ 2 + d' ^ 2 = (rest.map fun r => r ^ 2).prod * m := by
      have h1 : q ^ 2 * (u' ^ 2 + d' ^ 2) = q ^ 2 * ((rest.map fun r => r ^ 2).prod * m) := by
        nlinarith
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hqp.pos 2) h1
    have hrec : normPair u' d' ∈ repsQ3 rest L :=
      mem_repsQ3 rest L m (fun r hr => hq r (List.mem_cons_of_mem q hr)) hL u' d' hsub
    unfold repsQ3
    rw [List.mem_map]
    refine ⟨normPair u' d', hrec, ?_⟩
    unfold normPair
    have hpos : 0 < q := hqp.pos
    by_cases hle : u' ≤ d'
    · have hle' : q * u' ≤ q * d' := Nat.mul_le_mul_left q hle
      simp only [hle, hle', ↓reduceIte, Prod.mk.injEq]
      exact ⟨mul_comm d' q, mul_comm u' q⟩
    · have hgt : d' < u' := by omega
      have hgt' : q * d' < q * u' := Nat.mul_lt_mul_of_pos_left hgt hpos
      have hle' : ¬ q * u' ≤ q * d' := by omega
      simp only [hle, hle', ↓reduceIte, Prod.mk.injEq]
      exact ⟨mul_comm u' q, mul_comm d' q⟩

private lemma mem_allReps {e2 : ℕ} {p1s : List (ℕ × ℕ)} {q3s : List ℕ} {u d : ℕ}
    (hp1 : ∀ xy ∈ p1s, (xy.1 ^ 2 + xy.2 ^ 2).Prime)
    (hq3 : ∀ q ∈ q3s, q.Prime ∧ q % 4 = 3)
    (h : u ^ 2 + d ^ 2 = facProd e2 p1s q3s) :
    normPair u d ∈ allReps e2 p1s q3s := by
  unfold facProd at h
  rw [listProdSq_eq, listProdP1_eq] at h
  exact mem_repsQ3 q3s _ _ hq3 (mem_repsTwo e2 _ _ (mem_repsP1 p1s hp1)) u d h

private def VCert.val : VCert → ℕ
  | .bad v _ => v
  | .sos v _ _ _ => v

private def CertBST.mem (v : ℕ) : CertBST → Bool
  | .empty => false
  | .node c l r =>
    if v == c.val then true
    else if v < c.val then l.mem v
    else r.mem v

private def CertBST.toList : CertBST → List VCert
  | .empty => []
  | .node c l r => c :: (l.toList ++ r.toList)

private lemma CertBST.mem_toList_of_mem : ∀ (t : CertBST) {v : ℕ},
    t.mem v = true → ∃ c ∈ t.toList, c.val = v
  | .empty, _, hm => by simp [CertBST.mem] at hm
  | .node c l r, v, hm => by
    simp only [CertBST.mem] at hm
    by_cases hvc : (v == c.val) = true
    · have heq : v = c.val := by simpa using hvc
      exact ⟨c, by simp [CertBST.toList], heq.symm⟩
    · rw [if_neg hvc] at hm
      split_ifs at hm
      · obtain ⟨c', hc', hv⟩ := CertBST.mem_toList_of_mem l hm
        exact ⟨c', by simp [CertBST.toList, hc'], hv⟩
      · obtain ⟨c', hc', hv⟩ := CertBST.mem_toList_of_mem r hm
        exact ⟨c', by simp [CertBST.toList, hc'], hv⟩

private def checkVCert : VCert → Bool
  | .bad v q =>
    q % 4 == 3 && 9 ≤ v && (v - 9) % 2 == 0 &&
    ((v - 9) / 2) % q == 0 && Nat.gcd q (((v - 9) / 2) / q) == 1
  | .sos v e2 p1s q3s =>
    9 ≤ v && (v - 9) % 2 == 0 &&
    facProd e2 p1s q3s == (v - 9) / 2 &&
    p1s.all (fun xy => isCertPrime (xy.1 * xy.1 + xy.2 * xy.2)) &&
    q3s.all (fun q => isCertPrime q && q % 4 == 3)

private def CertBST.checkAll : CertBST → Bool
  | .empty => true
  | .node c l r => checkVCert c && l.checkAll && r.checkAll

private lemma CertBST.checkAll_toList : ∀ (t : CertBST),
    t.checkAll = true → ∀ c ∈ t.toList, checkVCert c = true
  | .empty, _, _, hc => by simp [CertBST.toList] at hc
  | .node c l r, h, x, hx => by
    simp only [CertBST.checkAll, Bool.and_eq_true] at h
    simp only [CertBST.toList, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hl | hr
    · exact h.1.1
    · exact CertBST.checkAll_toList l h.1.2 x hl
    · exact CertBST.checkAll_toList r h.2 x hr

private def hitsOfCert : VCert → List (ℕ × ℕ)
  | .bad _ _ => []
  | .sos _ e2 p1s q3s =>
    (allReps e2 p1s q3s).filter fun ab => 1827 ≤ ab.1 && ab.1 < 34998 && ab.2 + 2 < ab.1

private inductive CountTrie where
  | empty
  | leaf (cnt : ℕ)
  | branch (l r : CountTrie)

private def CountTrie.single : ℕ → ℕ → CountTrie
  | 0, _ => .leaf 1
  | d + 1, u =>
    if u % 2 == 0 then .branch (CountTrie.single d (u / 2)) .empty
    else .branch .empty (CountTrie.single d (u / 2))

private def CountTrie.add : CountTrie → CountTrie → CountTrie
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (a + b)
  | .branch l1 r1, .branch l2 r2 => .branch (l1.add l2) (r1.add r2)
  | t, _ => t

private def CountTrie.get : ℕ → ℕ → CountTrie → ℕ
  | _, _, .empty => 0
  | _, _, .leaf c => c
  | 0, _, .branch _ _ => 0
  | d + 1, u, .branch l r =>
    if u % 2 == 0 then l.get d (u / 2) else r.get d (u / 2)

private inductive CountTrie.WF : ℕ → CountTrie → Prop
  | empty (d : ℕ) : CountTrie.WF d .empty
  | leaf (c : ℕ) : CountTrie.WF 0 (.leaf c)
  | branch {d : ℕ} {l r : CountTrie} :
      CountTrie.WF d l → CountTrie.WF d r → CountTrie.WF (d + 1) (.branch l r)

private lemma CountTrie.wf_single : ∀ (d u : ℕ), CountTrie.WF d (CountTrie.single d u)
  | 0, _ => .leaf 1
  | d + 1, u => by
    unfold CountTrie.single
    split_ifs
    · exact .branch (CountTrie.wf_single d (u / 2)) (.empty d)
    · exact .branch (.empty d) (CountTrie.wf_single d (u / 2))

private lemma CountTrie.wf_add {d : ℕ} {t1 t2 : CountTrie}
    (h1 : t1.WF d) (h2 : t2.WF d) : (t1.add t2).WF d := by
  induction h1 generalizing t2 with
  | empty _ => exact h2
  | leaf a =>
    cases h2 with
    | empty _ => exact .leaf a
    | leaf b => exact .leaf (a + b)
  | branch hl1 hr1 ihl ihr =>
    cases h2 with
    | empty _ => exact .branch hl1 hr1
    | branch hl2 hr2 => exact .branch (ihl hl2) (ihr hr2)

private lemma CountTrie.get_add {d : ℕ} {t1 t2 : CountTrie}
    (h1 : t1.WF d) (h2 : t2.WF d) :
    ∀ u : ℕ, (t1.add t2).get d u = t1.get d u + t2.get d u := by
  induction h1 generalizing t2 with
  | empty _ => intro u; simp [CountTrie.add, CountTrie.get]
  | leaf a =>
    intro u
    cases h2 with
    | empty _ => simp [CountTrie.add, CountTrie.get]
    | leaf b => simp [CountTrie.add, CountTrie.get]
  | branch hl1 hr1 ihl ihr =>
    intro u
    cases h2 with
    | empty _ => simp [CountTrie.add, CountTrie.get]
    | branch hl2 hr2 =>
      unfold CountTrie.add CountTrie.get
      split_ifs
      · exact ihl hl2 (u / 2)
      · exact ihr hr2 (u / 2)

private lemma CountTrie.get_single : ∀ (d x u : ℕ), x < 2 ^ d → u < 2 ^ d →
    (CountTrie.single d x).get d u = if u == x then 1 else 0
  | 0, x, u, hx, hu => by
    have hx0 : x = 0 := by simp at hx; omega
    have hu0 : u = 0 := by simp at hu; omega
    subst hx0 hu0; rfl
  | d + 1, x, u, hx, hu => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hx' : x / 2 < 2 ^ d := by omega
    have hu' : u / 2 < 2 ^ d := by omega
    unfold CountTrie.single
    cases hxm : (x % 2 == 0) <;> cases hum : (u % 2 == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, CountTrie.get, hum]
      rw [CountTrie.get_single d (x / 2) (u / 2) hx' hu']
      have hxm' : x % 2 = 1 := by
        have : x % 2 ≠ 0 := by simpa using hxm
        omega
      have hum' : u % 2 = 1 := by
        have : u % 2 ≠ 0 := by simpa using hum
        omega
      by_cases heq : u / 2 = x / 2
      · have : u = x := by omega
        simp [this]
      · have : u ≠ x := by omega
        simp [heq, this]
    · simp only [Bool.false_eq_true, ↓reduceIte, CountTrie.get, hum]
      have hxm' : x % 2 ≠ 0 := by simpa using hxm
      have hum' : u % 2 = 0 := by simpa using hum
      have : u ≠ x := by omega
      simp [this]
    · simp only [↓reduceIte, CountTrie.get, hum, Bool.false_eq_true]
      have hxm' : x % 2 = 0 := by simpa using hxm
      have hum' : u % 2 ≠ 0 := by simpa using hum
      have : u ≠ x := by omega
      simp [this]
    · simp only [↓reduceIte, CountTrie.get, hum]
      rw [CountTrie.get_single d (x / 2) (u / 2) hx' hu']
      have hxm' : x % 2 = 0 := by simpa using hxm
      have hum' : u % 2 = 0 := by simpa using hum
      by_cases heq : u / 2 = x / 2
      · have : u = x := by omega
        simp [this]
      · have : u ≠ x := by omega
        simp [heq, this]

private def CountTrie.checkCap (val pow2 : ℕ) : CountTrie → Bool
  | .empty => true
  | .leaf c => c ≤ (if val < 13488 then 1 else 2)
  | .branch l r => l.checkCap val (2 * pow2) && r.checkCap (val + pow2) (2 * pow2)

private lemma CountTrie.get_le_of_checkCap {d : ℕ} {t : CountTrie} (hwf : t.WF d) :
    ∀ (val pow2 u : ℕ), u < 2 ^ d → t.checkCap val pow2 = true →
      t.get d u ≤ if val + u * pow2 < 13488 then 1 else 2 := by
  induction hwf with
  | empty _ =>
    intro val pow2 u _ _
    simp only [CountTrie.get]; split_ifs <;> omega
  | leaf c =>
    intro val pow2 u hu hchk
    have hu0 : u = 0 := by simp at hu; omega
    subst hu0
    simpa [CountTrie.checkCap, CountTrie.get] using hchk
  | @branch d l r hl hr ihl ihr =>
    intro val pow2 u hu hchk
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hu' : u / 2 < 2 ^ d := by omega
    unfold CountTrie.checkCap at hchk
    simp only [Bool.and_eq_true] at hchk
    unfold CountTrie.get
    by_cases hum : (u % 2 == 0) = true
    · rw [if_pos hum]
      have hum' : u % 2 = 0 := by simpa using hum
      have hval : val + (u / 2) * (2 * pow2) = val + u * pow2 := by
        have : 2 * (u / 2) = u := by omega
        calc val + (u / 2) * (2 * pow2) = val + (2 * (u / 2)) * pow2 := by ring
          _ = val + u * pow2 := by rw [this]
      rw [← hval]
      exact ihl val (2 * pow2) (u / 2) hu' hchk.1
    · rw [if_neg hum]
      have hum' : u % 2 = 1 := by
        have : u % 2 ≠ 0 := by simpa using hum
        omega
      have hval : (val + pow2) + (u / 2) * (2 * pow2) = val + u * pow2 := by
        have : 2 * (u / 2) + 1 = u := by omega
        calc (val + pow2) + (u / 2) * (2 * pow2) = val + (2 * (u / 2) + 1) * pow2 := by ring
          _ = val + u * pow2 := by rw [this]
      rw [← hval]
      exact ihr (val + pow2) (2 * pow2) (u / 2) hu' hchk.2

private def listToTrie : List ℕ → CountTrie
  | [] => .empty
  | x :: xs => (CountTrie.single 16 x).add (listToTrie xs)

private lemma wf_listToTrie : ∀ L : List ℕ, (listToTrie L).WF 16
  | [] => .empty 16
  | x :: xs => CountTrie.wf_add (CountTrie.wf_single 16 x) (wf_listToTrie xs)

private lemma get_listToTrie : ∀ (L : List ℕ), (∀ x ∈ L, x < 2 ^ 16) →
    ∀ u < 2 ^ 16, (listToTrie L).get 16 u = L.countP (· == u)
  | [], _, u, _ => rfl
  | x :: xs, hlt, u, hu => by
    unfold listToTrie
    rw [CountTrie.get_add (CountTrie.wf_single 16 x) (wf_listToTrie xs) u,
        CountTrie.get_single 16 x u (hlt x List.mem_cons_self) hu,
        get_listToTrie xs (fun y hy => hlt y (List.mem_cons_of_mem x hy)) u hu,
        List.countP_cons]
    by_cases hux : u = x
    · subst hux; simp [add_comm]
    · have h1 : (u == x) = false := by simp [hux]
      have h2 : (x == u) = false := by simp [Ne.symm hux]
      simp [h1, h2]

private def CertBST.toTrie : CertBST → CountTrie
  | .empty => .empty
  | .node c l r =>
    (listToTrie ((hitsOfCert c).map Prod.fst)).add (l.toTrie.add r.toTrie)

private lemma CertBST.wf_toTrie : ∀ t : CertBST, t.toTrie.WF 16
  | .empty => .empty 16
  | .node _ l r =>
    CountTrie.wf_add (wf_listToTrie _) (CountTrie.wf_add l.wf_toTrie r.wf_toTrie)

private lemma hitsOfCert_fst_lt (c : VCert) :
    ∀ x ∈ (hitsOfCert c).map Prod.fst, x < 2 ^ 16 := by
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨ab, hab, rfl⟩ := hx
  cases c with
  | bad _ _ => simp [hitsOfCert] at hab
  | sos _ e2 p1s q3s =>
    unfold hitsOfCert at hab
    rw [List.mem_filter] at hab
    have h2 := hab.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    omega

private lemma length_filter_fst (L : List (ℕ × ℕ)) (u : ℕ) :
    (L.filter (fun ab => ab.1 == u)).length = (L.map Prod.fst).countP (· == u) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.countP_cons]
    cases h : (a.1 == u) <;> simp [ih]

private lemma CertBST.get_toTrie : ∀ (t : CertBST) (u : ℕ), u < 2 ^ 16 →
    t.toTrie.get 16 u = ((t.toList.flatMap hitsOfCert).filter (fun ab => ab.1 == u)).length
  | .empty, u, _ => rfl
  | .node c l r, u, hu => by
    unfold CertBST.toTrie
    rw [CountTrie.get_add (wf_listToTrie _) (CountTrie.wf_add l.wf_toTrie r.wf_toTrie) u,
        CountTrie.get_add l.wf_toTrie r.wf_toTrie u,
        get_listToTrie _ (hitsOfCert_fst_lt c) u hu,
        CertBST.get_toTrie l u hu, CertBST.get_toTrie r u hu,
        ← length_filter_fst]
    simp [CertBST.toList, List.flatMap_append, List.filter_append, List.length_append]

private inductive BTree (α : Type) where
  | empty
  | leaf (x : α)
  | node (l r : BTree α)

private def BTree.all {α : Type} (p : α → Bool) : BTree α → Bool
  | .empty => true
  | .leaf x => p x
  | .node l r => l.all p && r.all p

private def BTree.toList {α : Type} : BTree α → List α
  | .empty => []
  | .leaf x => [x]
  | .node l r => l.toList ++ r.toList

private lemma BTree.all_toList {α : Type} {p : α → Bool} :
    ∀ (t : BTree α), t.all p = true → ∀ x ∈ t.toList, p x = true
  | .empty, _, _, hx => by simp [BTree.toList] at hx
  | .leaf a, h, x, hx => by
    simp only [BTree.toList, List.mem_singleton] at hx
    subst hx; exact h
  | .node l r, h, x, hx => by
    simp only [BTree.all, Bool.and_eq_true] at h
    simp only [BTree.toList, List.mem_append] at hx
    rcases hx with hl | hr
    · exact BTree.all_toList l h.1 x hl
    · exact BTree.all_toList r h.2 x hr

private def genCubesBTree : ℕ → ℕ → ℕ → ℕ → ℕ → BTree ℕ
  | 0, u, uHi, lo, hi =>
    if u < uHi then
      let b := 8 * u + 3
      let v := b * b * b
      if lo ≤ v && v < hi then .leaf v else .empty
    else .empty
  | d + 1, u, uHi, lo, hi =>
    let mid := u + (1 <<< d)
    let l := genCubesBTree d u uHi lo hi
    if mid < uHi then
      let r := genCubesBTree d mid uHi lo hi
      match l, r with
      | .empty, r => r
      | l, .empty => l
      | l, r => .node l r
    else l

private def genPowBTree (k : ℕ) : ℕ → ℕ → ℕ → ℕ → BTree ℕ
  | _, 0, _, _ => .empty
  | u, n + 1, lo, hi =>
    let b := 8 * u + 3
    let v := b ^ k
    let rest := genPowBTree k (u + 1) n lo hi
    if lo ≤ v && v < hi then
      match rest with
      | .empty => .leaf v
      | r => .node (.leaf v) r
    else rest

private def genSmallPowsTree (u3Lo u3Hi lo hi : ℕ) : BTree ℕ :=
  .node
    (genCubesBTree 11 u3Lo u3Hi lo hi)
    (.node
      (.node (genPowBTree 5 0 66 lo hi) (genPowBTree 7 0 12 lo hi))
      (.node
        (.node (genPowBTree 11 0 3 lo hi) (genPowBTree 13 0 3 lo hi))
        (.node
          (.node (genPowBTree 17 0 3 lo hi) (genPowBTree 19 0 3 lo hi))
          (.node (genPowBTree 23 0 3 lo hi) (genPowBTree 29 0 3 lo hi)))))

private lemma mem_genCubesBTree : ∀ (d u uHi lo hi k : ℕ),
    u ≤ k → k < u + 2 ^ d → k < uHi →
    lo ≤ (8 * k + 3) ^ 3 → (8 * k + 3) ^ 3 < hi →
    (8 * k + 3) ^ 3 ∈ (genCubesBTree d u uHi lo hi).toList
  | 0, u, uHi, lo, hi, k, hlo, hhi, hlt, hvl, hvh => by
    have hk : k = u := by simp at hhi; omega
    subst hk
    unfold genCubesBTree
    have hcube : (8 * k + 3) * (8 * k + 3) * (8 * k + 3) = (8 * k + 3) ^ 3 := by ring
    simp [hlt, hcube, hvl, hvh, BTree.toList]
  | d + 1, u, uHi, lo, hi, k, hlo, hhi, hlt, hvl, hvh => by
    unfold genCubesBTree
    have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [hsh]
    by_cases hmid : u + 2 ^ d < uHi
    · rw [if_pos hmid]
      by_cases hk : k < u + 2 ^ d
      · have hl := mem_genCubesBTree d u uHi lo hi k hlo hk hlt hvl hvh
        cases hltree : genCubesBTree d u uHi lo hi <;>
          cases hrtree : genCubesBTree d (u + 2 ^ d) uHi lo hi
        all_goals rw [hltree] at hl
        all_goals simp [BTree.toList] at hl ⊢
        all_goals tauto
      · have hr := mem_genCubesBTree d (u + 2 ^ d) uHi lo hi k (by omega) (by omega) hlt hvl hvh
        cases hltree : genCubesBTree d u uHi lo hi <;>
          cases hrtree : genCubesBTree d (u + 2 ^ d) uHi lo hi
        all_goals rw [hrtree] at hr
        all_goals simp [BTree.toList] at hr ⊢
        all_goals tauto
    · rw [if_neg hmid]
      exact mem_genCubesBTree d u uHi lo hi k hlo (by omega) hlt hvl hvh

private lemma mem_genPowBTree (e : ℕ) : ∀ (u n lo hi k : ℕ),
    u ≤ k → k < u + n → lo ≤ (8 * k + 3) ^ e → (8 * k + 3) ^ e < hi →
    (8 * k + 3) ^ e ∈ (genPowBTree e u n lo hi).toList
  | _, 0, _, _, _, hlo, hhi, _, _ => by omega
  | u, n + 1, lo, hi, k, hlo, hhi, hvl, hvh => by
    unfold genPowBTree
    by_cases hku : k = u
    · subst hku
      simp only [hvl, hvh, decide_true, Bool.and_self, ↓reduceIte]
      cases genPowBTree e (k + 1) n lo hi <;> simp [BTree.toList]
    · have hrec := mem_genPowBTree e (u + 1) n lo hi k (by omega) (by omega) hvl hvh
      dsimp only
      split_ifs
      · cases hr : genPowBTree e (u + 1) n lo hi
        · rw [hr] at hrec; simp [BTree.toList] at hrec
        · rw [hr] at hrec; simp [BTree.toList] at hrec ⊢; right; exact hrec
        · rw [hr] at hrec; simp [BTree.toList] at hrec ⊢; right; exact hrec
      · exact hrec

private lemma certsBST_valid : certsBST.checkAll = true := by decide

private lemma certsBST_cover :
    (genSmallPowsTree 24 212 (M23 1829) (2 * M23 34999)).all (fun v => certsBST.mem v) = true := by
  decide

private lemma certsBST_hits_ok : certsBST.toTrie.checkCap 0 1 = true := by decide

private lemma mem_genSmallPowsTree {b k : ℕ} (hb : b % 8 = 3) (hk3 : 3 ≤ k) (hkodd : k % 2 = 1)
    (hlo : M23 1829 ≤ b ^ k) (hhi : b ^ k < 2 * M23 34999) :
    b ^ k ∈ (genSmallPowsTree 24 212 (M23 1829) (2 * M23 34999)).toList := by
  have hlt3M : b ^ k < 18 + 4 * 3000000 ^ 2 := by
    have : 2 * M23 34999 ≤ 18 + 4 * 3000000 ^ 2 := by decide
    omega
  unfold genSmallPowsTree
  simp only [BTree.toList, List.mem_append]
  rcases odd_pow_reduce_le3M hb hk3 hkodd hlt3M with
    ⟨u, hu⟩ | ⟨u, hult, hu⟩ | ⟨u, hult, hu⟩ | ⟨u, hult, hu⟩ | ⟨u, hult, hu⟩ |
    ⟨u, hult, hu⟩ | ⟨u, hult, hu⟩ | ⟨u, hult, hu⟩ | ⟨u, hult, hu⟩
  · left
    have hu_lo : 24 ≤ u := by
      by_contra h
      have hle : 8 * u + 3 ≤ 8 * 23 + 3 := by omega
      have h1 : (8 * u + 3) ^ 3 ≤ (8 * 23 + 3) ^ 3 := Nat.pow_le_pow_left hle 3
      have h2 : (8 * 23 + 3) ^ 3 < M23 1829 := by decide
      omega
    have hu_hi : u < 212 := by
      by_contra h
      have hle : 8 * 212 + 3 ≤ 8 * u + 3 := by omega
      have h1 : (8 * 212 + 3) ^ 3 ≤ (8 * u + 3) ^ 3 := Nat.pow_le_pow_left hle 3
      have h2 : 2 * M23 34999 ≤ (8 * 212 + 3) ^ 3 := by decide
      omega
    rw [← hu]
    exact mem_genCubesBTree 11 24 212 (M23 1829) (2 * M23 34999) u hu_lo (by omega) hu_hi
      (by rwa [hu]) (by rwa [hu])
  · right; left; left; rw [← hu]
    exact mem_genPowBTree 5 0 66 _ _ u (by omega) (by omega) (by rwa [hu]) (by rwa [hu])
  · right; left; right; rw [← hu]
    exact mem_genPowBTree 7 0 12 _ _ u (by omega) (by omega) (by rwa [hu]) (by rwa [hu])
  · right; right; left; left; rw [← hu]
    exact mem_genPowBTree 11 0 3 _ _ u (by omega) (by omega) (by rwa [hu]) (by rwa [hu])
  · right; right; left; right; rw [← hu]
    exact mem_genPowBTree 13 0 3 _ _ u (by omega) (by omega) (by rwa [hu]) (by rwa [hu])
  · right; right; right; left; left; rw [← hu]
    exact mem_genPowBTree 17 0 3 _ _ u (by omega) (by omega) (by rwa [hu]) (by rwa [hu])
  · right; right; right; left; right; rw [← hu]
    exact mem_genPowBTree 19 0 3 _ _ u (by omega) (by omega) (by rwa [hu]) (by rwa [hu])
  · right; right; right; right; left; rw [← hu]
    exact mem_genPowBTree 23 0 3 _ _ u (by omega) (by omega) (by rwa [hu]) (by rwa [hu])
  · right; right; right; right; right; rw [← hu]
    exact mem_genPowBTree 29 0 3 _ _ u (by omega) (by omega) (by rwa [hu]) (by rwa [hu])

-- ======================== PART 2: WitBST + Acc6 SIMD ========================

private def WitBST.mem (v : ℕ) : WitBST → Bool
  | .empty => false
  | .node w _ l r =>
    if v == w then true
    else if v < w then l.mem v
    else r.mem v

private def WitBST.checkAll : WitBST → Bool
  | .empty => true
  | .node w q l r =>
    q % 4 == 3 && 9 ≤ w && (w - 9) % 2 == 0 &&
    ((w - 9) / 2) % q == 0 && Nat.gcd q (((w - 9) / 2) / q) == 1 &&
    l.checkAll && r.checkAll

private lemma wits35kBST_valid : wits35kBST.checkAll = true := by decide

private lemma WitBST.not_sos_of_mem : ∀ (t : WitBST) {v u d : ℕ},
    t.checkAll = true → t.mem v = true → 9 + 2 * u ^ 2 + 2 * d ^ 2 = v → False
  | .empty, _, _, _, _, hm, _ => by simp [WitBST.mem] at hm
  | .node w q l r, v, u, d, hchk, hm, heq => by
    simp only [WitBST.checkAll, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hq4, _⟩, _⟩, hdvd⟩, hgcd⟩, hl⟩, hr⟩ := hchk
    simp only [WitBST.mem] at hm
    by_cases hvw : (v == w) = true
    · have hvw' : v = w := by simpa using hvw
      subst hvw'
      have hsum : u ^ 2 + d ^ 2 = (v - 9) / 2 := by omega
      exact not_sos_of_q_witness hq4 (Nat.dvd_of_mod_eq_zero hdvd) hgcd hsum
    · rw [if_neg hvw] at hm
      split_ifs at hm
      · exact WitBST.not_sos_of_mem l hl hm heq
      · exact WitBST.not_sos_of_mem r hr hm heq

private def mRes3 : List ℕ := [0, 2]
private def mRes5 : List ℕ := [1, 2, 4]
private def mRes11 : List ℕ := [0, 4, 5, 6, 8, 9]
private def mRes17 : List ℕ := [0, 1, 5, 7, 8, 9, 10, 11, 13]

private def compatP (p mask rm rv : ℕ) : Bool :=
  ((mask >>> ((rv + p - rm) % p)) &&& 1) == 1

private def laneR11 (j : ℕ) : ℕ := mRes11.getD (j / 9) 0
private def laneR17 (j : ℕ) : ℕ := mRes17.getD (j % 9) 0

private def laneCompat (j r11 r17 : ℕ) : Bool :=
  compatP 11 1477 (laneR11 j) r11 && compatP 17 107287 (laneR17 j) r17

private def sumLanes1117 (r11 r17 : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumLanes1117 r11 r17 k + (if laneCompat k r11 r17 then 1 else 0) * 4096 ^ k

private lemma sumLanes1117_eq (r11 r17 : ℕ) : ∀ k : ℕ,
    sumLanes1117 r11 r17 k =
      (Finset.range k).sum fun j => (if laneCompat j r11 r17 then 1 else 0) * 4096 ^ j
  | 0 => rfl
  | k + 1 => by
    rw [sumLanes1117, sumLanes1117_eq r11 r17 k, Finset.sum_range_succ]

private lemma vec11_mul_vec17_eq :
    ∀ r11 < 11, ∀ r17 < 17, vec11 r11 * vec17 r17 = sumLanes1117 r11 r17 54 := by
  decide

private structure Acc6 where
  c01 : ℕ
  c02 : ℕ
  c04 : ℕ
  c21 : ℕ
  c22 : ℕ
  c24 : ℕ

private def Acc6.zero : Acc6 := ⟨0, 0, 0, 0, 0, 0⟩

private def Acc6.add (a b : Acc6) : Acc6 :=
  ⟨a.c01 + b.c01, a.c02 + b.c02, a.c04 + b.c04,
   a.c21 + b.c21, a.c22 + b.c22, a.c24 + b.c24⟩

private def Acc6.ofVal (v : ℕ) : Acc6 :=
  let w := vec11 (v % 11) * vec17 (v % 17)
  let m3 := v % 3
  let m5 := v % 5
  let ok3_0 := m3 != 1
  let ok3_2 := m3 != 0
  let ok5_1 := m5 == 1 || m5 == 3 || m5 == 4
  let ok5_2 := m5 == 2 || m5 == 4 || m5 == 0
  let ok5_4 := m5 == 4 || m5 == 1 || m5 == 2
  ⟨if ok3_0 && ok5_1 then w else 0,
   if ok3_0 && ok5_2 then w else 0,
   if ok3_0 && ok5_4 then w else 0,
   if ok3_2 && ok5_1 then w else 0,
   if ok3_2 && ok5_2 then w else 0,
   if ok3_2 && ok5_4 then w else 0⟩

private def Acc6.proj (r3 r5 : ℕ) (a : Acc6) : ℕ :=
  if r3 == 0 then
    if r5 == 1 then a.c01 else if r5 == 2 then a.c02 else a.c04
  else
    if r5 == 1 then a.c21 else if r5 == 2 then a.c22 else a.c24

private def sumCubes (skip : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Acc6
  | 0, u, uHi, lo, hi =>
    if u < uHi then
      let b := 8 * u + 3
      let v := b * b * b
      if lo ≤ v && v < hi && !skip v then Acc6.ofVal v else Acc6.zero
    else Acc6.zero
  | d + 1, u, uHi, lo, hi =>
    let mid := u + (1 <<< d)
    let l := sumCubes skip d u uHi lo hi
    if mid < uHi then Acc6.add l (sumCubes skip d mid uHi lo hi) else l

private def sumPow (skip : ℕ → Bool) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → Acc6
  | _, 0, _, _ => Acc6.zero
  | u, n + 1, lo, hi =>
    let b := 8 * u + 3
    let v := b ^ k
    let rest := sumPow skip k (u + 1) n lo hi
    if lo ≤ v && v < hi && !skip v then Acc6.add (Acc6.ofVal v) rest else rest

private def sumAllPows (skip : ℕ → Bool) (u3Lo u3Hi lo hi : ℕ) : Acc6 :=
  let a3 := sumCubes skip 11 u3Lo u3Hi lo hi
  let a5 := sumPow skip 5 0 66 lo hi
  let a7 := sumPow skip 7 0 12 lo hi
  let a11 := sumPow skip 11 0 3 lo hi
  let a13 := sumPow skip 13 0 3 lo hi
  let a17 := sumPow skip 17 0 3 lo hi
  let a19 := sumPow skip 19 0 3 lo hi
  let a23 := sumPow skip 23 0 3 lo hi
  let a29 := sumPow skip 29 0 3 lo hi
  Acc6.add a3 (Acc6.add a5 (Acc6.add a7 (Acc6.add a11 (Acc6.add a13 (Acc6.add a17 (Acc6.add a19 (Acc6.add a23 a29)))))))

private def listCubes (skip : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, u, uHi, lo, hi =>
    if u < uHi then
      let b := 8 * u + 3
      let v := b * b * b
      if lo ≤ v && v < hi && !skip v then [v] else []
    else []
  | d + 1, u, uHi, lo, hi =>
    let mid := u + (1 <<< d)
    let l := listCubes skip d u uHi lo hi
    if mid < uHi then l ++ listCubes skip d mid uHi lo hi else l

private def listPow (skip : ℕ → Bool) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | _, 0, _, _ => []
  | u, n + 1, lo, hi =>
    let b := 8 * u + 3
    let v := b ^ k
    let rest := listPow skip k (u + 1) n lo hi
    if lo ≤ v && v < hi && !skip v then v :: rest else rest

private def listAllPows (skip : ℕ → Bool) (u3Lo u3Hi lo hi : ℕ) : List ℕ :=
  listCubes skip 11 u3Lo u3Hi lo hi ++
  listPow skip 5 0 66 lo hi ++
  listPow skip 7 0 12 lo hi ++
  listPow skip 11 0 3 lo hi ++
  listPow skip 13 0 3 lo hi ++
  listPow skip 17 0 3 lo hi ++
  listPow skip 19 0 3 lo hi ++
  listPow skip 23 0 3 lo hi ++
  listPow skip 29 0 3 lo hi

private def checkLanes (rhs : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, x => (x &&& 4095) ≤ rhs && checkLanes rhs n (x >>> 12)

private def Acc6.check (a : Acc6) (rhs : ℕ) : Bool :=
  checkLanes rhs 54 a.c01 &&
  checkLanes rhs 54 a.c02 &&
  checkLanes rhs 54 a.c04 &&
  checkLanes rhs 54 a.c21 &&
  checkLanes rhs 54 a.c22 &&
  checkLanes rhs 54 a.c24

private def checkIv2a (nLo nHi u3Lo u3Hi rhs : ℕ) : Bool :=
  let lo := M23 nLo
  let hi := 2 * M23 (nHi - 1)
  4 ≤ nLo && nLo < nHi && nHi ≤ 3000000 && 1 ≤ u3Lo && u3Hi - u3Lo ≤ 2048 &&
  (8 * (u3Lo - 1) + 3) ^ 3 < lo && hi ≤ (8 * u3Hi + 3) ^ 3 &&
  (((256 * rhs) ^ 2 + nLo - 1) / nLo) ^ 2 ≤ nLo &&
  (sumAllPows (fun v => wits35kBST.mem v) u3Lo u3Hi lo hi).check rhs

private def checkIv2b (nLo nHi u3Lo u3Hi rhs : ℕ) : Bool :=
  let lo := M23 nLo
  let hi := 2 * M23 (nHi - 1)
  4 ≤ nLo && nLo < nHi && nHi ≤ 3000000 && 1 ≤ u3Lo && u3Hi - u3Lo ≤ 2048 &&
  (8 * (u3Lo - 1) + 3) ^ 3 < lo && hi ≤ (8 * u3Hi + 3) ^ 3 &&
  (((256 * rhs) ^ 2 + nLo - 1) / nLo) ^ 2 ≤ nLo &&
  (sumAllPows (fun _ => false) u3Lo u3Hi lo hi).check rhs

private lemma iv2a_0 : checkIv2a 35000 40078 169 232 9 = true := by decide
private lemma iv2a_1 : checkIv2a 40078 50000 185 269 11 = true := by decide

private lemma iv2b_0 : checkIv2b 50000 55694 214 289 13 = true := by decide
private lemma iv2b_1 : checkIv2b 55694 60673 230 306 14 = true := by decide
private lemma iv2b_2 : checkIv2b 60673 68558 243 332 15 = true := by decide
private lemma iv2b_3 : checkIv2b 68558 75796 264 355 16 = true := by decide
private lemma iv2b_4 : checkIv2b 75796 88609 282 394 17 = true := by decide
private lemma iv2b_5 : checkIv2b 88609 101719 313 432 20 = true := by decide
private lemma iv2b_6 : checkIv2b 101719 118005 343 477 22 = true := by decide
private lemma iv2b_7 : checkIv2b 118005 139367 379 533 24 = true := by decide
private lemma iv2b_8 : checkIv2b 139367 173553 423 617 28 = true := by decide
private lemma iv2b_9 : checkIv2b 173553 215115 490 712 33 = true := by decide
private lemma iv2b_10 : checkIv2b 215115 270719 566 830 38 = true := by decide
private lemma iv2b_11 : checkIv2b 270719 353688 659 992 46 = true := by decide
private lemma iv2b_12 : checkIv2b 353688 473660 788 1206 56 = true := by decide
private lemma iv2b_13 : checkIv2b 473660 655544 957 1497 70 = true := by decide
private lemma iv2b_14 : checkIv2b 655544 918836 1189 1875 89 = true := by decide
private lemma iv2b_15 : checkIv2b 918836 1332192 1489 2402 115 = true := by decide
private lemma iv2b_16 : checkIv2b 1332192 1650000 1907 2771 153 = true := by decide
private lemma iv2b_17 : checkIv2b 1650000 1972987 2199 3121 179 = true := by decide
private lemma iv2b_18 : checkIv2b 1972987 2480000 2478 3636 205 = true := by decide
private lemma iv2b_19 : checkIv2b 2480000 3000000 2886 4128 244 = true := by decide

-- ======================== SOUNDNESS PROOFS (using Classical) ========================

section Soundness
open scoped Classical

private lemma small_n_bound {n : ℕ} (hlo : 1828 < n) (hhi : n < 35000) :
    ((Finset.range (n - 4)).filter (fun d =>
        Q23 n d % 8 = 3 ∧ ∃ b k : ℕ, 2 ≤ b ∧ 3 ≤ k ∧ Q23 n d = b ^ k)).card ≤
      Nat.sqrt (n * n.sqrt) / 256 := by
  set S := (Finset.range (n - 4)).filter (fun d =>
      Q23 n d % 8 = 3 ∧ ∃ b k : ℕ, 2 ≤ b ∧ 3 ≤ k ∧ Q23 n d = b ^ k)
  set u := n - 2
  set allHits := certsBST.toList.flatMap hitsOfCert
  have hsub : S.image (fun d => (u, d)) ⊆ (allHits.filter (fun ab => ab.1 == u)).toFinset := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨d, hd, rfl⟩ := hp
    rw [Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hd_lt, hmod8, b, k, _, hk3, hQ⟩ := hd
    have hpow8 : b ^ k % 8 = 3 := by rwa [← hQ]
    obtain ⟨hkodd, hb8⟩ := pow_mod8_eq3_23 hpow8
    have hQb := Q23_bounds (by omega) hd_lt
    have hv_lo : M23 1829 ≤ b ^ k := by
      have := M23_mono (show 1829 ≤ n by omega); omega
    have hv_hi : b ^ k < 2 * M23 34999 := by
      have := M23_mono (show n ≤ 34999 by omega); omega
    have hmem_pow := mem_genSmallPowsTree hb8 hk3 hkodd hv_lo hv_hi
    have hmem_bst := BTree.all_toList _ certsBST_cover (b ^ k) hmem_pow
    obtain ⟨c, hc_mem, hc_val⟩ := CertBST.mem_toList_of_mem certsBST hmem_bst
    have hc_ok := CertBST.checkAll_toList certsBST certsBST_valid c hc_mem
    have hsum : u ^ 2 + d ^ 2 = (Q23 n d - 9) / 2 := by unfold Q23; dsimp only [u]; omega
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨?_, by simp⟩
    dsimp only [allHits]
    rw [List.mem_flatMap]
    refine ⟨c, hc_mem, ?_⟩
    cases c with
    | bad v q =>
      simp only [VCert.val] at hc_val
      unfold checkVCert at hc_ok
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc_ok
      obtain ⟨⟨⟨⟨hq4, _⟩, _⟩, hdvd⟩, hgcd⟩ := hc_ok
      exfalso
      have hsum' : u ^ 2 + d ^ 2 = (v - 9) / 2 := by rw [hc_val, ← hQ]; exact hsum
      exact not_sos_of_q_witness hq4 (Nat.dvd_of_mod_eq_zero hdvd) hgcd hsum'
    | sos v e2 p1s q3s =>
      simp only [VCert.val] at hc_val
      unfold checkVCert at hc_ok
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc_ok
      obtain ⟨⟨⟨⟨_, _⟩, hfac⟩, hp1⟩, hq3⟩ := hc_ok
      have hsum' : u ^ 2 + d ^ 2 = facProd e2 p1s q3s := by rw [hfac, hc_val, ← hQ]; exact hsum
      have hrep := mem_allReps
        (fun xy hxy => by
          have := prime_of_isCertPrime (hp1 xy hxy)
          simpa [pow_two] using this)
        (fun q hq => ⟨prime_of_isCertPrime (hq3 q hq).1, (hq3 q hq).2⟩) hsum'
      have hnp : normPair u d = (u, d) := by
        unfold normPair; rw [if_neg (by omega)]
      rw [hnp] at hrep
      unfold hitsOfCert
      rw [List.mem_filter]
      exact ⟨hrep, by simp; omega⟩
  have hu16 : u < 2 ^ 16 := by omega
  have hcard1 : S.card ≤ certsBST.toTrie.get 16 u := by
    calc S.card = (S.image (fun d => (u, d))).card := by
            rw [Finset.card_image_of_injective]
            intro a b hab; exact (Prod.mk.inj hab).2
      _ ≤ (allHits.filter (fun ab => ab.1 == u)).toFinset.card := Finset.card_le_card hsub
      _ ≤ (allHits.filter (fun ab => ab.1 == u)).length := List.toFinset_card_le _
      _ = certsBST.toTrie.get 16 u := (CertBST.get_toTrie certsBST u hu16).symm
  have hcnt : certsBST.toTrie.get 16 u ≤ if u < 13488 then 1 else 2 := by
    have h := CountTrie.get_le_of_checkCap certsBST.wf_toTrie 0 1 u hu16 certsBST_hits_ok
    simpa using h
  by_cases hu_lt : u < 13488
  · rw [if_pos hu_lt] at hcnt
    have h1 : 1 ≤ Nat.sqrt (1829 * Nat.sqrt 1829) / 256 :=
      rhs_ge_of_sq_le (by decide) (by decide)
    exact (hcard1.trans hcnt).trans (h1.trans (rhs_mono (by omega)))
  · rw [if_neg hu_lt] at hcnt
    have h2 : 2 ≤ Nat.sqrt (13490 * Nat.sqrt 13490) / 256 :=
      rhs_ge_of_sq_le (by decide) (by decide)
    exact (hcard1.trans hcnt).trans (h2.trans (rhs_mono (by omega)))

private lemma sub_mod_Q23 {p : ℕ} (hp : 0 < p) (n d : ℕ) :
    (Q23 n d % p + p - M23 n % p) % p = (2 * (d % p) ^ 2) % p := by
  have hQ : Q23 n d = M23 n + 2 * d ^ 2 := rfl
  rw [hQ, Nat.add_mod]
  set a := M23 n % p
  set b := (2 * d ^ 2) % p
  have ha : a < p := Nat.mod_lt _ hp
  have hb : b < p := Nat.mod_lt _ hp
  have h1 : ((a + b) % p + p - a) % p = b := by
    by_cases hab : a + b < p
    · rw [Nat.mod_eq_of_lt hab]
      have : a + b + p - a = b + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    · have hsub : (a + b) % p = a + b - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      have : a + b - p + p - a = b := by omega
      rw [this, Nat.mod_eq_of_lt hb]
  rw [h1]
  dsimp only [b]
  rw [pow_two, pow_two, Nat.mul_mod, Nat.mul_mod d d p]
  simp [Nat.mul_mod]

private lemma M23_mod_eq (p n : ℕ) :
    M23 n % p = (9 + 2 * ((n - 2) % p) ^ 2) % p := by
  unfold M23
  rw [pow_two, pow_two]
  conv_lhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod (n - 2) (n - 2) p]
  conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod ((n - 2) % p)]
  simp

private lemma M23_mod_mem_3 (n : ℕ) : M23 n % 3 = 0 ∨ M23 n % 3 = 2 := by
  rw [M23_mod_eq]; have h : (n - 2) % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize (n - 2) % 3 = r at h ⊢; interval_cases r <;> decide

private lemma M23_mod_mem_5 (n : ℕ) : M23 n % 5 = 1 ∨ M23 n % 5 = 2 ∨ M23 n % 5 = 4 := by
  rw [M23_mod_eq]; have h : (n - 2) % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize (n - 2) % 5 = r at h ⊢; interval_cases r <;> decide

private lemma exists_lane_11_17 (n : ℕ) :
    ∃ j < 54, laneR11 j = M23 n % 11 ∧ laneR17 j = M23 n % 17 := by
  have h11 : ∃ i < 6, mRes11.getD i 0 = M23 n % 11 := by
    rw [M23_mod_eq]; have h : (n - 2) % 11 < 11 := Nat.mod_lt _ (by decide)
    generalize (n - 2) % 11 = r at h ⊢
    interval_cases r
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  have h17 : ∃ i < 9, mRes17.getD i 0 = M23 n % 17 := by
    rw [M23_mod_eq]; have h : (n - 2) % 17 < 17 := Nat.mod_lt _ (by decide)
    generalize (n - 2) % 17 = r at h ⊢
    interval_cases r
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
  obtain ⟨i11, hi11, heq11⟩ := h11
  obtain ⟨i17, hi17, heq17⟩ := h17
  refine ⟨9 * i11 + i17, by omega, ?_, ?_⟩
  · unfold laneR11
    rw [show (9 * i11 + i17) / 9 = i11 by omega]; exact heq11
  · unfold laneR17
    rw [show (9 * i11 + i17) % 9 = i17 by omega]; exact heq17

private lemma compatP_Q23_3 (n d : ℕ) : compatP 3 5 (M23 n % 3) (Q23 n d % 3) = true := by
  unfold compatP; rw [sub_mod_Q23 (by decide)]
  have h : d % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize d % 3 = r at h ⊢; interval_cases r <;> decide

private lemma compatP_Q23_5 (n d : ℕ) : compatP 5 13 (M23 n % 5) (Q23 n d % 5) = true := by
  unfold compatP; rw [sub_mod_Q23 (by decide)]
  have h : d % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize d % 5 = r at h ⊢; interval_cases r <;> decide

private lemma compatP_Q23_11 (n d : ℕ) : compatP 11 1477 (M23 n % 11) (Q23 n d % 11) = true := by
  unfold compatP; rw [sub_mod_Q23 (by decide)]
  have h : d % 11 < 11 := Nat.mod_lt _ (by decide)
  generalize d % 11 = r at h ⊢; interval_cases r <;> decide

private lemma compatP_Q23_17 (n d : ℕ) : compatP 17 107287 (M23 n % 17) (Q23 n d % 17) = true := by
  unfold compatP; rw [sub_mod_Q23 (by decide)]
  have h : d % 17 < 17 := Nat.mod_lt _ (by decide)
  generalize d % 17 = r at h ⊢; interval_cases r <;> decide

private def predAll (r3 r5 j v : ℕ) : Bool :=
  compatP 3 5 r3 (v % 3) && compatP 5 13 r5 (v % 5) && laneCompat j (v % 11) (v % 17)

private lemma proj_ofVal (r3 r5 v : ℕ) (hr3 : r3 = 0 ∨ r3 = 2) (hr5 : r5 = 1 ∨ r5 = 2 ∨ r5 = 4) :
    (Acc6.ofVal v).proj r3 r5 =
      (Finset.range 54).sum fun j => (if predAll r3 r5 j v then 1 else 0) * 4096 ^ j := by
  have hvec : vec11 (v % 11) * vec17 (v % 17) =
      (Finset.range 54).sum fun j => (if laneCompat j (v % 11) (v % 17) then 1 else 0) * 4096 ^ j := by
    rw [vec11_mul_vec17_eq (v % 11) (Nat.mod_lt _ (by decide)) (v % 17) (Nat.mod_lt _ (by decide)),
        sumLanes1117_eq]
  have h35 : ∀ (a3 a5 : ℕ), a3 < 3 → a5 < 5 →
      ((if r3 == 0 then (a3 != 1) else (a3 != 0)) &&
       (if r5 == 1 then (a5 == 1 || a5 == 3 || a5 == 4)
        else if r5 == 2 then (a5 == 2 || a5 == 4 || a5 == 0)
        else (a5 == 4 || a5 == 1 || a5 == 2))) =
      (compatP 3 5 r3 a3 && compatP 5 13 r5 a5) := by
    intro a3 a5 ha3 ha5
    rcases hr3 with rfl | rfl <;> rcases hr5 with rfl | rfl | rfl <;>
      interval_cases a3 <;> interval_cases a5 <;> decide
  have h35v := h35 (v % 3) (v % 5) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have hproj_eq : (Acc6.ofVal v).proj r3 r5 =
      if (compatP 3 5 r3 (v % 3) && compatP 5 13 r5 (v % 5)) then
        vec11 (v % 11) * vec17 (v % 17)
      else 0 := by
    rw [← h35v]
    rcases hr3 with rfl | rfl <;> rcases hr5 with rfl | rfl | rfl <;>
      simp [Acc6.ofVal, Acc6.proj]
  rw [hproj_eq]
  by_cases hc : (compatP 3 5 r3 (v % 3) && compatP 5 13 r5 (v % 5)) = true
  · rw [if_pos hc, hvec]
    apply Finset.sum_congr rfl
    intro j _
    simp [predAll, hc]
  · rw [if_neg hc]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hcf : (compatP 3 5 r3 (v % 3) && compatP 5 13 r5 (v % 5)) = false := by
      cases h : (compatP 3 5 r3 (v % 3) && compatP 5 13 r5 (v % 5)) <;> simp_all
    simp [predAll, hcf]

private lemma proj_zero (r3 r5 : ℕ) : Acc6.zero.proj r3 r5 = 0 := by
  unfold Acc6.proj Acc6.zero; split_ifs <;> rfl

private lemma proj_add (r3 r5 : ℕ) (a b : Acc6) :
    (Acc6.add a b).proj r3 r5 = a.proj r3 r5 + b.proj r3 r5 := by
  unfold Acc6.proj Acc6.add; split_ifs <;> rfl

private lemma proj_sumCubes (skip : ℕ → Bool) (r3 r5 : ℕ)
    (hr3 : r3 = 0 ∨ r3 = 2) (hr5 : r5 = 1 ∨ r5 = 2 ∨ r5 = 4) :
    ∀ (d u uHi lo hi : ℕ),
      (sumCubes skip d u uHi lo hi).proj r3 r5 =
        (Finset.range 54).sum fun j => (listCubes skip d u uHi lo hi).countP (predAll r3 r5 j) * 4096 ^ j
  | 0, u, uHi, lo, hi => by
    unfold sumCubes listCubes
    by_cases h1 : u < uHi
    · simp only [h1, ↓reduceIte]
      split_ifs
      · rw [proj_ofVal r3 r5 _ hr3 hr5]
        apply Finset.sum_congr rfl
        intro j _
        cases h : predAll r3 r5 j _ <;> simp [h]
      · simp [proj_zero]
    · simp [h1, proj_zero]
  | d + 1, u, uHi, lo, hi => by
    unfold sumCubes listCubes
    dsimp only
    split_ifs with hmid
    · rw [proj_add, proj_sumCubes skip r3 r5 hr3 hr5 d u uHi lo hi,
          proj_sumCubes skip r3 r5 hr3 hr5 d (u + (1 <<< d)) uHi lo hi,
          ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [List.countP_append, add_mul]
    · exact proj_sumCubes skip r3 r5 hr3 hr5 d u uHi lo hi

private lemma proj_sumPow (skip : ℕ → Bool) (r3 r5 k : ℕ)
    (hr3 : r3 = 0 ∨ r3 = 2) (hr5 : r5 = 1 ∨ r5 = 2 ∨ r5 = 4) :
    ∀ (u n lo hi : ℕ),
      (sumPow skip k u n lo hi).proj r3 r5 =
        (Finset.range 54).sum fun j => (listPow skip k u n lo hi).countP (predAll r3 r5 j) * 4096 ^ j
  | _, 0, _, _ => by simp [sumPow, listPow, proj_zero]
  | u, n + 1, lo, hi => by
    unfold sumPow listPow
    dsimp only
    split_ifs with h
    · rw [proj_add, proj_ofVal r3 r5 _ hr3 hr5,
          proj_sumPow skip r3 r5 k hr3 hr5 (u + 1) n lo hi,
          ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [List.countP_cons]
      cases hp : predAll r3 r5 j _ <;> simp [add_mul, add_comm]
    · exact proj_sumPow skip r3 r5 k hr3 hr5 (u + 1) n lo hi

private lemma proj_sumAllPows (skip : ℕ → Bool) (r3 r5 u3Lo u3Hi lo hi : ℕ)
    (hr3 : r3 = 0 ∨ r3 = 2) (hr5 : r5 = 1 ∨ r5 = 2 ∨ r5 = 4) :
    (sumAllPows skip u3Lo u3Hi lo hi).proj r3 r5 =
      (Finset.range 54).sum fun j => (listAllPows skip u3Lo u3Hi lo hi).countP (predAll r3 r5 j) * 4096 ^ j := by
  unfold sumAllPows listAllPows
  simp only [proj_add, proj_sumCubes skip r3 r5 hr3 hr5, proj_sumPow skip r3 r5 _ hr3 hr5,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [List.countP_append]
  ring

private lemma length_listCubes (skip : ℕ → Bool) :
    ∀ (d u uHi lo hi : ℕ), (listCubes skip d u uHi lo hi).length ≤ 2 ^ d
  | 0, u, uHi, lo, hi => by
    unfold listCubes
    by_cases h1 : u < uHi
    · simp only [h1, ↓reduceIte]; split_ifs <;> simp
    · simp [h1]
  | d + 1, u, uHi, lo, hi => by
    unfold listCubes
    dsimp only
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    split_ifs
    · rw [List.length_append]
      have h1 := length_listCubes skip d u uHi lo hi
      have h2 := length_listCubes skip d (u + (1 <<< d)) uHi lo hi
      omega
    · have h1 := length_listCubes skip d u uHi lo hi
      omega

private lemma length_listPow (skip : ℕ → Bool) (k : ℕ) :
    ∀ (u n lo hi : ℕ), (listPow skip k u n lo hi).length ≤ n
  | _, 0, _, _ => by simp [listPow]
  | u, n + 1, lo, hi => by
    unfold listPow
    dsimp only
    have ih := length_listPow skip k (u + 1) n lo hi
    split_ifs <;> simp <;> omega

private lemma length_listAllPows_lt (skip : ℕ → Bool) (u3Lo u3Hi lo hi : ℕ) :
    (listAllPows skip u3Lo u3Hi lo hi).length < 4096 := by
  unfold listAllPows
  simp only [List.length_append]
  have h3 := length_listCubes skip 11 u3Lo u3Hi lo hi
  have h5 := length_listPow skip 5 0 66 lo hi
  have h7 := length_listPow skip 7 0 12 lo hi
  have h11 := length_listPow skip 11 0 3 lo hi
  have h13 := length_listPow skip 13 0 3 lo hi
  have h17 := length_listPow skip 17 0 3 lo hi
  have h19 := length_listPow skip 19 0 3 lo hi
  have h23 := length_listPow skip 23 0 3 lo hi
  have h29 := length_listPow skip 29 0 3 lo hi
  omega

private lemma checkLanes_sound (rhs : ℕ) :
    ∀ (n : ℕ) (f : ℕ → ℕ), (∀ j < n, f j < 4096) →
    checkLanes rhs n ((Finset.range n).sum fun j => f j * 4096 ^ j) = true →
    ∀ i < n, f i ≤ rhs
  | 0, _, _, _, _, hi => by omega
  | n + 1, f, hlt, hchk, i, hi => by
    have hsum : (Finset.range (n + 1)).sum (fun j => f j * 4096 ^ j) =
        f 0 + 4096 * (Finset.range n).sum (fun j => f (j + 1) * 4096 ^ j) := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum, add_comm]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    unfold checkLanes at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hand : ((Finset.range (n + 1)).sum fun j => f j * 4096 ^ j) &&& 4095 = f 0 := by
      rw [show (4095 : ℕ) = 2 ^ 12 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
          show (2 ^ 12 : ℕ) = 4096 by decide, hsum, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (hlt 0 (by omega))]
    have hshr : ((Finset.range (n + 1)).sum fun j => f j * 4096 ^ j) >>> 12 =
        (Finset.range n).sum fun j => f (j + 1) * 4096 ^ j := by
      rw [Nat.shiftRight_eq_div_pow, show (2 ^ 12 : ℕ) = 4096 by decide, hsum,
          Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (hlt 0 (by omega)), zero_add]
    rw [hand] at hchk; rw [hshr] at hchk
    cases i with
    | zero => exact hchk.1
    | succ i' =>
      exact checkLanes_sound rhs n (fun j => f (j + 1))
        (fun j hj => hlt (j + 1) (by omega)) hchk.2 i' (by omega)

private lemma mem_listCubes (skip : ℕ → Bool) : ∀ (d u uHi lo hi k : ℕ),
    u ≤ k → k < u + 2 ^ d → k < uHi →
    lo ≤ (8 * k + 3) ^ 3 → (8 * k + 3) ^ 3 < hi → skip ((8 * k + 3) ^ 3) = false →
    (8 * k + 3) ^ 3 ∈ listCubes skip d u uHi lo hi
  | 0, u, uHi, lo, hi, k, hlo, hhi, hlt, hvl, hvh, hsk => by
    have hk : k = u := by simp at hhi; omega
    subst hk
    unfold listCubes
    have hcube : (8 * k + 3) * (8 * k + 3) * (8 * k + 3) = (8 * k + 3) ^ 3 := by ring
    simp [hlt, hcube, hvl, hvh, hsk]
  | d + 1, u, uHi, lo, hi, k, hlo, hhi, hlt, hvl, hvh, hsk => by
    unfold listCubes
    have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [hsh]
    by_cases hmid : u + 2 ^ d < uHi
    · rw [if_pos hmid, List.mem_append]
      by_cases hk : k < u + 2 ^ d
      · left; exact mem_listCubes skip d u uHi lo hi k hlo hk hlt hvl hvh hsk
      · right; exact mem_listCubes skip d (u + 2 ^ d) uHi lo hi k (by omega) (by omega) hlt hvl hvh hsk
    · rw [if_neg hmid]
      exact mem_listCubes skip d u uHi lo hi k hlo (by omega) hlt hvl hvh hsk

private lemma mem_listPow (skip : ℕ → Bool) (e : ℕ) : ∀ (u n lo hi k : ℕ),
    u ≤ k → k < u + n → lo ≤ (8 * k + 3) ^ e → (8 * k + 3) ^ e < hi →
    skip ((8 * k + 3) ^ e) = false → (8 * k + 3) ^ e ∈ listPow skip e u n lo hi
  | _, 0, _, _, _, hlo, hhi, _, _, _ => by omega
  | u, n + 1, lo, hi, k, hlo, hhi, hvl, hvh, hsk => by
    unfold listPow
    by_cases hku : k = u
    · subst hku; simp [hvl, hvh, hsk]
    · have hrec := mem_listPow skip e (u + 1) n lo hi k (by omega) (by omega) hvl hvh hsk
      dsimp only
      split_ifs
      · exact List.mem_cons_of_mem _ hrec
      · exact hrec

private lemma mem_listAllPows {skip : ℕ → Bool} {u3Lo u3Hi lo hi b k : ℕ}
    (hb : b % 8 = 3) (hk3 : 3 ≤ k) (hkodd : k % 2 = 1)
    (hlo : lo ≤ b ^ k) (hhi : b ^ k < hi) (hhi3M : hi ≤ 18 + 4 * 3000000 ^ 2)
    (huLo1 : 1 ≤ u3Lo) (huLen : u3Hi - u3Lo ≤ 2048)
    (h3lo : (8 * (u3Lo - 1) + 3) ^ 3 < lo) (h3hi : hi ≤ (8 * u3Hi + 3) ^ 3)
    (hsk : skip (b ^ k) = false) :
    b ^ k ∈ listAllPows skip u3Lo u3Hi lo hi := by
  have hlt3M : b ^ k < 18 + 4 * 3000000 ^ 2 := lt_of_lt_of_le hhi hhi3M
  have hpow_br : ∀ (e lim u : ℕ), u < lim → (8 * u + 3) ^ e = b ^ k →
      b ^ k ∈ listPow skip e 0 lim lo hi := by
    intro e lim u hult hu
    rw [← hu]
    exact mem_listPow skip e 0 lim lo hi u (Nat.zero_le u) (by rw [Nat.zero_add]; exact hult)
      (hu.symm ▸ hlo) (hu.symm ▸ hhi) (hu.symm ▸ hsk)
  unfold listAllPows
  rcases odd_pow_reduce_le3M hb hk3 hkodd hlt3M with
    ⟨u, hu⟩ | ⟨u, hult, hu⟩ | ⟨u, hult, hu⟩ | ⟨u, hult, hu⟩ | ⟨u, hult, hu⟩ |
    ⟨u, hult, hu⟩ | ⟨u, hult, hu⟩ | ⟨u, hult, hu⟩ | ⟨u, hult, hu⟩
  · have hu_lo : u3Lo ≤ u := by
      by_contra h
      have hle : 8 * u + 3 ≤ 8 * (u3Lo - 1) + 3 := by omega
      have := Nat.pow_le_pow_left hle 3
      omega
    have hu_hi : u < u3Hi := by
      by_contra h
      have hle : 8 * u3Hi + 3 ≤ 8 * u + 3 := by omega
      have := Nat.pow_le_pow_left hle 3
      omega
    have h3 : b ^ k ∈ listCubes skip 11 u3Lo u3Hi lo hi := by
      rw [← hu]
      exact mem_listCubes skip 11 u3Lo u3Hi lo hi u hu_lo (by omega) hu_hi
        (hu.symm ▸ hlo) (hu.symm ▸ hhi) (hu.symm ▸ hsk)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ h3)))))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (hpow_br 5 66 u hult hu))))))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (hpow_br 7 12 u hult hu)))))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (hpow_br 11 3 u hult hu))))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (hpow_br 13 3 u hult hu)))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (hpow_br 17 3 u hult hu))))
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (hpow_br 19 3 u hult hu)))
  · exact List.mem_append_left _ (List.mem_append_right _ (hpow_br 23 3 u hult hu))
  · exact List.mem_append_right _ (hpow_br 29 3 u hult hu)

private lemma card_le_of_accCheck {skip : ℕ → Bool} {nLo nHi u3Lo u3Hi rhs n : ℕ}
    (hnLo4 : 4 ≤ nLo) (_hnLt : nLo < nHi) (hnHi3M : nHi ≤ 3000000)
    (huLo1 : 1 ≤ u3Lo) (huLen : u3Hi - u3Lo ≤ 2048)
    (h3lo : (8 * (u3Lo - 1) + 3) ^ 3 < M23 nLo)
    (h3hi : 2 * M23 (nHi - 1) ≤ (8 * u3Hi + 3) ^ 3)
    (hsq : (((256 * rhs) ^ 2 + nLo - 1) / nLo) ^ 2 ≤ nLo)
    (hacc : (sumAllPows skip u3Lo u3Hi (M23 nLo) (2 * M23 (nHi - 1))).check rhs = true)
    (hnlo : nLo ≤ n) (hnhi : n < nHi)
    (hskip : ∀ d : ℕ, d < n - 4 → skip (Q23 n d) = false) :
    ((Finset.range (n - 4)).filter (fun d =>
        Q23 n d % 8 = 3 ∧ ∃ b k : ℕ, 2 ≤ b ∧ 3 ≤ k ∧ Q23 n d = b ^ k)).card ≤
      Nat.sqrt (n * n.sqrt) / 256 := by
  set S := (Finset.range (n - 4)).filter (fun d =>
      Q23 n d % 8 = 3 ∧ ∃ b k : ℕ, 2 ≤ b ∧ 3 ≤ k ∧ Q23 n d = b ^ k)
  set L := listAllPows skip u3Lo u3Hi (M23 nLo) (2 * M23 (nHi - 1))
  set r3 := M23 n % 3
  set r5 := M23 n % 5
  have hr3 : r3 = 0 ∨ r3 = 2 := M23_mod_mem_3 n
  have hr5 : r5 = 1 ∨ r5 = 2 ∨ r5 = 4 := M23_mod_mem_5 n
  obtain ⟨j, hj54, hj11, hj17⟩ := exists_lane_11_17 n
  have hchk_proj : checkLanes rhs 54 ((sumAllPows skip u3Lo u3Hi (M23 nLo) (2 * M23 (nHi - 1))).proj r3 r5) = true := by
    unfold Acc6.check at hacc
    simp only [Bool.and_eq_true] at hacc
    rcases hr3 with h3 | h3 <;> rcases hr5 with h5 | h5 | h5 <;>
      simp [Acc6.proj, h3, h5, hacc]
  rw [proj_sumAllPows skip r3 r5 u3Lo u3Hi (M23 nLo) (2 * M23 (nHi - 1)) hr3 hr5] at hchk_proj
  have hcnt_le : L.countP (predAll r3 r5 j) ≤ rhs := by
    apply checkLanes_sound rhs 54 (fun i => L.countP (predAll r3 r5 i))
    · intro i _
      exact lt_of_le_of_lt (List.countP_le_length) (length_listAllPows_lt skip u3Lo u3Hi _ _)
    · exact hchk_proj
    · exact hj54
  have hhi3M : 2 * M23 (nHi - 1) ≤ 18 + 4 * 3000000 ^ 2 := by
    unfold M23
    have : nHi - 1 - 2 ≤ 3000000 := by omega
    nlinarith
  have hsub : S.image (Q23 n) ⊆ (L.filter (predAll r3 r5 j)).toFinset := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨d, hd, rfl⟩ := hv
    rw [Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hd_lt, hmod8, b, k, _, hk3, hQ⟩ := hd
    have hpow8 : b ^ k % 8 = 3 := by rwa [← hQ]
    obtain ⟨hkodd, hb8⟩ := pow_mod8_eq3_23 hpow8
    have hQb := Q23_bounds (by omega) hd_lt
    have hv_lo : M23 nLo ≤ b ^ k := by have := M23_mono hnlo; omega
    have hv_hi : b ^ k < 2 * M23 (nHi - 1) := by
      have := M23_mono (show n ≤ nHi - 1 by omega); omega
    have hsk : skip (b ^ k) = false := by rw [← hQ]; exact hskip d hd_lt
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [hQ]
      exact mem_listAllPows hb8 hk3 hkodd hv_lo hv_hi hhi3M huLo1 huLen h3lo h3hi hsk
    · unfold predAll laneCompat
      simp only [Bool.and_eq_true]
      exact ⟨⟨compatP_Q23_3 n d, compatP_Q23_5 n d⟩,
        ⟨by rw [hj11]; exact compatP_Q23_11 n d, by rw [hj17]; exact compatP_Q23_17 n d⟩⟩
  have hcard : S.card ≤ rhs := by
    calc S.card = (S.image (Q23 n)).card := (Finset.card_image_of_injective S (Q23_inj n)).symm
      _ ≤ (L.filter (predAll r3 r5 j)).toFinset.card := Finset.card_le_card hsub
      _ ≤ (L.filter (predAll r3 r5 j)).length := List.toFinset_card_le _
      _ = L.countP (predAll r3 r5 j) := (List.countP_eq_length_filter).symm
      _ ≤ rhs := hcnt_le
  exact hcard.trans ((rhs_ge_of_sq_le (by omega) hsq).trans (rhs_mono hnlo))

private lemma bound_of_checkIv2a {nLo nHi u3Lo u3Hi rhs n : ℕ}
    (hchk : checkIv2a nLo nHi u3Lo u3Hi rhs = true)
    (hnlo : nLo ≤ n) (hnhi : n < nHi) :
    ((Finset.range (n - 4)).filter (fun d =>
        Q23 n d % 8 = 3 ∧ ∃ b k : ℕ, 2 ≤ b ∧ 3 ≤ k ∧ Q23 n d = b ^ k)).card ≤
      Nat.sqrt (n * n.sqrt) / 256 := by
  unfold checkIv2a at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnLo4, hnLt⟩, hnHi3M⟩, huLo1⟩, huLen⟩, h3lo⟩, h3hi⟩, hsq⟩, hacc⟩ := hchk
  apply card_le_of_accCheck hnLo4 hnLt hnHi3M huLo1 huLen h3lo h3hi hsq hacc hnlo hnhi
  intro d _
  cases hm : wits35kBST.mem (Q23 n d)
  · rfl
  · exfalso
    exact WitBST.not_sos_of_mem wits35kBST wits35kBST_valid hm rfl

private lemma bound_of_checkIv2b {nLo nHi u3Lo u3Hi rhs n : ℕ}
    (hchk : checkIv2b nLo nHi u3Lo u3Hi rhs = true)
    (hnlo : nLo ≤ n) (hnhi : n < nHi) :
    ((Finset.range (n - 4)).filter (fun d =>
        Q23 n d % 8 = 3 ∧ ∃ b k : ℕ, 2 ≤ b ∧ 3 ≤ k ∧ Q23 n d = b ^ k)).card ≤
      Nat.sqrt (n * n.sqrt) / 256 := by
  unfold checkIv2b at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnLo4, hnLt⟩, hnHi3M⟩, huLo1⟩, huLen⟩, h3lo⟩, h3hi⟩, hsq⟩, hacc⟩ := hchk
  exact card_le_of_accCheck hnLo4 hnLt hnHi3M huLo1 huLen h3lo h3hi hsq hacc hnlo hnhi (fun _ _ => rfl)

private lemma medium_n_bound {n : ℕ} (hlo : 35000 ≤ n) (hhi : n < 3000000) :
    ((Finset.range (n - 4)).filter (fun d =>
        Q23 n d % 8 = 3 ∧ ∃ b k : ℕ, 2 ≤ b ∧ 3 ≤ k ∧ Q23 n d = b ^ k)).card ≤
      Nat.sqrt (n * n.sqrt) / 256 := by
  by_cases h1 : n < 40078
  · exact bound_of_checkIv2a iv2a_0 hlo h1
  by_cases h2 : n < 50000
  · exact bound_of_checkIv2a iv2a_1 (by omega) h2
  by_cases h3 : n < 55694
  · exact bound_of_checkIv2b iv2b_0 (by omega) h3
  by_cases h4 : n < 60673
  · exact bound_of_checkIv2b iv2b_1 (by omega) h4
  by_cases h5 : n < 68558
  · exact bound_of_checkIv2b iv2b_2 (by omega) h5
  by_cases h6 : n < 75796
  · exact bound_of_checkIv2b iv2b_3 (by omega) h6
  by_cases h7 : n < 88609
  · exact bound_of_checkIv2b iv2b_4 (by omega) h7
  by_cases h8 : n < 101719
  · exact bound_of_checkIv2b iv2b_5 (by omega) h8
  by_cases h9 : n < 118005
  · exact bound_of_checkIv2b iv2b_6 (by omega) h9
  by_cases h10 : n < 139367
  · exact bound_of_checkIv2b iv2b_7 (by omega) h10
  by_cases h11 : n < 173553
  · exact bound_of_checkIv2b iv2b_8 (by omega) h11
  by_cases h12 : n < 215115
  · exact bound_of_checkIv2b iv2b_9 (by omega) h12
  by_cases h13 : n < 270719
  · exact bound_of_checkIv2b iv2b_10 (by omega) h13
  by_cases h14 : n < 353688
  · exact bound_of_checkIv2b iv2b_11 (by omega) h14
  by_cases h15 : n < 473660
  · exact bound_of_checkIv2b iv2b_12 (by omega) h15
  by_cases h16 : n < 655544
  · exact bound_of_checkIv2b iv2b_13 (by omega) h16
  by_cases h17 : n < 918836
  · exact bound_of_checkIv2b iv2b_14 (by omega) h17
  by_cases h18 : n < 1332192
  · exact bound_of_checkIv2b iv2b_15 (by omega) h18
  by_cases h19 : n < 1650000
  · exact bound_of_checkIv2b iv2b_16 (by omega) h19
  by_cases h20 : n < 1972987
  · exact bound_of_checkIv2b iv2b_17 (by omega) h20
  by_cases h21 : n < 2480000
  · exact bound_of_checkIv2b iv2b_18 (by omega) h21
  exact bound_of_checkIv2b iv2b_19 (by omega) hhi

end Soundness

end A218797Core

theorem OMA.solution : OMA.R_oeis_a218797_R1_H2_R2.H2 := by
  intro n hn
  by_cases h1 : n < 35000
  · exact A218797Core.small_n_bound hn h1
  · by_cases h2 : n < 3000000
    · exact A218797Core.medium_n_bound (by omega) h2
    · exact A218797Part1.large_n_bound n (by omega)

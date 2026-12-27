import OMAStatements.S_oeis_a397242
import Mathlib

-- Credit: @Volkopat (original proof and recurrence)
-- Credit: @StarrySky123123 (finite truncation and Frobenius)
-- Source: https://oeis.org/A397242 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/64820

namespace OMA.P_oeis_a397242

open Classical

/-- Indicator of powers of 3 in `ZMod 3`. -/
private noncomputable def sInd (n : ℕ) : ZMod 3 :=
  if ∃ k : ℕ, n = 3 ^ k then 1 else 0

/-- Discrete convolution over `ZMod 3`. -/
private noncomputable def conv (f g : ℕ → ZMod 3) (n : ℕ) : ZMod 3 :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

private lemma sInd_zero : sInd 0 = 0 := by
  dsimp [sInd]
  rw [if_neg]
  rintro ⟨k, hk⟩
  exact absurd hk.symm (pow_ne_zero k (by norm_num))

private lemma pow3_inj {j k : ℕ} (h : 3 ^ j = 3 ^ k) : j = k :=
  Nat.pow_right_injective (by norm_num : 2 ≤ 3) h

/-- Distinct largest exponents give disjoint sums, since 2 · 3^k < 3^(k+1). -/
private lemma pow3_add_unique {j1 k1 j2 k2 : ℕ} (h1 : j1 ≤ k1) (h2 : j2 ≤ k2)
    (heq : 3 ^ j1 + 3 ^ k1 = 3 ^ j2 + 3 ^ k2) : j1 = j2 ∧ k1 = k2 := by
  have gap {a b c d : ℕ} (hl : a ≤ b) (h : b < d) : 3 ^ a + 3 ^ b < 3 ^ c + 3 ^ d := by
    have hp : 0 < 3 ^ b := by positivity
    calc
      _ ≤ 3 ^ b + 3 ^ b := Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hl) _
      _ < 3 ^ (b+1) := by rw [pow_succ]; omega
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) h
      _ ≤ _ := Nat.le_add_left _ _
  rcases lt_trichotomy k1 k2 with hl|he|hr
  · exact ((gap h1 hl).ne heq).elim
  · exact ⟨pow3_inj (by rw [he] at heq; omega), he⟩
  · exact ((gap h2 hr).ne heq.symm).elim

private lemma pow3_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private lemma pow3_ne_two_pow3 (j k : ℕ) : 3 ^ j ≠ 2 * 3 ^ k := by
  have := pow3_odd j
  omega

private lemma pow3_ne_sum_distinct {m j k : ℕ} (_hjk : j < k) :
    3 ^ m ≠ 3 ^ j + 3 ^ k := by
  have hm := pow3_odd m
  have hj := pow3_odd j
  have hk := pow3_odd k
  omega

private lemma two_pow3_ne_sum_distinct {m j k : ℕ} (hjk : j < k) : 2 * 3 ^ m ≠ 3 ^ j + 3 ^ k := by
  intro h
  have h2 : 3 ^ m + 3 ^ m = 3 ^ j + 3 ^ k := by omega
  obtain ⟨h1, h3⟩ := pow3_add_unique le_rfl (le_of_lt hjk) h2
  omega

private lemma conv_sInd_sInd (N : ℕ) :
    conv sInd sInd N =
      if ∃ k : ℕ, N = 2 * 3 ^ k then 1
      else if ∃ j k : ℕ, j < k ∧ N = 3 ^ j + 3 ^ k then 2 else 0 := by
  dsimp [conv]
  by_cases h2 : ∃ k : ℕ, N = 2 * 3 ^ k
  · rw [if_pos h2]
    obtain ⟨k, rfl⟩ := h2
    have hmem : 3 ^ k ∈ Finset.range (2 * 3 ^ k + 1) := by
      rw [Finset.mem_range]
      have : 0 < 3 ^ k := by positivity
      omega
    rw [Finset.sum_eq_single (3 ^ k)]
    · have hsub : 2 * 3 ^ k - 3 ^ k = 3 ^ k := by omega
      rw [hsub]
      simp [sInd]
    · intro i hi hne
      dsimp [sInd]
      split_ifs with h1 h3
      · exfalso
        obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h3
        have hlt : i ≤ 2 * 3 ^ k := by rw [Finset.mem_range] at hi; omega
        have hsum : 3 ^ a + 3 ^ b = 3 ^ k + 3 ^ k := by omega
        rcases le_total a b with hab | hba
        · obtain ⟨hka, _⟩ := pow3_add_unique hab le_rfl hsum
          exact hne (by rw [ha, hka])
        · obtain ⟨_, hka⟩ := pow3_add_unique (j2 := k) (k2 := k) hba le_rfl (by omega)
          exact hne (by rw [ha, hka])
      · simp
      · simp
      · simp
    · intro hnot; exact absurd hmem hnot
  · rw [if_neg h2]
    by_cases hsum : ∃ j k : ℕ, j < k ∧ N = 3 ^ j + 3 ^ k
    · rw [if_pos hsum]
      obtain ⟨j, k, hjk, rfl⟩ := hsum
      have hne_jk : 3 ^ j ≠ 3 ^ k := fun h => absurd (pow3_inj h) (by omega)
      have hmem_j : 3 ^ j ∈ Finset.range (3 ^ j + 3 ^ k + 1) := by
        rw [Finset.mem_range]
        have : 0 < 3 ^ k := by positivity
        omega
      have hmem_k : 3 ^ k ∈ Finset.range (3 ^ j + 3 ^ k + 1) := by
        rw [Finset.mem_range]
        have : 0 < 3 ^ j := by positivity
        omega
      have hpair : ∑ i ∈ Finset.range (3 ^ j + 3 ^ k + 1), sInd i * sInd (3 ^ j + 3 ^ k - i) =
          sInd (3 ^ j) * sInd (3 ^ j + 3 ^ k - 3 ^ j) +
          sInd (3 ^ k) * sInd (3 ^ j + 3 ^ k - 3 ^ k) := by
        rw [← Finset.sum_subset (s₁ := {3 ^ j, 3 ^ k}) (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)]
        · rw [Finset.sum_pair hne_jk]
        · intro i hi hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          dsimp [sInd]
          split_ifs with h1 h3
          · exfalso
            obtain ⟨a, ha⟩ := h1
            obtain ⟨b, hb⟩ := h3
            have hle : i ≤ 3 ^ j + 3 ^ k := by rw [Finset.mem_range] at hi; omega
            have heq : 3 ^ a + 3 ^ b = 3 ^ j + 3 ^ k := by omega
            rcases le_total a b with hab | hba
            · obtain ⟨haj, _⟩ := pow3_add_unique hab (le_of_lt hjk) heq
              exact hnot.1 (by rw [ha, haj])
            · obtain ⟨_, hak⟩ := pow3_add_unique hba (le_of_lt hjk) (by omega)
              exact hnot.2 (by rw [ha, hak])
          · simp
          · simp
          · simp
      rw [hpair, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
      have h1 : sInd (3 ^ j) = 1 := if_pos ⟨j, rfl⟩
      have h2' : sInd (3 ^ k) = 1 := if_pos ⟨k, rfl⟩
      rw [h1, h2']; decide
    · rw [if_neg hsum]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      dsimp [sInd]
      split_ifs with h1 h3
      · exfalso
        obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h3
        have hle : i ≤ N := by rw [Finset.mem_range] at hi; omega
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact hsum ⟨a, b, hab, by omega⟩
        · exact h2 ⟨a, by omega⟩
        · exact hsum ⟨b, a, hba, by omega⟩
      · simp
      · simp
      · simp

/-- Only coefficients through N enter a product in degree N. -/
private lemma finite_mul {p : ℕ} (P Q : Polynomial (ZMod p)) (f g : ℕ → ZMod p) (N : ℕ)
    (hP : ∀ i ≤ N, P.coeff i = f i) (hQ : ∀ i ≤ N, Q.coeff i = g i) :
    (P * Q).coeff N = ∑ i ∈ Finset.range (N+1), f i * g (N-i) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * Q.coeff j)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [hP i (by omega), hQ _ (by omega)]

open PowerSeries

variable {R : Type*} [CommRing R]

private noncomputable def D (F : PowerSeries R) := X * derivative R F

private lemma Dcoeff (F : PowerSeries R) (n : ℕ) :
    coeff n (D F) = (n : R) * coeff n F := by
  cases n <;> simp [D, coeff_succ_X_mul, coeff_derivative, mul_comm]

private lemma D_add (F G : PowerSeries R) : D (F+G) = D F + D G := by simp [D, mul_add]
private lemma D_sub (F G : PowerSeries R) : D (F-G) = D F - D G := by simp [D, mul_sub]
private lemma D_mul (F G : PowerSeries R) : D (F*G) = D F * G + F * D G := by
  simp only [D, Derivation.leibniz, smul_eq_mul]
  ring
private lemma D_one : D (1 : PowerSeries R) = 0 := by simp [D]
private lemma D_X : D (X : PowerSeries R) = X := by simp [D]

private noncomputable def series (p : ℕ) (b : ℕ → ℤ) : PowerSeries (ZMod p) :=
  mk fun n => (b n : ZMod p)

/-- Reduce the integral recurrence once in the power series ring. -/
private lemma equation (p c : ℕ) (hcp : 0 < c) (hc : (c : ZMod p) = 1)
    (b : ℕ → ℤ) (hb0 : b 0 = 0) (hb1 : b 1 = 1)
    (hr : ∀ n : ℕ, 2 ≤ n →
      b n = (c : ℤ) * ((n - 1 : ℕ) : ℤ) * b (n - 1) +
        ∑ k ∈ Finset.Icc 2 (n - 1),
          ((c * k ^ 2 - 1 : ℕ) : ℤ) * b k * ((n - k : ℕ) : ℤ) * b (n - k)) :
    let B := series p b
    B = X + (X + D (D B) - B) * D B := by
  intro B
  rw [show X + D (D B) - B = X + (D (D B) - B) by ring, add_mul]
  ext n
  rcases n with _ | m
  · simp [map_add, B, series, hb0, coeff_mul, Dcoeff]
  by_cases hm : m = 0
  · subst m
    rw [map_add,map_add,coeff_succ_X_mul,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (D (D B) - B) * coeff j (D B))]
    simp [B,series,hb0,hb1,Dcoeff,Finset.sum_range_succ]
  have h := congrArg (Int.cast (R := ZMod p)) (hr (m+1) (by omega))
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
    Nat.add_sub_cancel, hc, one_mul] at h
  have hB (j : ℕ) : coeff j B = (b j : ZMod p) := by simp [series,B]
  rw [hB,h,map_add,map_add,coeff_X,if_neg (by omega), zero_add,
    coeff_succ_X_mul, Dcoeff, hB, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (D (D B) - B) * coeff j (D B))]
  congr 1
  rw [← Finset.sum_subset (s₁ := Finset.Icc 2 m) (s₂ := Finset.range (m+2))]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi2 := (Finset.mem_Icc.mp hi).1
    have hpos : 1 ≤ c*i^2 := by exact Nat.succ_le_of_lt (by positivity)
    rw [map_sub,Dcoeff,Dcoeff,Dcoeff,hB,hB,Nat.cast_sub hpos, Nat.cast_mul, hc,
      Nat.cast_pow, Nat.cast_one]
    ring
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]; omega
  · intro i hi ho
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc] at ho
    rcases show i = 0 ∨ i = 1 ∨ i = m+1 by omega with rfl | rfl | rfl <;>
      simp [map_sub, Dcoeff, hB, hb0]

private lemma series_coeff {p : ℕ} (a b : ℕ → ℤ) (ha0 : a 0 = 1)
    (hab : ∀ n : ℕ, 1 ≤ n → a n = (n : ℤ) * b n) (n : ℕ) :
    (a n : ZMod p) = coeff n (1 + D (series p b)) := by
  cases n with
  | zero => simp [D, ha0]
  | succ n => rw [hab _ (by omega)]; simp [Dcoeff, series]

/-- The same Euler system gives the binary and ternary equations. -/
private lemma system (B : PowerSeries R)
    (h : B = X + (X + D (D B) - B) * D B) (h3 : D (D (D B)) = D B) :
    let S := 1 + D B
    let T := X + D (D B) - B
    D T = X ∧ D S = T * S ∧ (1 - X - T*T) * S = 1 := by
  intro S T
  have ht : D T = X := by rw [show T = X + D (D B) - B from rfl,
    D_sub, D_add, D_X, h3, add_sub_cancel_right]
  change B = X + T * D B at h
  have hs : D S = T * S := by
    dsimp [S,T]
    rw [D_add,D_one,zero_add]
    dsimp [T] at h
    linear_combination h
  have hd := congrArg D h
  rw [D_add,D_X,D_mul,ht] at hd
  have hr : D (D B) = T*S := by simpa only [S,D_add,D_one,zero_add] using hs
  rw [hr] at hd
  refine ⟨ht, hs, ?_⟩
  dsimp only [S] at hd ⊢
  linear_combination hd

/-- The auxiliary series T is the sum of monomials at powers of three. -/
private lemma cubic (B : PowerSeries (ZMod 3))
    (h : B = X + (X + D (D B) - B) * D B) :
    let T := X + D (D B) - B
    T^3 + X = T ∧ X^2 * (1+D B) = T*T + T^3 := by
  intro T
  have h3 : D (D (D B)) = D B := by
    ext n
    simp only [Dcoeff, ← mul_assoc]
    rw [show ∀ x : ZMod 3, x*x*x=x by decide]
  let S := 1+D B
  obtain ⟨ht, hs, hi⟩ := system B h h3
  change D T = X at ht
  change D S = T*S at hs
  change (1-X-T*T)*S = 1 at hi
  have hd := congrArg D hi
  rw [D_mul,D_sub,D_sub,D_one,D_X,D_mul,ht,hs] at hd
  have he : (T - X - T^3 - 3*T*X)*S = 0 := by linear_combination hd
  have hzero : (3 : PowerSeries (ZMod 3)) = 0 := by
    rw [show (3 : PowerSeries (ZMod 3)) = C 3 from rfl,
      show (3 : ZMod 3) = 0 by decide, map_zero]
  have hr : T - X - T^3 - 3*T*X = 0 := by
    linear_combination (1-X-T*T) * he - (T-X-T^3-3*T*X) * hi
  rw [hzero,zero_mul,zero_mul,sub_zero] at hr
  have hh : X = T - T^3 := by linear_combination -hr
  refine ⟨by linear_combination -hr, ?_⟩
  have hf : X^2 = (T*T+T^3) * (1-X-T*T) := by rw [hh]; ring
  change X^2 * S = _
  rw [hf,mul_assoc,hi,mul_one]

private lemma cube_coeff (T : PowerSeries (ZMod 3)) (N : ℕ) :
    coeff N (T^3) = if 3 ∣ N then coeff (N/3) T else 0 := by
  let P := PowerSeries.trunc (N+1) T
  have hp (i : ℕ) (hi : i ≤ N) : P.coeff i = coeff i T := by
    simp only [P,PowerSeries.coeff_trunc,if_pos (show i < N+1 by omega)]
  have hs (i : ℕ) (hi : i ≤ N) : (P*P).coeff i = coeff i (T*T) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => coeff j T * coeff k T)]
    exact finite_mul P P (fun j => coeff j T) (fun j => coeff j T) i
      (fun j hj => hp j (hj.trans hi)) (fun j hj => hp j (hj.trans hi))
  have hl : (P*(P*P)).coeff N = coeff N (T*(T*T)) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => coeff j T * coeff k (T*T))]
    exact finite_mul P _ _ _ N hp hs
  rw [show T^3 = T*(T*T) by ring, ← hl, show P*(P*P) = P^3 by ring,
    ← Polynomial.map_frobenius_expand 3, Polynomial.coeff_map,
    Polynomial.coeff_expand (by decide : 0 < 3), frobenius_def, hp (N/3) (by omega)]
  exact (show ∀ x : ZMod 3, x^3=x by decide) _

private lemma indicator (T : PowerSeries (ZMod 3)) (ht : T^3+X=T)
    (h0 : coeff 0 T = 0) (n : ℕ) : coeff n T = sInd n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn,h0,sInd_zero]
    have hc := congrArg (coeff n) ht
    rw [map_add,cube_coeff,coeff_X] at hc
    rw [← hc]
    by_cases h1 : n = 1
    · subst n
      rw [if_neg (by decide), if_pos rfl, zero_add]
      exact (show sInd 1 = 1 from if_pos ⟨0,rfl⟩).symm
    rw [if_neg h1,add_zero]
    by_cases h3 : 3 ∣ n
    · rw [if_pos h3, ih _ (by omega)]
      apply if_congr _ rfl rfl
      constructor
      · rintro ⟨k,hk⟩; exact ⟨k+1, by rw [pow_succ]; omega⟩
      · rintro ⟨_|k,hk⟩
        · rw [pow_zero] at hk; omega
        · exact ⟨k, by rw [pow_succ] at hk; omega⟩
    · rw [if_neg h3]
      symm
      apply if_neg
      rintro ⟨_|k,hk⟩
      · rw [pow_zero] at hk; omega
      · rw [pow_succ] at hk; omega

private lemma ternary (B : PowerSeries (ZMod 3))
    (h0 : coeff 0 B = 0) (h : B = X + (X+D (D B)-B)*D B) (n : ℕ) :
    coeff n (1+D B) = sInd (n+2) + conv sInd sInd (n+2) := by
  let T := X + D (D B) - B
  obtain ⟨ht,ha⟩ := cubic B h
  change T^3 + X = T at ht
  change X^2 * (1+D B) = T*T + T^3 at ha
  have hi := indicator T ht (by rw [show T = X + D (D B) - B from rfl, map_sub, map_add, Dcoeff, h0]; simp)
  have hh := congrArg (coeff (n+2)) ha
  rw [coeff_X_pow_mul, map_add _ (T*T) (T^3), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i T * coeff j T), show T^3 = T-X by linear_combination ht,
    map_sub, coeff_X, if_neg (by omega), sub_zero] at hh
  simp only [hi] at hh
  exact hh.trans (add_comm _ _)

private lemma residues (d : ℕ) :
    ((sInd d + conv sInd sInd d = 1) ↔ (∃ k, d = 3^k) ∨ (∃ k, d = 2*3^k)) ∧
    ((sInd d + conv sInd sInd d = 2) ↔ ∃ j k : ℕ, j < k ∧ d = 3^j + 3^k) := by
  rw [conv_sInd_sInd]
  dsimp [sInd]
  by_cases hp1 : ∃ k, d = 3 ^ k
  · have hnot2 : ¬ ∃ k, d = 2 * 3 ^ k := by
      obtain ⟨a, ha⟩ := hp1; rintro ⟨b, hb⟩; exact pow3_ne_two_pow3 a b (ha.symm.trans hb)
    have hnot3 : ¬ ∃ j k, j < k ∧ d = 3 ^ j + 3 ^ k := by
      obtain ⟨a, ha⟩ := hp1; rintro ⟨j, k, hjk, h⟩; exact pow3_ne_sum_distinct hjk (ha.symm.trans h)
    rw [if_pos hp1, if_neg hnot2, if_neg hnot3, add_zero]
    exact ⟨⟨fun _ => Or.inl hp1, fun _ => rfl⟩, ⟨fun h => absurd h (by decide), fun h => absurd h hnot3⟩⟩
  · by_cases hp2 : ∃ k, d = 2 * 3 ^ k
    · have hnot3 : ¬ ∃ j k, j < k ∧ d = 3 ^ j + 3 ^ k := by
        obtain ⟨a, ha⟩ := hp2; rintro ⟨j, k, hjk, h⟩; exact two_pow3_ne_sum_distinct hjk (ha.symm.trans h)
      rw [if_neg hp1, if_pos hp2, zero_add]
      exact ⟨⟨fun _ => Or.inr hp2, fun _ => rfl⟩, ⟨fun h => absurd h (by decide), fun h => absurd h hnot3⟩⟩
    · by_cases hp3 : ∃ j k, j < k ∧ d = 3 ^ j + 3 ^ k
      · rw [if_neg hp1, if_neg hp2, if_pos hp3, zero_add]
        exact ⟨⟨fun h => absurd h (by decide), fun h => by rcases h with h | h <;> contradiction⟩,
          ⟨fun _ => hp3, fun _ => rfl⟩⟩
      · rw [if_neg hp1, if_neg hp2, if_neg hp3, add_zero]
        exact ⟨⟨fun h => absurd h (by decide), fun h => by rcases h with h | h <;> contradiction⟩,
          ⟨fun h => absurd h (by decide), fun h => absurd h hp3⟩⟩

/-- In characteristic two, taking the square retains precisely even exponents.
This removes the pair cancellations in the Catalan recurrence. -/
private lemma catalan_mod2 (c : ℕ → ZMod 2) (hc0 : c 0 = 1)
    (hcrec : ∀ m : ℕ, 1 ≤ m → c m = ∑ j ∈ Finset.range m, c j * c (m - 1 - j)) :
    ∀ m : ℕ, c m = if ∃ k : ℕ, m + 1 = 2 ^ k then 1 else 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | n
    · rw [hc0, if_pos ⟨0, by norm_num⟩]
    let P := PowerSeries.trunc (n+1) (PowerSeries.mk c)
    have hp (i : ℕ) (hi : i ≤ n) : P.coeff i = c i := by
      simp only [P, PowerSeries.coeff_trunc, if_pos (show i < n+1 by omega), PowerSeries.coeff_mk]
    rw [hcrec (n+1) (by omega), Nat.add_sub_cancel, ← finite_mul P P c c n hp hp, ← sq,
      ← Polynomial.map_frobenius_expand 2, Polynomial.coeff_map,
      Polynomial.coeff_expand (by decide : 0 < 2), frobenius_def]
    by_cases he : 2 ∣ n
    · rw [if_pos he, hp _ (by omega), ih (n/2) (by omega)]
      have iff2 : (∃ k : ℕ, n/2 + 1 = 2^k) ↔ (∃ k : ℕ, n+1+1 = 2^k) := by
        constructor
        · rintro ⟨k,hk⟩; exact ⟨k+1, by rw [pow_succ]; omega⟩
        · rintro ⟨_|k,hk⟩
          · norm_num at hk
          · exact ⟨k, by rw [pow_succ] at hk; omega⟩
      rw [if_congr iff2 rfl rfl]
      split_ifs <;> simp
    · have hn : ¬ ∃ k : ℕ, n+1+1 = 2^k := by
        rintro ⟨_|k,hk⟩
        · norm_num at hk
        · rw [pow_succ] at hk
          omega
      simp [he, hn]

private lemma binary (B : PowerSeries (ZMod 2)) (h : B = X + (X+D (D B)-B)*D B) :
    ∀ n : ℕ, coeff n (1+D B) = if ∃ k : ℕ, n + 1 = 2 ^ k then 1 else 0 := by
  have h2 : D (D B) = D B := by
    ext n
    simp only [Dcoeff, ← mul_assoc]
    rw [show ∀ x : ZMod 2, x*x=x by decide]
  let T := X+D (D B)-B
  let S := 1+D B
  obtain ⟨ht,hs,_⟩ := system B h (by rw [h2,h2])
  change D T = X at ht
  change D S = T*S at hs
  change B = X + T * D B at h
  have hd := congrArg D h
  rw [D_add,D_X,D_mul,ht,h2] at hd
  have hds : D S = D B := by dsimp [S]; rw [D_add,D_one,h2,zero_add]
  rw [hds] at hs
  have hv : T = X*S := by
    dsimp [T,S]
    rw [h2]
    linear_combination hd - h
  have hcat : S = 1+X*S^2 := by
    rw [hv] at hs
    change 1+D B = 1+X*S^2
    rw [hs,mul_assoc,sq]
  apply catalan_mod2 (fun n => coeff n S)
  · simp [S,D]
  · intro m hm
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hq := congrArg (coeff (n+1)) hcat
    rw [map_add _ 1 (X * S^2),coeff_one,if_neg (by omega),zero_add,coeff_succ_X_mul,sq,
      coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i S * coeff j S)] at hq
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hq

private lemma odd_iff (x : ℤ) : Odd x ↔ (x : ZMod 2) = 1 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  constructor
  · rintro ⟨t, ht⟩
    rw [ht, Int.cast_add, Int.cast_mul, Int.cast_ofNat, h2, zero_mul, zero_add, Int.cast_one]
  · intro h
    rcases Int.even_or_odd x with ⟨t, ht⟩ | hodd
    · exfalso
      rw [ht, Int.cast_add, ← two_mul, h2, zero_mul] at h
      exact zero_ne_one h
    · exact hodd

private lemma prove_a397242
    (a : ℕ → ℤ) (ha0 : a 0 = 1) (ha1 : a 1 = 1)
    (harec : ∀ n : ℕ, 2 ≤ n →
      (a n : ℚ) = (n : ℚ) * ((a (n - 1) : ℚ) +
        ∑ k ∈ Finset.Icc 2 (n - 1),
          ((k ^ 2 - 1 : ℕ) : ℚ) / (k : ℚ) * (a k : ℚ) * (a (n - k) : ℚ))) :
    (∀ n : ℕ, Odd (a n) ↔ ∃ k : ℕ, n + 1 = 2 ^ k) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((a n : ZMod 3) = 1 ↔ (∃ k : ℕ, n + 2 = 3 ^ k) ∨ (∃ k : ℕ, n + 2 = 2 * 3 ^ k)) ∧
      ((a n : ZMod 3) = 2 ↔ ∃ j k : ℕ, j < k ∧ n + 2 = 3 ^ j + 3 ^ k)) := by
  -- Step 1: Prove `∀ n ≥ 1, (n : ℤ) ∣ a n` by strong induction.
  have hdvd : ∀ n : ℕ, 1 ≤ n → ((n : ℤ) ∣ a n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1; simp [ha1]
      · have hn2 : 2 ≤ n := by omega
        have hrec := harec n hn2
        have hsum_int : ∑ k ∈ Finset.Icc 2 (n - 1),
            ((k ^ 2 - 1 : ℕ) : ℚ) / (k : ℚ) * (a k : ℚ) * (a (n - k) : ℚ) =
            ((∑ k ∈ Finset.Icc 2 (n - 1),
              ((k ^ 2 - 1 : ℕ) : ℤ) * (a k / (k : ℤ)) * a (n - k) : ℤ) : ℚ) := by
          push_cast
          refine Finset.sum_congr rfl (fun k hk => ?_)
          simp only [Finset.mem_Icc] at hk
          have hkd := ih k (by omega) (by omega)
          have hkeq : (a k : ℚ) = (k : ℚ) * ((a k / (k : ℤ) : ℤ) : ℚ) := by
            have hz : a k = (k : ℤ) * (a k / (k : ℤ)) := (Int.mul_ediv_cancel' hkd).symm
            exact_mod_cast hz
          have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [hkeq]
          field_simp [hk0]
        rw [hsum_int] at hrec
        have heq_z : a n = (n : ℤ) * (a (n - 1) +
            ∑ k ∈ Finset.Icc 2 (n - 1), ((k ^ 2 - 1 : ℕ) : ℤ) * (a k / (k : ℤ)) * a (n - k)) := by
          exact_mod_cast hrec
        exact ⟨_, heq_z⟩
  -- Define `b n = a n / n`, so `a n = n * b n` for `n ≥ 1` and `b` satisfies the pure integer recurrence.
  let b : ℕ → ℤ := fun n => a n / (n : ℤ)
  have hab : ∀ n : ℕ, 1 ≤ n → a n = (n : ℤ) * b n := fun n hn =>
    (Int.mul_ediv_cancel' (hdvd n hn)).symm
  have hb1 : b 1 = 1 := by simp [b, ha1]
  have hbrec : ∀ n : ℕ, 2 ≤ n →
      b n = ((n - 1 : ℕ) : ℤ) * b (n - 1) +
        ∑ k ∈ Finset.Icc 2 (n - 1),
          ((k ^ 2 - 1 : ℕ) : ℤ) * b k * ((n - k : ℕ) : ℤ) * b (n - k) := by
    intro n hn2
    have hrec := harec n hn2
    have hsum_int : ∑ k ∈ Finset.Icc 2 (n - 1),
        ((k ^ 2 - 1 : ℕ) : ℚ) / (k : ℚ) * (a k : ℚ) * (a (n - k) : ℚ) =
        ((∑ k ∈ Finset.Icc 2 (n - 1),
          ((k ^ 2 - 1 : ℕ) : ℤ) * b k * ((n - k : ℕ) : ℤ) * b (n - k) : ℤ) : ℚ) := by
      push_cast
      refine Finset.sum_congr rfl (fun k hk => ?_)
      simp only [Finset.mem_Icc] at hk
      have hkeq : (a k : ℚ) = (k : ℚ) * (b k : ℚ) := by exact_mod_cast hab k (by omega)
      have hnkeq : (a (n - k) : ℚ) = ((n - k : ℕ) : ℚ) * (b (n - k) : ℚ) := by
        exact_mod_cast hab (n - k) (by omega)
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hkeq, hnkeq]
      field_simp [hk0]
    have ha1_eq : (a (n - 1) : ℚ) = ((n - 1 : ℕ) : ℚ) * (b (n - 1) : ℚ) := by
      exact_mod_cast hab (n - 1) (by omega)
    have han_eq : (a n : ℚ) = (n : ℚ) * (b n : ℚ) := by exact_mod_cast hab n (by omega)
    rw [hsum_int, ha1_eq, han_eq] at hrec
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq : (b n : ℚ) = ((n - 1 : ℕ) : ℚ) * (b (n - 1) : ℚ) +
        ((∑ k ∈ Finset.Icc 2 (n - 1),
          ((k ^ 2 - 1 : ℕ) : ℤ) * b k * ((n - k : ℕ) : ℤ) * b (n - k) : ℤ) : ℚ) :=
      mul_left_cancel₀ hn0 hrec
    exact_mod_cast hq
  have hb0 : b 0 = 0 := by simp [b]
  have eqn (p : ℕ) := equation p 1 (by decide) (by simp) b hb0 hb1
    (by simpa only [Nat.cast_one, one_mul] using hbrec)
  constructor
  · intro n
    rw [odd_iff, series_coeff a b ha0 hab, binary _ (eqn 2)]
    split_ifs with hx <;> simp [hx]
  · intro n _
    rw [series_coeff a b ha0 hab, ternary _ (by simp [series,hb0]) (eqn 3)]
    exact residues _

end OMA.P_oeis_a397242

theorem OMA.solution : type_of% @OMA.S_oeis_a397242.main := by
  intro a ha0 ha1 harec
  have h := OMA.P_oeis_a397242.prove_a397242 a ha0 ha1 harec
  exact ⟨h.1, fun n hn => (h.2 n hn).1, fun n hn => (h.2 n hn).2⟩

import OMAReductions.R_oeis_a003001_R1_H1_R2

/-!
Structural reduction of the 5-power branch `oeis-a003001.R1.H1.R2.H2`:
Because `{1, 3, 5, 7, 9}` is a complete residue system modulo `5`, an all-odd
number divisible by `5^k` has a UNIQUE bottom `k`-digit suffix `oddSuffix k`.
In particular, the `15^j`-branching 4-digit suffix filter collapses to the
single closed-form value `oddSuffix (4 * j)`, and `P % 10^a = oddSuffix a`.
When `a > 0` and `P` contains an even digit, `10 ∣ p10 P` holds automatically.
-/

namespace OMA.R_oeis_a003001_R1_H1_R2_H2_R1
open OMA.S_oeis_a003001 Finset

/-- The unique `k`-digit number with all odd base-10 digits divisible by `5^k`. -/
private def oddSuffix : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let s := oddSuffix k
    s + 10^k * (∑ d ∈ (range 10).filter (fun d => d % 2 = 1 ∧ 5^(k+1) ∣ s + 10^k * d), d)

private lemma odd_digit_mod5_unique {a b : ℕ}
    (ha : a < 10) (hb : b < 10) (oa : a % 2 = 1) (ob : b % 2 = 1) (h : a % 5 = b % 5) :
    a = b := by
  omega

theorem oddSuffix_props (k : ℕ) :
    oddSuffix k < 10^k ∧ 5^k ∣ oddSuffix k ∧
    ∀ i < k, (oddSuffix k / 10^i % 10) % 2 = 1 := by
  induction k with
  | zero => simp [oddSuffix]
  | succ k ih =>
    obtain ⟨hlt, hdvd, hodd⟩ := ih
    obtain ⟨q, hq⟩ := hdvd
    have h10 : (10 : ℕ)^k = 5^k * 2^k := by rw [← mul_pow]; norm_num
    obtain ⟨d0, hd0_lt, hd0_odd, hd0_mod⟩ :
        ∃ d0 < 10, d0 % 2 = 1 ∧ 5^(k+1) ∣ oddSuffix k + 10^k * d0 := by
      have hex : ∃ d ∈ ({1, 3, 5, 7, 9} : Finset ℕ), 5 ∣ q + 2^k * d := by
        have : ∀ r : ℕ, r < 5 → ∃ d ∈ ({1, 3, 5, 7, 9} : Finset ℕ), (r + (2^k % 5) * d) % 5 = 0 := by
          have hk : 2^k % 5 = 1 ∨ 2^k % 5 = 2 ∨ 2^k % 5 = 3 ∨ 2^k % 5 = 4 := by
            have hnz : 2^k % 5 ≠ 0 := by
              intro hz
              have h5 : 5 ∣ 2^k := Nat.dvd_of_mod_eq_zero hz
              have := (by decide : Nat.Prime 5).dvd_of_dvd_pow h5
              norm_num at this
            omega
          intro r hr
          rcases hk with h2 | h2 | h2 | h2 <;> rw [h2] <;> interval_cases r <;> decide
        obtain ⟨d, hd, hmod⟩ := this (q % 5) (Nat.mod_lt q (by decide))
        refine ⟨d, hd, Nat.dvd_of_mod_eq_zero ?_⟩
        simpa [Nat.add_mod, Nat.mul_mod] using hmod
      obtain ⟨d, hd, hd5⟩ := hex
      refine ⟨d, ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
      · rw [hq, h10, pow_succ, show 5^k * q + 5^k * 2^k * d = 5^k * (q + 2^k * d) by ring]
        exact Nat.mul_dvd_mul_left (5^k) hd5
    have hfilt : (range 10).filter (fun d => d % 2 = 1 ∧ 5^(k+1) ∣ oddSuffix k + 10^k * d) = {d0} := by
      ext d
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hd_lt, hd_o, hd_d⟩
        have hm : 5^(k+1) ∣ oddSuffix k + 10^k * d ∧ 5^(k+1) ∣ oddSuffix k + 10^k * d0 := ⟨hd_d, hd0_mod⟩
        have hmeq : oddSuffix k + 10^k * d ≡ oddSuffix k + 10^k * d0 [MOD 5^(k+1)] :=
          (Nat.modEq_zero_iff_dvd.mpr hm.1).trans (Nat.modEq_zero_iff_dvd.mpr hm.2).symm
        rw [hq, h10, show 5^k * q + 5^k * 2^k * d = 5^k * q + 5^k * (2^k * d) by ring,
          show 5^k * q + 5^k * 2^k * d0 = 5^k * q + 5^k * (2^k * d0) by ring] at hmeq
        have hc1 := Nat.ModEq.add_left_cancel' (5^k * q) hmeq
        rw [pow_succ] at hc1
        have hc2 := Nat.ModEq.mul_left_cancel' (pow_ne_zero k (by decide : 5 ≠ 0)) hc1
        have hc3 : d ≡ d0 [MOD 5] :=
          Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 5 2).pow_right k) hc2
        exact odd_digit_mod5_unique hd_lt hd0_lt hd_o hd0_odd hc3
      · rintro rfl; exact ⟨hd0_lt, hd0_odd, hd0_mod⟩
    have heq : oddSuffix (k + 1) = oddSuffix k + 10^k * d0 := by
      simp [oddSuffix, hfilt]
    rw [heq]
    refine ⟨?_, hd0_mod, ?_⟩
    · have : 10^k * d0 + 10^k ≤ 10^k * 10 := by
        have := Nat.mul_le_mul_left (10^k) (show d0 + 1 ≤ 10 by omega)
        linarith
      rw [pow_succ]; omega
    · intro i hi
      by_cases hil : i < k
      · have hp : (10 : ℕ)^k = 10^i * 10^(k - i) := by rw [← pow_add]; congr 1; omega
        have hd : 10 ∣ 10^(k - i) := dvd_pow_self 10 (by omega)
        rw [hp, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < 10) i)]
        obtain ⟨t, ht⟩ := hd
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
        exact hodd i hil
      · have hie : i = k := by omega
        subst hie
        rw [Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < 10) i),
          Nat.div_eq_of_lt hlt, zero_add, Nat.mod_eq_of_lt hd0_lt]
        exact hd0_odd

/-- Uniqueness: any `x < 10^k` divisible by `5^k` with all `k` base-10 digits odd equals `oddSuffix k`. -/
theorem oddSuffix_unique (k x : ℕ) (hlt : x < 10^k) (hdvd : 5^k ∣ x)
    (hodd : ∀ i < k, (x / 10^i % 10) % 2 = 1) : x = oddSuffix k := by
  induction k generalizing x with
  | zero => simp at hlt; simp [oddSuffix, hlt]
  | succ k ih =>
    have hlow_lt : x % 10^k < 10^k := Nat.mod_lt x (pow_pos (by decide) k)
    have hlow_dvd : 5^k ∣ x % 10^k := by
      have h5x : 5^k ∣ x := dvd_trans (pow_dvd_pow 5 (Nat.le_succ k)) hdvd
      have h510 : 5^k ∣ 10^k := pow_dvd_pow_of_dvd (by decide) k
      exact (Nat.dvd_mod_iff h510).mpr h5x
    have hlow_odd : ∀ i < k, ((x % 10^k) / 10^i % 10) % 2 = 1 := by
      intro i hi
      have hp : (10 : ℕ)^k = 10^i * 10^(k - i) := by rw [← pow_add]; congr 1; omega
      have : (x % 10^k) / 10^i % 10 = x / 10^i % 10 := by
        rw [hp, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))]
      rw [this]; exact hodd i (by omega)
    have hlow_eq : x % 10^k = oddSuffix k := ih (x % 10^k) hlow_lt hlow_dvd hlow_odd
    have hd_lt : x / 10^k < 10 := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hlt)
    have hd_odd : (x / 10^k) % 2 = 1 := by simpa [Nat.mod_eq_of_lt hd_lt] using hodd k (Nat.lt_succ_self k)
    have hsplit : oddSuffix k + 10^k * (x / 10^k) = x := by
      rw [← hlow_eq, add_comm]; exact Nat.div_add_mod x (10^k)
    have hhd : 5^(k+1) ∣ oddSuffix k + 10^k * (x / 10^k) := by rwa [hsplit]
    obtain ⟨_, hs_dvd, hs_odd⟩ := oddSuffix_props (k + 1)
    have hmeq : oddSuffix (k + 1) = oddSuffix k + 10^k * (oddSuffix (k + 1) / 10^k) := by
      have hs_lt := (oddSuffix_props k).1
      set d0 := ∑ d ∈ (range 10).filter (fun d => d % 2 = 1 ∧ 5^(k+1) ∣ oddSuffix k + 10^k * d), d
      have hs1 : oddSuffix (k + 1) = oddSuffix k + 10^k * d0 := rfl
      have hdiv : oddSuffix (k + 1) / 10^k = d0 := by
        rw [hs1, Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < 10) k),
          Nat.div_eq_of_lt hs_lt, zero_add]
      rw [hdiv, hs1]
    have hd0_lt : oddSuffix (k + 1) / 10^k < 10 :=
      Nat.div_lt_of_lt_mul (by have := (oddSuffix_props (k + 1)).1; rwa [pow_succ] at this)
    have hd0_odd : (oddSuffix (k + 1) / 10^k) % 2 = 1 := by
      simpa [Nat.mod_eq_of_lt hd0_lt] using hs_odd k (Nat.lt_succ_self k)
    have hd0_dvd : 5^(k+1) ∣ oddSuffix k + 10^k * (oddSuffix (k + 1) / 10^k) := by
      rwa [← hmeq]
    obtain ⟨q, hq⟩ := (oddSuffix_props k).2.1
    have h10 : (10 : ℕ)^k = 5^k * 2^k := by rw [← mul_pow]; norm_num
    set dx := x / 10^k
    set dy := oddSuffix (k + 1) / 10^k
    have hc := (Nat.modEq_zero_iff_dvd.mpr hhd).trans (Nat.modEq_zero_iff_dvd.mpr hd0_dvd).symm
    rw [hq, h10, show 5^k * q + 5^k * 2^k * dx = 5^k * q + 5^k * (2^k * dx) by ring,
      show 5^k * q + 5^k * 2^k * dy = 5^k * q + 5^k * (2^k * dy) by ring] at hc
    have hc1 := Nat.ModEq.add_left_cancel' (5^k * q) hc
    rw [pow_succ] at hc1
    have hc2 := Nat.ModEq.mul_left_cancel' (pow_ne_zero k (by decide : 5 ≠ 0)) hc1
    have hc3 := Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 5 2).pow_right k) hc2
    have hdeq : dx = dy := odd_digit_mod5_unique hd_lt hd0_lt hd_odd hd0_odd hc3
    rw [← hsplit, hdeq, ← hmeq]

private lemma odd_of_digits_odd {P i : ℕ} (hP : P ≠ 0) (hi : 10^i ≤ P)
    (hodd : ∀ d ∈ Nat.digits 10 P, Odd d) : (P / 10^i % 10) % 2 = 1 := by
  have hdiv_pos : 0 < P / 10^i := Nat.div_pos hi (pow_pos (by decide) i)
  have hmem : (P / 10^i) % 10 ∈ Nat.digits 10 (P / 10^i) := by
    rw [Nat.digits_def' (by decide : 1 < 10) hdiv_pos]
    exact List.mem_cons_self
  have hsub : Nat.digits 10 (P / 10^i) ⊆ Nat.digits 10 P := by
    clear hdiv_pos hmem hodd
    induction i generalizing P with
    | zero => simp
    | succ i ih =>
      have hp : P / 10^(i+1) = (P / 10) / 10^i := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      have hPpos : 0 < P := Nat.pos_of_ne_zero hP
      have hP10 : 10 ≤ P := le_trans (Nat.le_self_pow (Nat.succ_ne_zero i) 10) hi
      have hq : P / 10 ≠ 0 := by omega
      have hqi : 10^i ≤ P / 10 := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
        (by rwa [pow_succ] at hi)
      intro d hd
      rw [hp] at hd
      have h1 := ih hq hqi hd
      rw [Nat.digits_def' (by decide : 1 < 10) hPpos]
      exact List.mem_cons_of_mem _ h1
  exact Nat.odd_iff.mp (hodd _ (hsub hmem))

private lemma oddSuffix_eq_suf (k : ℕ) :
    oddSuffix k = Nat.rec 0 (fun k s =>
      s + 10^k * (∑ d ∈ (range 10).filter (fun d => d % 2 = 1 ∧ 5^(k+1) ∣ s + 10^k * d), d)) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [oddSuffix, ih]

/-- All-odd 5-power branch: the bottom `4*j` (and in fact bottom `k` for every `k ≤ a` with `10^k ≤ P`) digits are uniquely forced to `oddSuffix`. -/
def H1 : Prop :=
  let suf : ℕ → ℕ := Nat.rec 0 (fun k s =>
    s + 10^k * (∑ d ∈ (range 10).filter (fun d => d % 2 = 1 ∧ 5^(k+1) ∣ s + 10^k * d), d))
  ∃ N : ℕ, ∀ j h a u v : ℕ, 0 < h → 0 < a → 4 * j ≤ a → (a < 4 * (j + 1) ∨ h < 10000) →
    let P := h * 10000^j + suf (4 * j)
    P = 5^a * 3^u * 7^v →
    (∀ d ∈ Nat.digits 10 P, Odd d) →
    (∀ k ≤ a, 10^k ≤ P → P % 10^k = suf k) →
    10 ≤ p10 P → p10^[10] P < 10 → P ≤ N

/-- Remaining 5-power cases: either `a > 0` with an even digit (forcing `10 ∣ p10 P`), or `a = 0` (`3^u * 7^v`). -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ a u v : ℕ,
    let P := 5^a * 3^u * 7^v
    0 ∉ Nat.digits 10 P →
    ((0 < a ∧ ∃ d ∈ Nat.digits 10 P, Even d) ∨ (a = 0 ∧ p10^[10] P < 10)) →
    10 ≤ p10 P → P ≤ N

theorem main : H1 → H2 → OMA.R_oeis_a003001_R1_H1_R2.H2 := by
  intro ⟨N1, h1⟩ ⟨N2, h2⟩
  refine ⟨max N1 N2, ?_⟩
  intro j h hh r hr P ⟨a, u, v, hPeq, h4ja, hbound⟩ hlo hhi
  have hPpos : 0 < P := by
    dsimp [P]; exact Nat.add_pos_left (Nat.mul_pos hh (pow_pos (by decide) j)) r
  have hPnz : P ≠ 0 := hPpos.ne'
  have hnz0 : 0 ∉ Nat.digits 10 P := by
    intro hm
    have : p10 P = 0 := by simp [p10, hPnz, List.prod_eq_zero_iff.mpr hm]
    omega
  by_cases ha0 : a = 0
  · have hstep := h2 a u v
    dsimp only at hstep
    rw [← hPeq] at hstep
    exact le_trans (hstep hnz0 (Or.inr ⟨ha0, hhi⟩) hlo) (le_max_right N1 N2)
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
    by_cases hev : ∃ d ∈ Nat.digits 10 P, Even d
    · have hstep := h2 a u v
      dsimp only at hstep
      rw [← hPeq] at hstep
      exact le_trans (hstep hnz0 (Or.inl ⟨hapos, hev⟩) hlo) (le_max_right N1 N2)
    · have hall : ∀ d ∈ Nat.digits 10 P, Odd d := fun d hd =>
        Nat.not_even_iff_odd.mp (fun he => hev ⟨d, hd, he⟩)
      have hr_mem := mem_filter.mp hr
      have hr_lt : r < 10^(4 * j) := by
        have := mem_range.mp hr_mem.1
        rwa [show (10000 : ℕ)^j = 10^(4 * j) by rw [show (10000 : ℕ) = 10^4 by decide, ← pow_mul]] at this
      have hr_dvd : 5^(4 * j) ∣ r := by
        have := hr_mem.2.1
        rwa [show (625 : ℕ)^j = 5^(4 * j) by rw [show (625 : ℕ) = 5^4 by decide, ← pow_mul]] at this
      have hr_eq : r = oddSuffix (4 * j) := by
        apply oddSuffix_unique (4 * j) r hr_lt hr_dvd
        intro i hi
        have hp_pow : (10000 : ℕ)^j = 10^(4 * j) := by
          rw [show (10000 : ℕ) = 10^4 by decide, ← pow_mul]
        have hP_ge : 10^i ≤ P := by
          have : 10^(4 * j) ≤ P := by
            calc 10^(4 * j) = 1 * 10000^j := by rw [one_mul, hp_pow]
              _ ≤ h * 10000^j := Nat.mul_le_mul_right _ hh
              _ ≤ P := Nat.le_add_right _ _
          exact le_trans (Nat.pow_le_pow_right (by decide) hi.le) this
        have hdig := odd_of_digits_odd hPnz hP_ge hall
        have hP_mod : P / 10^i % 10 = r / 10^i % 10 := by
          have h10j : (10000 : ℕ)^j = 10^i * 10^(4 * j - i) := by
            rw [hp_pow, ← pow_add]; congr 1; omega
          have : P = r + 10^i * (h * 10^(4 * j - i)) := by
            dsimp [P]; rw [h10j]; ring
          rw [this, Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < 10) i)]
          obtain ⟨t, ht⟩ := dvd_pow_self 10 (show 4 * j - i ≠ 0 by omega)
          rw [show h * 10^(4 * j - i) = 10 * (h * t) by rw [ht]; ring, Nat.add_mul_mod_self_left]
        rwa [← hP_mod]
      have hPa_eq : ∀ k ≤ a, 10^k ≤ P → P % 10^k = oddSuffix k := by
        intro k hka hkP
        apply oddSuffix_unique k (P % 10^k) (Nat.mod_lt P (pow_pos (by decide) k))
        · have h5P : 5^k ∣ P := dvd_trans (pow_dvd_pow 5 hka)
            (by rw [hPeq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
          exact (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide) k)).mpr h5P
        · intro i hi
          have : (P % 10^k) / 10^i % 10 = P / 10^i % 10 := by
            have hp : (10 : ℕ)^k = 10^i * 10^(k - i) := by rw [← pow_add]; congr 1; omega
            rw [hp, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))]
          rw [this]
          exact odd_of_digits_odd hPnz (le_trans (Nat.pow_le_pow_right (by decide) hi.le) hkP) hall
      have := h1 j h a u v hh hapos h4ja hbound
        (by simpa [P, hr_eq, oddSuffix_eq_suf] using hPeq)
        (by simpa [P, hr_eq, oddSuffix_eq_suf] using hall)
        (by simpa [P, hr_eq, oddSuffix_eq_suf] using hPa_eq)
        (by simpa [P, hr_eq, oddSuffix_eq_suf] using hlo)
        (by simpa [P, hr_eq, oddSuffix_eq_suf] using hhi)
      dsimp only at this
      rw [← oddSuffix_eq_suf, ← hr_eq] at this
      omega

end OMA.R_oeis_a003001_R1_H1_R2_H2_R1

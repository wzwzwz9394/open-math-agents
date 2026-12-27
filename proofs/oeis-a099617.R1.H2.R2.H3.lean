import OMAReductions.R_oeis_a099617_R1_H2_R2

-- Credit: @thematthewdunlop-cpu

/-!
For odd r ≤ 15 only seven pairs (p,r) with p odd survive the first
divisibility test. A calculation modulo p² excludes each pair and
therefore all the corresponding cofactor progressions. All numerical
certificates reduce in the kernel.
-/

open Finset

namespace SmallResidue

private def tab (n : ℕ) : ℕ :=
  [1, 1, 1, 2, 5, 16, 61, 272, 1385, 7936, 50521, 353792, 2702765, 22368256,
    199360981, 1903757312].getD n 0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private lemma tab_rec : ∀ m : Fin 15, 1 ≤ m.val →
    2 * tab (m.val+1) = ∑ j ∈ range (m.val+1),
      m.val.choose j * tab j * tab (m.val-j) := by
  decide +kernel

private lemma agree (E : ℕ → ℕ) (h0 : E 0 = 1) (h1 : E 1 = 1)
    (recE : ∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ range (m + 1), m.choose j * E j * E (m - j))
    (n : ℕ) (hn : n ≤ 15) : E n = tab n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 =>
      have ht : 2 * tab (k+2) = ∑ j ∈ range (k+2),
          (k+1).choose j * tab j * tab (k+1-j) :=
        tab_rec ⟨k+1, by omega⟩ (Nat.succ_pos k)
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [recE (k+1) (Nat.succ_pos k), ht]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [ih j (by omega) (by omega), ih (k+1-j) (by omega) (by omega)]

private lemma classify {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : Odd r)
    (hb : r ≤ 15) (hd : p ∣ tab r) :
    (p = 17 ∧ r = 7) ∨ (p = 31 ∧ r = 9) ∨ (p = 691 ∧ r = 11) ∨
      (p = 43 ∧ r = 13) ∨ (p = 127 ∧ r = 13) ∨ (p = 257 ∧ r = 15) ∨ (p = 3617 ∧ r = 15) := by
  have h2 : ¬ p ∣ 2 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    have := Nat.odd_iff.mp op
    omega
  have remove (j k : ℕ) (h : p ∣ 2^j*k) : p ∣ k :=
    (hp.dvd_mul.mp h).resolve_left (fun hh => h2 (hp.dvd_of_dvd_pow hh))
  have := Nat.odd_iff.mp hr
  have cases : r=1 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=9 ∨ r=11 ∨ r=13 ∨ r=15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hp.not_dvd_one hd).elim
  · exact (h2 hd).elim
  · exact (h2 (hp.dvd_of_dvd_pow (n := 4) hd)).elim
  · have h := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp (remove 4 17 hd)
    exact .inl ⟨h, rfl⟩
  · have h := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 31)).mp (remove 8 31 hd)
    exact .inr (.inl ⟨h, rfl⟩)
  · have h := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 691)).mp
      (remove 9 691 hd)
    exact .inr (.inr (.inl ⟨h, rfl⟩))
  · rcases hp.dvd_mul.mp (remove 12 (43*127) hd) with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp h
      exact .inr (.inr (.inr (.inl ⟨he, rfl⟩)))
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 127)).mp h
      exact .inr (.inr (.inr (.inr (.inl ⟨he, rfl⟩))))
  · rcases hp.dvd_mul.mp (remove 11 (257*3617) hd) with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 257)).mp h
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨he, rfl⟩)))))
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3617)).mp h
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨he, rfl⟩)))))

/-- Use natural-number arithmetic for exact evaluation in the kernel. -/
private def natAlt (q n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (natAlt q n k + (q-1)^(k%2) * ((2*k)^n % q)) % q

private lemma cast_alt {q : ℕ} (hq : 0 < q) (n k : ℕ) :
    (natAlt q n k : ZMod q) =
      ∑ j ∈ range k, (-1 : ZMod q)^j * (2 * (j : ZMod q))^n := by
  induction k with
  | zero => simp [natAlt]
  | succ k ih =>
    rw [natAlt, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hq, ZMod.natCast_self, Nat.cast_one,
      zero_sub, ← neg_one_pow_eq_pow_mod_two, Nat.cast_mul, Nat.cast_ofNat, ih,
      sum_range_succ]

private lemma certificate {p n z : ℕ} (hp : 0 < p) (hc : natAlt (p^2) n p = z)
    (hz : ¬ p^2 ∣ z) :
    (∑ j ∈ range p, (-1 : ZMod (p^2))^j * (2 * (j : ZMod (p^2)))^n) ≠ 0 := by
  rw [← cast_alt (pow_pos hp 2), hc, Ne, ZMod.natCast_eq_zero_iff]
  exact hz

end SmallResidue

open SmallResidue

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a099617_R1_H2_R2.H3 := by
  intro E h0 h1 recE p r hp op hr _hrp hb hd
  rw [agree E h0 h1 recE r hb] at hd
  rcases classify hp op hr hb hd with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact certificate (z := 34) hp.pos (by decide +kernel) (by decide)
  · exact certificate (z := 744) hp.pos (by decide +kernel) (by decide)
  · exact certificate (z := 99504) hp.pos (by decide +kernel) (by decide)
  · exact certificate (z := 860) hp.pos (by decide +kernel) (by decide)
  · exact certificate (z := 8255) hp.pos (by decide +kernel) (by decide)
  · exact certificate (z := 30583) hp.pos (by decide +kernel) (by decide)
  · exact certificate (z := 11317593) hp.pos (by decide +kernel) (by decide)

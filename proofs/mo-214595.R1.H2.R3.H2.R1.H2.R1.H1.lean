import OMAReductions.R_mo_214595_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_214595_R1_H2_R3_H2_R1_H2_R1_H1

open private hasFactor in OMA.R_mo_214595_R1_H2_R3_H2_R1_H2_R1.H1
open private factorResidue powerResidue squareMod in hasFactor

private theorem p_ne_two_of_offset {p r k : ℕ} (hk : Odd k)
    (hd : p ∣ 10 ^ 2 ^ r + k) : p ≠ 2 := by
  intro he
  subst p
  have hpow := (by decide : 2 ∣ (10 : ℕ)).pow (pow_ne_zero r (by decide : (2 : ℕ) ≠ 0))
  exact hk.not_two_dvd_nat ((Nat.dvd_add_iff_right hpow).mpr hd)

private theorem neg_one_ne_one_mod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (-1 : ZMod p) ≠ 1 := by
  intro h
  have hzero : (2 : ZMod p) = 0 := by
    calc
      (2 : ZMod p) = 1 + 1 := by norm_num
      _ = -1 + 1 := congrArg (· + 1) h.symm
      _ = 0 := by simp
  exact hp2 (le_antisymm (Nat.le_of_dvd (by decide)
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hzero))) hp.two_le)

private theorem order_divisibility {p r : ℕ} (hp : p.Prime)
    (hd : p ∣ 10 ^ 2 ^ r + 1) : 2 ^ (r + 1) ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := 10
  have ha : a ^ 2 ^ r = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).2 hd
    exact eq_neg_of_add_eq_zero_left (by simpa [a] using h)
  have hp2 := p_ne_two_of_offset (by decide : Odd (1 : ℕ)) hd
  have hneg := neg_one_ne_one_mod hp hp2
  have hpow : a ^ 2 ^ (r + 1) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, ha, neg_one_sq]
  have horder : orderOf a = 2 ^ (r + 1) := by
    obtain ⟨k, hk, heq⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hpow)
    suffices k = r + 1 by simpa [this] using heq
    by_contra hne
    have hkr : k ≤ r := by omega
    have hle : orderOf a ∣ 2 ^ r :=
      heq.symm ▸ pow_dvd_pow (2 : ℕ) hkr
    exact hneg (ha.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hle))
  have hzero : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hpow
    exact zero_ne_one hpow
  rw [← horder]
  exact ZMod.orderOf_dvd_card_sub_one hzero

private theorem square_table_five :
    ∀ a : ZMod 5, (∃ b : ZMod 5, a = b * b) ↔ a.val = 0 ∨ a.val = 1 ∨ a.val = 4 := by
  decide +kernel

private theorem order_factor_parity {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (hd : p ∣ 10 ^ 2 ^ (s + 1) + 1) :
    (p % 5 = 1 ∨ p % 5 = 4) ↔ Even ((p - 1) / 2 ^ (s + 2)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (5 : ℕ).Prime := ⟨by decide⟩
  have hpDvd : 2 ^ (s + 2) ∣ p - 1 := order_divisibility hp hd
  have h8Dvd : 8 ∣ p - 1 :=
    (pow_dvd_pow (2 : ℕ) (show 3 ≤ s + 2 by omega)).trans hpDvd
  have hp8 : p % 8 = 1 := by
    have h := Nat.mod_eq_zero_of_dvd h8Dvd
    have := hp.two_le
    omega
  have hp2 : p ≠ 2 := by omega
  have hp5 : p ≠ 5 := by omega
  obtain ⟨c, hc⟩ := hpDvd
  have hpHalf : p / 2 = 2 ^ (s + 1) * c := by
    rw [pow_succ' (2 : ℕ)] at hc
    rw [mul_assoc] at hc
    have := hp.two_le
    omega
  have hcEq : (p - 1) / 2 ^ (s + 2) = c := by
    rw [hc, Nat.mul_div_cancel_left _ (by positivity)]
  have hpow : (10 : ZMod p) ^ 2 ^ (s + 1) = -1 :=
    eq_neg_of_add_eq_zero_left (by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd)
  have hneg := neg_one_ne_one_mod hp hp2
  have h10 : ((10 : ℤ) : ZMod p) ≠ 0 := by
    intro h10
    have h' : (10 : ZMod p) = 0 := by simpa using h10
    rw [h', zero_pow (by positivity)] at hpow
    exact (neg_ne_zero.mpr one_ne_zero) hpow.symm
  have hleg : legendreSym p 10 = 1 ↔ Even c := by
    have h := legendreSym.eq_pow p 10
    rw [hpHalf, pow_mul, show ((10 : ℤ) : ZMod p) = 10 by norm_num, hpow] at h
    constructor
    · intro hl
      rcases Nat.even_or_odd c with hE | hO
      · exact hE
      · rw [hl, Int.cast_one, hO.neg_one_pow] at h
        exact (hneg h.symm).elim
    · intro he
      rw [he.neg_one_pow] at h
      rcases legendreSym.eq_one_or_neg_one p h10 with hpos | hminus
      · exact hpos
      · rw [hminus, Int.cast_neg, Int.cast_one] at h
        exact (hneg h).elim
  have hsTwo : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight, hp8]
    simp [hp.mod_two_eq_one_iff_ne_two.mpr hp2]
  have h5p : legendreSym p 10 = legendreSym 5 p := by
    rw [show (10 : ℤ) = 2 * 5 by decide, legendreSym.mul, hsTwo, one_mul]
    simpa only [Nat.cast_ofNat] using
      (legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (by decide) hp2)
  have hp5z : (p : ZMod 5) ≠ 0 := fun hz =>
    hp5.symm ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have hp5val : p % 5 ≠ 0 := by
    intro hz
    exact hp5z ((ZMod.val_eq_zero (p : ZMod 5)).mp ((ZMod.val_natCast 5 p).trans hz))
  have hsFive : legendreSym 5 p = 1 ↔ p % 5 = 1 ∨ p % 5 = 4 := by
    rw [legendreSym.eq_one_iff' 5 hp5z]
    change (∃ y : ZMod 5, (p : ZMod 5) = y * y) ↔ _
    rw [square_table_five, ZMod.val_natCast, or_iff_right hp5val]
  rw [hcEq, ← hsFive, ← h5p]
  exact hleg

private theorem squareMod_eq (p r : ℕ) :
    squareMod p r = 10 ^ 2 ^ r % p := by
  induction r with
  | zero => simp [squareMod]
  | succ r ih =>
    rw [squareMod, ih, pow_succ (2 : ℕ), pow_mul]
    exact (Nat.pow_mod (10 ^ 2 ^ r) 2 p).symm

private theorem squareMod_dvd_iff (p r k : ℕ) :
    (squareMod p r + k) % p = 0 ↔ p ∣ 10 ^ 2 ^ r + k := by
  rw [squareMod_eq, Nat.mod_add_mod, Nat.dvd_iff_mod_eq_zero]

private theorem p_ne_of_dvd_offset {p q r k : ℕ} (hq : q.Prime) (hqk : q ∣ k)
    (hq10 : ¬ q ∣ 10) (hd : p ∣ 10 ^ 2 ^ r + k) : p ≠ q := by
  intro he
  subst p
  exact hq10 (hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_left hqk).mpr hd))

private theorem square_neg_of_dvd {p x k : ℕ} (hd : p ∣ x ^ 2 + k) :
    (x : ZMod p) ^ 2 = -(k : ZMod p) := by
  exact eq_neg_of_add_eq_zero_left (by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd)

open ZMod in
private theorem square_of_reciprocity {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq4 : q % 4 = 3) (hpq : p ≠ q)
    (hd : p ∣ x ^ 2 + q) : IsSquare (p : ZMod q) ∧ (p : ZMod q) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hqp0 : (q : ZMod p) ≠ 0 := fun hz =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have hpq0 : (p : ZMod q) ≠ 0 := fun hz =>
    hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have hneg : legendreSym p (-(q : ℤ)) = 1 := by
    apply (legendreSym.eq_one_iff p (by simpa using hqp0)).mpr
    exact ⟨(x : ZMod p), by rw [← pow_two, square_neg_of_dvd hd]; simp⟩
  have hflip : legendreSym p (-(q : ℤ)) = legendreSym q p := by
    rw [legendreSym.at_neg hp2, χ₄_eq_neg_one_pow (hp.mod_two_eq_one_iff_ne_two.mpr hp2),
      legendreSym.quadratic_reciprocity' hq2 hp2, pow_mul,
      neg_one_pow_div_two_of_three_mod_four hq4, ← mul_assoc, ← pow_two,
      ← pow_mul, mul_comm (p / 2), pow_mul, neg_one_sq, one_pow, one_mul]
  exact ⟨(legendreSym.eq_one_iff' q hpq0).mp (hflip.symm.trans hneg), hpq0⟩

private theorem square_table_three :
    ∀ y : ZMod 3, y * y ≠ 0 → (y * y).val = 1 := by
  decide +kernel

private theorem square_table_seven :
    ∀ y : ZMod 7, y * y ≠ 0 → (y * y).val = 1 ∨ (y * y).val = 2 ∨ (y * y).val = 4 := by
  decide +kernel

private theorem factor_residue_of_prime {s k p : ℕ}
    (hk : k ∈ ({1, 3, 7, 9} : Finset ℕ)) (hp : p.Prime)
    (hd : p ∣ 10 ^ 2 ^ (s + 1) + k) : factorResidue s k p := by
  have hodd : Odd k := by
    simp at hk
    rcases hk with rfl | rfl | rfl | rfl <;> decide
  have hp2 := p_ne_two_of_offset hodd hd
  let x : ℕ := 10 ^ 2 ^ s
  have hx : (10 : ℕ) ^ 2 ^ (s + 1) = x ^ 2 := by simp [x, pow_succ (2 : ℕ) s, pow_mul]
  have hd' : p ∣ x ^ 2 + k := by rwa [hx] at hd
  simp at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨order_divisibility hp hd, fun hs => order_factor_parity hp hs hd⟩
  · have hp3 := p_ne_of_dvd_offset (q := 3) (by decide) (by decide) (by decide) hd
    obtain ⟨⟨y, hy⟩, hnonzero⟩ :=
      square_of_reciprocity hp (by decide : Nat.Prime 3) hp2 (by decide) hp3 hd'
    change p % 3 = 1
    rw [← ZMod.val_natCast 3 p, hy]
    exact square_table_three y (hy ▸ hnonzero)
  · have hp7 := p_ne_of_dvd_offset (q := 7) (by decide) (by decide) (by decide) hd
    obtain ⟨⟨y, hy⟩, hnonzero⟩ :=
      square_of_reciprocity hp (by decide : Nat.Prime 7) hp2 (by decide) hp7 hd'
    change p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4
    rw [← ZMod.val_natCast 7 p, hy]
    exact square_table_seven y (hy ▸ hnonzero)
  · let _ : Fact p.Prime := ⟨hp⟩
    have hp3 := p_ne_of_dvd_offset (q := 3) (by decide) (by decide) (by decide) hd
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro hz
      have hd3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hz)
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd3)
    have hsquare : (x : ZMod p) ^ 2 = -(3 : ZMod p) ^ 2 := by
      simpa [show (3 : ZMod p) ^ 2 = 9 by norm_num] using square_neg_of_dvd hd'
    have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h3 hsquare
    have h2 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
    change p % 4 = 1
    omega

private theorem power_residue_of_prime {s k p : ℕ}
    (hk : k ∈ ({1, 3, 7, 9} : Finset ℕ)) (hp : p.Prime)
    (hd : p ∣ 10 ^ 2 ^ (s + 1) + k) : powerResidue s k p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let a : ℕ := 2 ^ (s + 1)
  let g := Nat.gcd (p - 1) a
  have h10 : (10 : ZMod p) ≠ 0 := by
    intro h
    have hd10 := (ZMod.natCast_eq_zero_iff 10 p).mp (by simpa using h)
    have hda : p ∣ (10 : ℕ) ^ a := hd10.pow (by positivity)
    have hdk : p ∣ k := (Nat.dvd_add_iff_right hda).mpr hd
    have hgcd : Nat.gcd 10 k = 1 := by
      simp at hk
      rcases hk with rfl | rfl | rfl | rfl <;> decide
    have hg := Nat.dvd_gcd hd10 hdk
    rw [hgcd] at hg
    exact hp.not_dvd_one hg
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (10 : ZMod p) ^ a = -(k : ZMod p) :=
    eq_neg_of_add_eq_zero_left (by simpa [a] using hcast)
  have hg : g ∣ p - 1 := Nat.gcd_dvd_left _ _
  obtain ⟨m, hm⟩ : g ∣ a := Nat.gcd_dvd_right _ _
  have hdvd : p - 1 ∣ a * ((p - 1) / g) := by
    refine ⟨m, ?_⟩
    calc
      a * ((p - 1) / g) = (g * m) * ((p - 1) / g) := congrArg (· * ((p - 1) / g)) hm
      _ = (g * ((p - 1) / g)) * m := by ring
      _ = (p - 1) * m := by rw [Nat.mul_div_cancel' hg]
  change (-(k : ZMod p)) ^ ((p - 1) / g) = 1
  rw [← hpow, ← pow_mul]
  exact orderOf_dvd_iff_pow_eq_one.mp ((ZMod.orderOf_dvd_card_sub_one h10).trans hdvd)

private theorem characteristic (s k : ℕ) (hk : k ∈ ({1, 3, 7, 9} : Finset ℕ)) :
    (10 ^ 2 ^ (s + 1) + k).Prime ↔ ¬ hasFactor s k := by
  let x : ℕ := 10 ^ 2 ^ s
  let n : ℕ := 10 ^ 2 ^ (s + 1) + k
  have hn : n = x ^ 2 + k := by simp [n, x, pow_succ (2 : ℕ) s, pow_mul]
  have hx : 0 < x := by positivity
  have hx10 : 10 ≤ x := by
    simpa [x] using (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.one_le_pow _ _ (by decide)))
  have hkBounds : 0 < k ∧ k ≤ 9 := by
    simp at hk
    rcases hk with rfl | rfl | rfl | rfl <;> decide
  have hxn : x < n := by
    rw [hn]
    nlinarith
  have hn1 : n ≠ 1 := by omega
  constructor
  · rintro hp ⟨p, hp1, hbound, _, _, hdvd⟩
    have hpn : p < n := lt_of_le_of_lt hbound hxn
    exact (hp.eq_one_or_self_of_dvd p ((squareMod_dvd_iff p (s + 1) k).mp hdvd)).elim
      (by omega) (by omega)
  · intro h
    by_contra hnp
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hd : p ∣ n := Nat.minFac_dvd _
    have hpSq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hpx : p ≤ x := by
      by_contra hLarge
      have h : (x + 1) ^ 2 ≤ p ^ 2 := by gcongr; omega
      rw [hn] at hpSq
      nlinarith
    exact h ⟨p, hp.one_lt, hpx, factor_residue_of_prime hk hp hd,
      power_residue_of_prime hk hp hd, (squareMod_dvd_iff p (s + 1) k).mpr hd⟩

private theorem bounded_power {p r : ℕ} (h : p ≤ (10 : ℕ) ^ 64) (hr : 64 ≤ 2 ^ r) :
    p ≤ (10 : ℕ) ^ 2 ^ r :=
  h.trans (Nat.pow_le_pow_right (by decide) hr)

/-- The divisor 3957 times 2 ^ 100 plus one appears in Table 1 of Björn and Riesel,
Factors of Generalized Fermat Numbers, Math. Comp. 67 (1998), 441–446. -/
theorem hit_at_16 : hasFactor (2 + 6 * 16) 1 := by
  let p : ℕ := 5016093425103103741722454583672833
  refine ⟨p, by decide +kernel, bounded_power (by decide +kernel) (by decide +kernel), ?_, ?_, ?_⟩
  · constructor
    · change 2 ^ 100 ∣ p - 1
      decide +kernel
    · intro _
      change (p % 5 = 1 ∨ p % 5 = 4) ↔ Even ((p - 1) / 2 ^ 100)
      norm_num [p, Nat.even_iff]
  · have hEven : Even ((p - 1) / Nat.gcd (p - 1) (2 ^ 99)) := by
      rw [Nat.even_iff]
      decide +kernel
    change (-1 : ZMod p) ^ ((p - 1) / Nat.gcd (p - 1) (2 ^ 99)) = 1
    exact hEven.neg_one_pow
  · decide +kernel

/-- The bounded modular search exactly characterizes primality for the four offsets. -/
theorem restricted_factor_test : OMA.R_mo_214595_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro s k hk
  exact characteristic s k hk

end OMA.P_mo_214595_R1_H2_R3_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_214595_R1_H2_R3_H2_R1_H2_R1.H1 :=
  OMA.P_mo_214595_R1_H2_R3_H2_R1_H2_R1_H1.restricted_factor_test

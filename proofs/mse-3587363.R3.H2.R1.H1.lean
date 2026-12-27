-- Credit: @longvvy
import OMAReductions.R_mse_3587363_R3_H2_R1

/-!
Suppose that 4 ≤ k < n ≤ 300 and n! + k = a^b. The least prime factor p of k
divides a. We certify a cutoff t ≤ 9 such that p^t does not divide n! + k,
so b < t. A prime factor d of b must then be 2, 3, 5 or 7.

For each such d below t we exhibit a prime q for which n! + k is a nonzero
residue whose ((q - 1) / d)-th power differs from 1. This contradicts Fermat's
little theorem for a d-th power. Only modular factorials enter the computations.
-/

namespace FactorialOffset

private def facMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n + 1 => (n + 1) * facMod m n % m

-- Two radix-6 steps keep all intermediate powers small for the moduli below.
private def powMod (m x e : ℕ) : ℕ → ℕ
  | 0 => x ^ e % m
  | i + 1 => (powMod m x (e / 6) i ^ 6 % m * (x ^ (e % 6) % m)) % m

private def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => f i && below f i

-- For composite k try the first prime power beyond the multiplicity in k.
-- For prime k allow extra factors of p from adding k to n!. Both bounds
-- are verified by checkBound.
private def cutoff (k : ℕ) : ℕ :=
  let p := k.minFac
  if p == k then 4
  else ([2, 3, 4, 5, 6, 7, 8].find? fun e => k % (p ^ e) != 0).getD 9

-- When the modulus divides (k + 1)!, it divides every later factorial.
private def checkBound (k : ℕ) : Bool :=
  let m := k.minFac ^ cutoff k
  if facMod m (k + 1) == 0 then k % m != 0
  else below (fun n => decide (n ≤ k) || (facMod m n + k) % m != 0) 301

-- A prime q ≤ k + 1 works uniformly in n. The second list handles the
-- remaining cases individually. The obstruction test verifies each witness.
private def small : ℕ → List ℕ
  | 2 => [3, 5, 7, 11, 13]
  | 3 => [7, 13, 19, 31]
  | 5 => [11]
  | _ => [29]

private def large : ℕ → List ℕ
  | 2 => [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383]
  | 3 => [307, 313, 331, 337, 349, 367, 373]
  | 5 => [311, 331, 401, 421, 431, 461]
  | _ => [337, 379, 421, 449]

private def obstruction (d x q : ℕ) : Bool :=
  let r := x % q
  r != 0 && powMod q r ((q - 1) / d) 2 != 1 &&
    decide q.Prime && (q - 1) % d == 0

private def checkPower (k d : ℕ) : Bool :=
  decide (cutoff k ≤ d) ||
    (small d).any (fun q => decide (0 < q ∧ q ≤ k + 1) && obstruction d k q) ||
    below (fun n => decide (n ≤ k) ||
      (large d).any (fun q => obstruction d (facMod q n + k) q)) 301

private def bounds : Bool :=
  below (fun k => decide (k < 4) || (decide (cutoff k ≤ 9) && checkBound k)) 300

private def powers (d : ℕ) : Bool :=
  below (fun k => decide (k < 4) || checkPower k d) 300

private theorem facMod_eq (m n : ℕ) : facMod m n = n.factorial % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [facMod, ih, Nat.factorial_succ]
    exact (Nat.mod_modEq n.factorial m).mul_left (n + 1)

private theorem powMod_eq (m x e i : ℕ) : powMod m x e i = x ^ e % m := by
  induction i generalizing e with
  | zero => rfl
  | succ i ih =>
    rw [powMod, ih, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]
    rw [Nat.mul_comm (e / 6) 6, Nat.div_add_mod]

private theorem below_spec {f : ℕ → Bool} {r j : ℕ} (h : below f r = true)
    (hj : j < r) : f j = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [below, Bool.and_eq_true] at h
    by_cases he : j = r
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

private theorem bound_spec {n k : ℕ} (hn : n ≤ 300) (hkn : k < n)
    (h : checkBound k = true) : ¬ k.minFac ^ cutoff k ∣ n.factorial + k := by
  let m := k.minFac ^ cutoff k
  change (if facMod m (k + 1) == 0 then k % m != 0
      else below (fun i => decide (i ≤ k) || (facMod m i + k) % m != 0) 301) = true at h
  change ¬ m ∣ n.factorial + k
  split at h
  · rename_i hz
    rw [beq_iff_eq, facMod_eq] at hz
    have hd : m ∣ n.factorial :=
      (Nat.dvd_of_mod_eq_zero hz).trans (Nat.factorial_dvd_factorial hkn)
    rw [← Nat.dvd_add_iff_right hd, Nat.dvd_iff_mod_eq_zero]
    exact bne_iff_ne.mp h
  · have hi := below_spec h (show n < 301 by omega)
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, facMod_eq,
      Nat.mod_add_mod] at hi
    rw [Nat.dvd_iff_mod_eq_zero]
    exact hi.resolve_left (not_le.mpr hkn)

private theorem obstruction_spec {d x q y : ℕ} (hd : 0 < d)
    (h : obstruction d x q = true) (he : x ≡ y ^ d [MOD q]) : False := by
  simp only [obstruction, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hr, hpow⟩, hq⟩, hdiv⟩ := h
  have hc : y.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hdvd
    have hxy : q ∣ x := (he.dvd_iff (dvd_refl q)).mpr (hdvd.pow hd.ne')
    exact hr (Nat.mod_eq_zero_of_dvd hxy)
  have hm := ((Nat.mod_modEq x q).trans he).pow ((q - 1) / d)
  rw [← pow_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)] at hm
  apply hpow
  rw [powMod_eq]
  exact Eq.trans (hm.trans (Nat.ModEq.pow_card_sub_one_eq_one hq hc))
    (Nat.mod_eq_of_lt hq.one_lt)

private theorem power_spec {n k d y : ℕ} (hn : n ≤ 300) (hkn : k < n)
    (hd : 0 < d) (hlt : d < cutoff k) (h : checkPower k d = true)
    (he : n.factorial + k = y ^ d) : False := by
  simp only [checkPower, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true] at h
  rcases h with (h | ⟨q, _, hq, ho⟩) | h
  · omega
  · have hdiv := Nat.dvd_factorial hq.1 (hq.2.trans hkn)
    apply obstruction_spec (y := y) hd ho
    rw [← he]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hdiv).symm.add_right k
  · have hi := below_spec h (show n < 301 by omega)
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hi
    obtain ⟨q, _, ho⟩ := hi.resolve_left (not_le.mpr hkn)
    apply obstruction_spec (y := y) hd ho
    rw [← he, facMod_eq]
    exact (Nat.mod_modEq _ _).add_right k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem bounds_checked : bounds = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem squares_checked : powers 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem cubes_checked : powers 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem fifths_checked : powers 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem sevenths_checked : powers 7 = true := by decide +kernel

private theorem no_power {n k a b : ℕ} (hn : n ≤ 300) (hk : 3 < k)
    (hkn : k < n) (hb : 2 ≤ b) (he : n.factorial + k = a ^ b) : False := by
  have hk' : k < 300 := by omega
  have h := below_spec bounds_checked hk'
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ht, hc⟩ := h.resolve_left (by omega)
  have hp := Nat.minFac_prime (show k ≠ 1 by omega)
  have ha : k.minFac ∣ a := by
    apply hp.dvd_of_dvd_pow (n := b)
    rw [← he]
    exact dvd_add (Nat.dvd_factorial hp.pos ((Nat.minFac_le (by omega)).trans hkn.le))
      (Nat.minFac_dvd k)
  have hlt : b < cutoff k := by
    by_contra! hge
    apply bound_spec hn hkn hc
    rw [he]
    exact pow_dvd_pow_of_dvd_of_le ha hge
  let d := b.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdt : d < cutoff k := lt_of_le_of_lt (Nat.minFac_le (by omega)) hlt
  have hd9 : d < 9 := hdt.trans_le ht
  have hs : powers d = true := by
    have hcases : ∀ t : Fin 9, t.val.Prime →
        t.val = 2 ∨ t.val = 3 ∨ t.val = 5 ∨ t.val = 7 := by decide
    rcases hcases ⟨d, hd9⟩ hd with h | h | h | h
    · exact (congrArg powers h).trans squares_checked
    · exact (congrArg powers h).trans cubes_checked
    · exact (congrArg powers h).trans fifths_checked
    · exact (congrArg powers h).trans sevenths_checked
  have hpw := below_spec hs hk'
  rw [Bool.or_eq_true, decide_eq_true_eq] at hpw
  obtain ⟨u, hu⟩ := Nat.minFac_dvd b
  apply power_spec (y := a ^ u) hn hkn hd.pos hdt (hpw.resolve_left (by omega))
  rw [he, hu, mul_comm, pow_mul]

end FactorialOffset

theorem OMA.solution : OMA.R_mse_3587363_R3_H2_R1.H1 := by
  intro n k a b hn hk hb he _
  by_contra! hkn
  exact FactorialOffset.no_power hn hk hkn hb he

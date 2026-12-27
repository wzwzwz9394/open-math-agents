import OMAReductions.R_oeis_a187754_R1

/-!
A187754 tail: each twin endpoint above 3000 and at most 98305 is a sum
of three ordered twin primes. Use the center index of a twin pair, so a
single sum of three indices gives representations for both endpoints.
-/

namespace OMA.R_oeis_a187754_R1_H2_R1

open OMA.S_oeis_a187754

private def blocker : ℕ :=
  269398511380686723327154598885429429083463841741562693687783299751353399170482089438608080526043445605871247069105650109763940810141344000

set_option maxRecDepth 12000 in
private theorem blocker_dvd (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 313) : d ∣ blocker := by
  have h : ∀ j : Fin 313, j.val + 1 ∣ blocker := by decide +kernel
  have he : d - 1 + 1 = d := by omega
  simpa only [he] using h ⟨d - 1, by omega⟩

private theorem blocker_dvd_factorial : blocker ∣ Nat.factorial 313 := by decide +kernel

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 313 then decide n.Prime else decide (n < 314 ^ 2 ∧ n.gcd blocker = 1)

private theorem primeTest_sound {n : ℕ} (h : primeTest n = true) : n.Prime := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hlow
    obtain ⟨hb, hg⟩ : n < 314 ^ 2 ∧ n.gcd blocker = 1 := of_decide_eq_true h
    by_contra hp
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have hlo := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hhi : n.minFac ≤ 313 := by
      by_contra! hbad
      have hs := Nat.pow_le_pow_left (show 314 ≤ n.minFac by omega) 2
      omega
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (blocker_dvd n.minFac (by omega) hhi)
    rw [hg] at hd
    have := Nat.dvd_one.mp hd
    omega

private theorem primeTest_complete {n : ℕ} (hb : n < 314 ^ 2) (hp : n.Prime) :
    primeTest n = true := by
  unfold primeTest
  split
  · exact decide_eq_true hp
  · rename_i hn
    have hc := (hp.coprime_factorial_of_lt (by omega : 313 < n)).coprime_dvd_right
      blocker_dvd_factorial
    exact decide_eq_true ⟨hb, hc⟩

private def Pair (k : ℕ) : Prop := (6 * k - 1).Prime ∧ (6 * k + 1).Prime

private def twinTest (k : ℕ) : Bool := primeTest (6 * k - 1) && primeTest (6 * k + 1)

private theorem twinTest_sound {k : ℕ} (h : twinTest k = true) : Pair k := by
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨primeTest_sound hl, primeTest_sound hu⟩

private theorem twinTest_complete {k : ℕ} (hb : k ≤ 16384) (hp : Pair k) :
    twinTest k = true := by
  exact Bool.and_eq_true_iff.mpr ⟨primeTest_complete (by omega) hp.1,
    primeTest_complete (by omega) hp.2⟩

private def offsets : List (ℕ × ℕ) :=
  [(18, 192), (30, 40), (5, 30), (30, 47), (25, 40), (10, 170), (5, 170),
   (30, 33), (23, 87), (25, 110), (30, 138), (30, 110), (30, 70), (12, 170),
   (2, 5), (30, 38), (25, 170), (30, 175), (30, 135), (30, 103), (25, 25),
   (30, 30), (12, 138), (1, 17), (12, 32), (12, 33), (17, 30), (18, 23), (1, 1)]

private def validOffset (ab : ℕ × ℕ) : Bool :=
  decide (1 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ 192 ∧ ab.1 + ab.2 ≤ 210) &&
    twinTest ab.1 && twinTest ab.2

private theorem offsets_valid : offsets.all validOffset = true := by decide +kernel

private def covered (k : ℕ) : Bool :=
  !twinTest k || offsets.any (fun ab => twinTest (k - (ab.1 + ab.2)))

private def Block (b : ℕ) : Prop :=
  ∀ j : Fin 256, 16384 < 500 + 256 * b + j.val ∨ covered (500 + 256 * b + j.val) = true

private instance (b : ℕ) : Decidable (Block b) := by
  unfold Block
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Block 0 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Block 1 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Block 2 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Block 3 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Block 4 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Block 5 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Block 6 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Block 7 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Block 8 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Block 9 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Block 10 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Block 11 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block12 : Block 12 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block13 : Block 13 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block14 : Block 14 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block15 : Block 15 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block16 : Block 16 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block17 : Block 17 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block18 : Block 18 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block19 : Block 19 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block20 : Block 20 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block21 : Block 21 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block22 : Block 22 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block23 : Block 23 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block24 : Block 24 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block25 : Block 25 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block26 : Block 26 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block27 : Block 27 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block28 : Block 28 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block29 : Block 29 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block30 : Block 30 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block31 : Block 31 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block32 : Block 32 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block33 : Block 33 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block34 : Block 34 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block35 : Block 35 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block36 : Block 36 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block37 : Block 37 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block38 : Block 38 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block39 : Block 39 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block40 : Block 40 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block41 : Block 41 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block42 : Block 42 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block43 : Block 43 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block44 : Block 44 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block45 : Block 45 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block46 : Block 46 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block47 : Block 47 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block48 : Block 48 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block49 : Block 49 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block50 : Block 50 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block51 : Block 51 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block52 : Block 52 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block53 : Block 53 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block54 : Block 54 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block55 : Block 55 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block56 : Block 56 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block57 : Block 57 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block58 : Block 58 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block59 : Block 59 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block60 : Block 60 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block61 : Block 61 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block62 : Block 62 := by decide +kernel

private theorem checkedBlock (b : ℕ) (hb : b ≤ 62) : Block b := by
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62

private theorem covered_of_bounds {k : ℕ} (hl : 500 ≤ k) (hu : k ≤ 16384) :
    covered k = true := by
  have hq : (k - 500) / 256 ≤ 62 := by omega
  have he : 500 + 256 * ((k - 500) / 256) + (k - 500) % 256 = k := by omega
  have hc := checkedBlock _ hq
    ⟨(k - 500) % 256, Nat.mod_lt _ (by decide)⟩
  change 16384 < 500 + 256 * ((k - 500) / 256) + (k - 500) % 256 ∨
    covered (500 + 256 * ((k - 500) / 256) + (k - 500) % 256) = true at hc
  rw [he] at hc
  exact hc.resolve_left (by omega)

private theorem pair_twins {k : ℕ} (hk : 1 ≤ k) (hp : Pair k) :
    Tw (6 * k - 1) ∧ Tw (6 * k + 1) := by
  have he : 6 * k - 1 + 2 = 6 * k + 1 := by omega
  have hf : 6 * k + 1 - 2 = 6 * k - 1 := by omega
  exact ⟨⟨hp.1, Or.inl (he ▸ hp.2)⟩, ⟨hp.2, Or.inr (hf ▸ hp.1)⟩⟩

private theorem primeResidues {p : ℕ} (hl : 3 < p) (hp : p.Prime) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h₂ := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h₃ : p % 3 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

private theorem twin_shape {p : ℕ} (hl : 3000 < p) (hp : Tw p) :
    ∃ k : ℕ, 500 ≤ k ∧ Pair k ∧ (p = 6 * k - 1 ∨ p = 6 * k + 1) := by
  have hr := primeResidues (by omega) hp.1
  rcases hp.2 with hu | hd
  · have hr' := primeResidues (by omega) hu
    have h : p = 6 * ((p + 1) / 6) - 1 := by omega
    have h' : p + 2 = 6 * ((p + 1) / 6) + 1 := by omega
    exact ⟨(p + 1) / 6, by omega, ⟨h ▸ hp.1, h' ▸ hu⟩, Or.inl h⟩
  · have hr' := primeResidues (by omega) hd
    have h : p = 6 * ((p - 1) / 6) + 1 := by omega
    have h' : p - 2 = 6 * ((p - 1) / 6) - 1 := by omega
    exact ⟨(p - 1) / 6, by omega, ⟨h' ▸ hd, h ▸ hp.1⟩, Or.inr h⟩

private abbrev SumOfTwins (p : ℕ) : Prop :=
  ∃ q r s : ℕ, Tw q ∧ Tw r ∧ Tw s ∧ s ≤ r ∧ r ≤ q ∧ p = q + r + s

private theorem both_endpoints {k : ℕ} (hl : 500 ≤ k) (hu : k ≤ 16384) (hp : Pair k) :
    SumOfTwins (6 * k - 1) ∧ SumOfTwins (6 * k + 1) := by
  have hc := covered_of_bounds hl hu
  unfold covered at hc
  rw [twinTest_complete hu hp] at hc
  simp only [Bool.not_true, Bool.false_or] at hc
  obtain ⟨⟨a, b⟩, hab, ht⟩ := List.any_eq_true.mp hc
  have hv := List.all_eq_true.mp offsets_valid (a, b) hab
  obtain ⟨hva, hvb⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨hord, hpa⟩ := Bool.and_eq_true_iff.mp hva
  obtain ⟨ha, hab', hb, hs⟩ : 1 ≤ a ∧ a ≤ b ∧ b ≤ 192 ∧ a + b ≤ 210 :=
    of_decide_eq_true hord
  let t := k - (a + b)
  have ht₁ : 1 ≤ t := by dsimp [t]; omega
  have hsize : b + 1 ≤ t := by dsimp [t]; omega
  have hsum : k = t + b + a := by dsimp [t]; omega
  have hqa := pair_twins ha (twinTest_sound hpa)
  have hqb := pair_twins (by omega : 1 ≤ b) (twinTest_sound hvb)
  have hqt := pair_twins ht₁ (twinTest_sound ht)
  exact ⟨⟨6 * t - 1, 6 * b + 1, 6 * a - 1, hqt.1, hqb.2, hqa.1,
      by omega, by omega, by omega⟩,
    ⟨6 * t + 1, 6 * b + 1, 6 * a - 1, hqt.2, hqb.2, hqa.1,
      by omega, by omega, by omega⟩⟩

/-- The remaining lower endpoints of large twin pairs. -/
def H1 : Prop := ∀ k : ℕ, 16384 < k →
  (6 * k - 1).Prime → (6 * k + 1).Prime → SumOfTwins (6 * k - 1)

/-- The remaining upper endpoints of large twin pairs. -/
def H2 : Prop := ∀ k : ℕ, 16384 < k →
  (6 * k - 1).Prime → (6 * k + 1).Prime → SumOfTwins (6 * k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a187754_R1.H2 := by
  intro h₁ h₂ p hl hp
  obtain ⟨k, hk, hp', he | he⟩ := twin_shape hl hp
  · rw [he]
    by_cases hb : k ≤ 16384
    · exact (both_endpoints hk hb hp').1
    · exact h₁ k (by omega) hp'.1 hp'.2
  · rw [he]
    by_cases hb : k ≤ 16384
    · exact (both_endpoints hk hb hp').2
    · exact h₂ k (by omega) hp'.1 hp'.2

end OMA.R_oeis_a187754_R1_H2_R1

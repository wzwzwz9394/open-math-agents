import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H1_R2

-- Step OeisA215926.conjecture_1.R1.H2.R1.H2.R2.H1.R2.H1
-- Credit: @huynd2210
-- A215926. The parameter range comes from the merged reduction by @kumagi.
-- See Shnoudi, On the Almost Perfect Number Conjecture, Computation 7.9.
-- Here the Lean kernel checks the residual divisibility condition directly.

namespace ThreePrimeTest

private def ok (v c r : Nat) : Bool :=
  let u := r^2
  let a := Nat.mul v u
  let d := Nat.sub a (Nat.mul c (Nat.add (Nat.add u r) 1))
  let s := Nat.div a d
  let t := Nat.mod a d
  Nat.ble d (Nat.mul t s) || !Nat.beq (Nat.mod (Nat.sub a s) t) 0

private def scan (f : Nat → Bool) (step : Nat) : Nat → Nat → Bool
  | 0, i => f i
  | n + 1, i => scan f step n i && scan f step n (Nat.add i (Nat.shiftLeft step n))

private def fac : Nat → Nat
  | 0 => 1
  | n+1 => Nat.mul (n+1) (fac n)

private def small (n : Nat) := fac (min n 80)

private def row (n m j p : Nat) : Bool :=
  !Nat.beq (Nat.gcd p (small n)) 1 ||
    let v := n * p^2
    let c := (n-1) * (p^2+p+1)
    let lo := (c / (v-c) + 1) / 2
    let hi := n * (p-1) / (p-n)
    scan (ok v c) (2*m) (((hi-lo) / m).log2 + 1) (2*(lo+j)+1)

private def part (a m j : Nat) : Bool :=
  let n := 2^(a+1)
  scan (row n m j) 2 (a+1) (n+1)

private lemma scan_sound {f : Nat → Bool} {step k i : Nat}
    (h : scan f step k i = true) {x : Nat} (hx : x < 2^k) :
    f (i + step*x) = true := by
  induction k generalizing i x with
  | zero =>
    have : x = 0 := by simpa using hx
    simpa [scan, this] using h
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases hlt : x < 2^k
    · exact ih h.1 hlt
    · rw [pow_succ] at hx
      have hy : x - 2^k < 2^k := by omega
      have e : Nat.shiftLeft step k = step * 2^k := Nat.shiftLeft_eq _ _
      have h' := ih h.2 hy
      change f (i + Nat.shiftLeft step k + step*(x-2^k)) = true at h'
      rw [e, add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (by omega : 2^k ≤ x)] at h'
      exact h'

private lemma fac_eq (n : Nat) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac, ih, Nat.factorial_succ]; rfl

-- If the gap is positive then c / (v-c) < r.
private lemma lower_bound {c v r : Nat} (hr : 0 < r)
    (h : c * (r^2+r+1) < v * r^2) :
    (c / (v-c) + 1) / 2 ≤ r / 2 := by
  have hc : c < v := by
    by_contra! hle
    exact (not_lt.mpr (Nat.mul_le_mul hle (by omega : r^2 ≤ r^2+r+1))) h
  have hd : c / (v-c) < r := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < v-c)]
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    have he : (v-c+c) * r^2 = v * r^2 := by rw [Nat.sub_add_cancel hc.le]
    nlinarith
  omega

private lemma upper_bound {n p r : Nat} (hnp : n < p)
    (h : p*r + 2*n < n*r + 2*n*p) :
    r / 2 ≤ n * (p-1) / (p-n) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < p-n)).mpr
  have he : (p-n+n)*r = p*r := by rw [Nat.sub_add_cancel hnp.le]
  have he' : n*(p-1+1) = n*p := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have he'' := Nat.mul_le_mul_right (p-n) (show 2*(r/2) ≤ r by omega)
  nlinarith

-- Odd r are indexed by r / 2. Split this index into residue classes so
-- each kernel computation has bounded memory use.
private lemma row_sound {n m p r : Nat} (hm : 0 < m)
    (hp : p.Prime) (hnp : n < p) (hr : Odd r)
    (hlo : (((n-1)*(p^2+p+1)) / (n*p^2 - (n-1)*(p^2+p+1)) + 1)/2 ≤ r/2)
    (hhi : r/2 ≤ n*(p-1)/(p-n)) (h : ∀ j < m, row n m j p = true) :
    ok (n*p^2) ((n-1)*(p^2+p+1)) r = true := by
  let v := n*p^2
  let c := (n-1)*(p^2+p+1)
  let lo := (c/(v-c)+1)/2
  let hi := n*(p-1)/(p-n)
  change lo ≤ r/2 at hlo
  change r/2 ≤ hi at hhi
  let j := (r/2-lo)%m
  have hj := h j (Nat.mod_lt _ hm)
  have hg : Nat.gcd p (small n) = 1 := by
    rw [small, fac_eq]
    exact hp.coprime_iff_not_dvd.mpr (fun bad =>
      (not_le.mpr hnp) ((hp.dvd_factorial.mp bad).trans (min_le_left _ _)))
  simp only [row, hg, Nat.beq_refl, Bool.not_true, Bool.false_or] at hj
  have hx : (r/2-lo)/m < 2^(((hi-lo)/m).log2 + 1) :=
    lt_of_le_of_lt (Nat.div_le_div_right (Nat.sub_le_sub_right hhi lo)) Nat.lt_log2_self
  have test := scan_sound hj hx
  have he : j + m*((r/2-lo)/m) = r/2-lo := Nat.mod_add_div _ _
  have hid : 2*(lo+j)+1 + 2*m*((r/2-lo)/m) = r := by
    rw [Nat.mul_assoc 2 m]
    obtain ⟨b, hb⟩ := hr
    omega
  change ok v c (2*(lo+j)+1 + 2*m*((r/2-lo)/m)) = true at test
  rw [hid] at test
  exact test

private lemma run_sound {a m p r : Nat} (hm : 0 < m)
    (h : ∀ j < m, part a m j = true)
    (hp : p.Prime) (hr : r.Prime) (hpr : p < r) :
    let n := 2^(a+1)
    let v := n * p^2
    let c := (n-1) * (p^2+p+1)
    n < p → p < 3*n → p*r + 2*n < n*r + 2*n*p →
    0 < v*r^2 - c*(r^2+r+1) → ok v c r = true := by
  intro n v c hnp hp3 hbound hgap
  obtain ⟨b, hb⟩ : 2 ∣ n := dvd_pow_self 2 (Nat.succ_ne_zero a)
  have hn : 2 ≤ n := Nat.le_self_pow (by omega) 2
  have hodd := hr.odd_of_ne_two (by omega)
  apply row_sound hm hp hnp hodd (lower_bound hr.pos (Nat.sub_pos_iff_lt.mp hgap))
    (upper_bound hnp hbound)
  intro j hj
  obtain ⟨d, hd⟩ := hp.odd_of_ne_two (by omega)
  have hi : (p-(n+1))/2 < 2^(a+1) := by change _ < n; omega
  have test := scan_sound (f := row n m j) (step := 2) (i := n+1) (h j hj) hi
  rwa [show n+1+2*((p-(n+1))/2) = p by omega] at test

private lemma ok_sound {v c r : Nat} (h : ok v c r = true) :
    let A := v*r^2
    let Δ := A - c*(r^2+r+1)
    let s := A / Δ
    let D := A-s*Δ
    D*s < Δ → ¬ D ∣ A-s := by
  intro A Δ s D hsmall hdvd
  have ht : A % Δ = D := by rw [Nat.mod_eq_sub_mul_div, mul_comm Δ]
  change (Nat.ble Δ (A % Δ * s) || !Nat.beq ((A-s) % (A % Δ)) 0) = true at h
  rw [ht, Nat.mod_eq_zero_of_dvd hdvd] at h
  simp [Nat.ble_eq, not_le.mpr hsmall] at h

-- The small factorial only sieves the first prime. For the second,
-- testing every odd number in the window avoids a primality subroutine.
-- The number of residue classes increases for the largest windows.
set_option maxHeartbeats 150000000 in
private theorem cert1 : ∀ j : ℕ, j < 1 → part 1 1 j = true := by
  intro j hj
  interval_cases j
  decide +kernel

set_option maxHeartbeats 150000000 in
private theorem cert2 : ∀ j : ℕ, j < 1 → part 2 1 j = true := by
  intro j hj
  interval_cases j
  decide +kernel

set_option maxHeartbeats 150000000 in
private theorem cert3 : ∀ j : ℕ, j < 1 → part 3 1 j = true := by
  intro j hj
  interval_cases j
  decide +kernel

set_option maxHeartbeats 150000000 in
private theorem cert4 : ∀ j : ℕ, j < 1 → part 4 1 j = true := by
  intro j hj
  interval_cases j
  decide +kernel

set_option maxHeartbeats 150000000 in
private theorem cert5 : ∀ j : ℕ, j < 1 → part 5 1 j = true := by
  intro j hj
  interval_cases j
  decide +kernel

set_option maxHeartbeats 150000000 in
private theorem cert6 : ∀ j : ℕ, j < 1 → part 6 1 j = true := by
  intro j hj
  interval_cases j
  decide +kernel

set_option maxHeartbeats 150000000 in
private theorem cert7 : ∀ j : ℕ, j < 4 → part 7 4 j = true := by
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 150000000 in
private theorem cert8 : ∀ j : ℕ, j < 8 → part 8 8 j = true := by
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 150000000 in
private theorem cert9 : ∀ j : ℕ, j < 32 → part 9 32 j = true := by
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 150000000 in
private theorem cert10 : ∀ j : ℕ, j < 128 → part 10 128 j = true := by
  intro j hj
  interval_cases j <;> decide +kernel

end ThreePrimeTest

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H1_R2.H1 := by
  intro a p r ha ha' hp hr hpr n A B Δ s D hnp hp3 hbound hgap _ _ hsmall
  have hc : ∃ m : ℕ, 0 < m ∧ ∀ j < m, ThreePrimeTest.part a m j = true := by
    interval_cases a
    · exact ⟨_, by exact Nat.zero_lt_succ _, ThreePrimeTest.cert1⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ThreePrimeTest.cert2⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ThreePrimeTest.cert3⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ThreePrimeTest.cert4⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ThreePrimeTest.cert5⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ThreePrimeTest.cert6⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ThreePrimeTest.cert7⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ThreePrimeTest.cert8⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ThreePrimeTest.cert9⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ThreePrimeTest.cert10⟩
  obtain ⟨m, hm, hall⟩ := hc
  have hv := ThreePrimeTest.run_sound hm hall hp hr hpr hnp hp3 hbound
  simpa only [D, s, Δ, A, B, n, mul_assoc] using
    ThreePrimeTest.ok_sound (hv (by simpa only [Δ, A, B, n, mul_assoc] using hgap))
      (by simpa only [D, s, Δ, A, B, n, mul_assoc] using hsmall)

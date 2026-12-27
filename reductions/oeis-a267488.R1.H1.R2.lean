import OMAReductions.R_oeis_a267488_R1

-- Reduction oeis-a267488.R1.H1.R2 of step oeis-a267488.R1.H1
-- Credit: @winsid96

/-!
# A267488 by cyclotomic degree

For b ≥ 80, the first n with b < 3^n - 1 is k = floor(log₃(b+1)) + 1.
Testing this single precision suffices. The full prime power goes into
one cyclotomic factor, whose index d is the order modulo p. The real
bound on that factor forces p < 3^φ(d).

The degree-two cases have primes 5 and 7. Completing the square
reduces them to x² + D for D = 1 or 3. Each consecutive pair of
checkpoints i,j certifies all precisions in [i,j). At precision i
both possible residues lie outside the interval for x even at j-1.
The fold proposes roots by Newton iteration. The kernel checks their
squares and both inequalities directly, so no assumption on the
iteration is needed.

Theorem fourth proves the full n = 4 case. Theorem necessary gives
the converse of the reduction. The two quadratic tails and the
higher-degree exclusion remain open.

Source: https://oeis.org/A267488
-/

namespace OMA.R_oeis_a267488_R1_H1_R2

open Polynomial OMA.S_oeis_a267488

section

theorem precision (b n : ℕ) (h : b + 1 < 3 ^ n) : Nat.log 3 (b+1) + 1 ≤ n :=
  (Nat.log_lt_iff_lt_pow (by decide : 1 < 3) (by omega : b + 1 ≠ 0)).mpr h

theorem finite_check : ∀ p b : Fin 80, (p.val).Prime → 3 ≤ p.val → p.val < b.val →
    b.val ^ (p.val - 1) % p.val ^ 4 ≠ 1 := by
  decide +kernel

lemma first_range {b p n : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (hb : p < b) (hn : 3 < n) (h : b ^ (p - 1) ≡ 1 [MOD p ^ n]) : 80 ≤ b := by
  by_contra! hlt
  apply finite_check ⟨p,by omega⟩ ⟨b,hlt⟩ hp h3 hb
  have H := h.of_dvd (pow_dvd_pow p (show 4 ≤ n by omega))
  change b ^ (p-1) % p ^ 4 = 1
  exact Eq.trans H (Nat.mod_eq_of_lt (one_lt_pow₀ (by omega : 1 < p) (by decide : (4 : ℕ) ≠ 0)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R2.H4.R1.lean#L755-L760 (via LTS Wiki)
private theorem root_of_dvd {q M r : ℕ} (rd : r∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs) :
    (cyclotomic M (ZMod r)).IsRoot (q:ZMod r) := by
  have zero : (((cyclotomic M ℤ).eval (q:ℤ) : ℤ) : ZMod r)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr rd)
  have e := cyclotomic.eval_apply (q:ℤ) M (Int.castRingHom (ZMod r))
  exact (show (cyclotomic M (ZMod r)).eval (q:ZMod r)=_ by simpa using e).trans zero
variable {b d p n : ℕ}

theorem factorization (hp : p.Prime) :
    ∏ d ∈ (p-1).divisors, (cyclotomic d ℤ).eval (b : ℤ) = (b : ℤ)^(p-1) - 1 := by
  rw [← Polynomial.eval_prod, prod_cyclotomic_eq_X_pow_sub_one (show 0 < p-1 by
    have := hp.two_le
    omega)]
  simp

lemma exact_index (hp : p.Prime) (hd : d ∈ (p-1).divisors)
    (h : (p : ℤ) ∣ (cyclotomic d ℤ).eval (b : ℤ)) :
    d = orderOf (b : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd0 := Nat.pos_of_mem_divisors hd
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.mem_divisors.mp hd).1
  have hnp : ¬p ∣ d := fun e => by
    have := Nat.le_of_dvd hd0 e
    omega
  let _ : NeZero (d : ZMod p) := ⟨mt (ZMod.natCast_eq_zero_iff d p).mp hnp⟩
  exact (isRoot_cyclotomic_iff.mp (root_of_dvd (Int.natCast_dvd.mp h))).eq_orderOf

theorem localize (hp : p.Prime) (hn : 0 < n) (h : b ^ (p - 1) ≡ 1 [MOD p ^ n]) :
    ∃ d ∈ (p-1).divisors, d = orderOf (b : ZMod p) ∧
      (p : ℤ) ^ n ∣ (cyclotomic d ℤ).eval (b : ℤ) := by
  have hpow : (p : ℤ) ^ n ∣ ∏ d ∈ (p-1).divisors, (cyclotomic d ℤ).eval (b : ℤ) := by
    rw [factorization hp]
    simpa using Nat.modEq_iff_dvd.mp h.symm
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨d,hd,dvd⟩ := (prime.dvd_finsetProd_iff _).mp
    ((dvd_pow_self (p : ℤ) hn.ne').trans hpow)
  have e := exact_index hp hd dvd
  refine ⟨d,hd,e,?_⟩
  rw [← Finset.mul_prod_erase _ _ hd] at hpow
  apply prime.pow_dvd_of_dvd_mul_right n _ hpow
  intro hrest
  obtain ⟨j,hj,hj'⟩ := (prime.dvd_finsetProd_iff _).mp hrest
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
  exact ne ((exact_index hp mem hj').trans e.symm)

theorem recombine (hp : p.Prime) (hd : d ∈ (p-1).divisors)
    (h : (p : ℤ) ^ n ∣ (cyclotomic d ℤ).eval (b : ℤ)) :
    b ^ (p - 1) ≡ 1 [MOD p ^ n] := by
  have hpow := h.trans (Finset.dvd_prod_of_mem (fun j => (cyclotomic j ℤ).eval (b : ℤ)) hd)
  rw [factorization hp] at hpow
  apply Nat.ModEq.symm
  simpa [Nat.modEq_iff_dvd] using hpow

end

section

variable {p D k r n x : ℕ}

/-- A single centered root leaves an empty interval for both possible signs. -/
lemma square_window (hp : p.Prime) (hr : p ^ k ∣ r ^ 2 + D) (hu : ¬ p ∣ 2 * r)
    (hx : x < r) (hs : x + r < p ^ k) : ¬ p ^ k ∣ x ^ 2 + D := by
  intro bad
  have e : (r ^ 2 + D) - (x ^ 2 + D) = (r - x) * (r + x) := by
    rw [Nat.add_sub_add_right, Nat.sq_sub_sq, Nat.mul_comm]
  have prod := e ▸ Nat.dvd_sub hr bad
  have hm : p ∣ r - x := by
    by_contra h
    have := Nat.le_of_dvd (by omega : 0 < r + x)
      (hp.prime.pow_dvd_of_dvd_mul_left k h prod)
    omega
  have ha : p ∣ r + x := by
    by_contra h
    have := Nat.le_of_dvd (by omega : 0 < r - x)
      (hp.prime.pow_dvd_of_dvd_mul_right k h prod)
    omega
  apply hu
  convert Nat.dvd_add hm ha using 1
  omega

/-- Consecutive checkpoints k,j certify every precision in [k,j). -/
theorem blocks (p D c r lo hi : ℕ) (steps : List ℕ) (hp : p.Prime)
    (endpt : hi ∈ lo :: steps)
    (check : (lo :: steps).IsChain (fun k j =>
      let z := r % p ^ k
      p ^ k ∣ z ^ 2 + D ∧ ¬ p ∣ 2 * z ∧
        c * 3 ^ (j-1) ≤ z ∧ c * 3 ^ (j-1) + z ≤ p ^ k))
    (hn : lo ≤ n) (hm : n < hi) (hx : x < c * 3 ^ n) : ¬p ^ n ∣ x ^ 2 + D := by
  induction steps generalizing lo with
  | nil =>
    simp only [List.mem_singleton] at endpt
    omega
  | cons j rest ih =>
    rw [List.isChain_cons_cons] at check
    rcases List.mem_cons.mp endpt with h|h
    · omega
    by_cases nj : n < j
    · obtain ⟨root,unit,low,high⟩ := check.1
      have small := hx.trans_le (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_right (by decide : 0 < 3) (show n ≤ j-1 by omega)))
      exact fun bad => square_window hp root unit (small.trans_le low)
        ((Nat.add_lt_add_right small _).trans_le high) ((pow_dvd_pow p hn).trans bad)
    exact ih j h check.2 (by omega)

set_option maxHeartbeats 1800000 in
theorem verify5 (hn : 5 ≤ n) (hm : n ≤ 2048) (hx : x < 1 * 3 ^ n) :
    ¬ 5 ^ n ∣ x ^ 2 + 1 := by
  refine blocks 5 1 1
    ((List.range 11).foldl (fun z i =>
      let m := 5 ^ (2 ^ (i+1))
      (z * (z*z + 3) * (1*m+1) / 2) % m) 2)
    5 2049 [7,10,14,19,27,38,54,78,112,164,240,351,512,749,1096,1605,2049] (by decide) (by decide) ?_ hn (by omega) hx
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem verify7 (hn : 5 ≤ n) (hm : n ≤ 2048) (hx : x < 2 * 3 ^ n) :
    ¬ 7 ^ n ∣ x ^ 2 + 3 := by
  refine blocks 7 3 2
    ((List.range 11).foldl (fun z i =>
      let m := 7 ^ (2 ^ (i+1))
      (z * (z*z + 9) * (5*m+1) / 6) % m) 2)
    5 2049 [7,11,18,30,52,90,158,279,492,870,1540,2049] (by decide) (by decide) ?_ hn (by omega) hx
  decide +kernel

end

section

variable {b d p n : ℕ}

lemma degree_bound (hb : 1 < b) (hd : 0 < d) (limit : b + 1 < 3 ^ n)
    (h : (p : ℤ) ^ n ∣ (cyclotomic d ℤ).eval (b : ℤ)) :
    p < 3 ^ d.totient := by
  have le : (p : ℤ) ^ n ≤ (cyclotomic d ℤ).eval (b : ℤ) :=
    Int.le_of_dvd (cyclotomic_pos' d (by exact_mod_cast hb)) h
  have upper := cyclotomic_eval_le_add_one_pow_totient (Nat.one_lt_cast.mpr hb : (1 : ℝ) < b) d
  have ev : (cyclotomic d ℝ).eval (b : ℝ) = (↑((cyclotomic d ℤ).eval (b : ℤ) : ℤ) : ℝ) := by
    simpa using cyclotomic.eval_apply (b : ℤ) d (Int.castRingHom ℝ)
  rw [ev] at upper
  have le' : p ^ n ≤ (b+1) ^ d.totient := by
    have cast : (p : ℝ) ^ n ≤ (↑((cyclotomic d ℤ).eval (b : ℤ) : ℤ) : ℝ) := by exact_mod_cast le
    exact_mod_cast cast.trans upper
  have lt := le'.trans_lt (Nat.pow_lt_pow_left limit (Nat.totient_pos.mpr hd).ne')
  rw [← pow_mul, Nat.mul_comm, pow_mul] at lt
  by_contra! hge
  exact lt.not_ge (Nat.pow_le_pow_left hge n)

lemma large_index (p3 : 3 ≤ p) (hd : 0 < d) (size : p < 3 ^ d.totient) : 3 ≤ d := by
  by_contra! h
  rw [Nat.totient_eq_one_iff.mpr (show d = 1 ∨ d = 2 by omega),pow_one] at size
  omega

lemma large_degree (hp : 11 ≤ p) (hd : 3 ≤ d) (size : p < 3 ^ d.totient) :
    4 ≤ d.totient := by
  obtain ⟨k,hk⟩ := Nat.totient_even hd
  by_contra! h
  have le := Nat.pow_le_pow_right (by decide : 0 < 3) (show d.totient ≤ 2 by omega)
  omega

lemma witness (hn : 3 < n) : 1 < 3 ^ n - 1 ∧
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p < 3 ^ n - 1 ∧
      (3 ^ n - 1) ^ (p-1) ≡ 1 [MOD p ^ n] := by
  have low := Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ n by omega)
  refine ⟨by omega,3,by decide,by decide,by omega,?_⟩
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd]
  push_cast [show 1 ≤ 3 ^ n by omega]
  refine ⟨(3 : ℤ)^n - 2,?_⟩
  ring

theorem exact_for (hn : 3 < n) (lower : ∀ b p : ℕ, p.Prime → Odd p → p < b →
    b ^ (p-1) ≡ 1 [MOD p ^ n] → 3 ^ n - 1 ≤ b) : a n = 3 ^ n - 1 := by
  have ne : {b : ℕ | 1 < b ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p < b ∧
      b ^ (p - 1) ≡ 1 [MOD p ^ n]}.Nonempty := ⟨_,witness hn⟩
  unfold a
  apply le_antisymm (Nat.sInf_le (witness hn))
  obtain ⟨_,p,hp,odd,lt,eq⟩ := Nat.sInf_mem ne
  exact lower _ p hp odd lt eq

lemma three_le (hp : p.Prime) (odd : Odd p) : 3 ≤ p := by
  have := hp.two_le
  obtain ⟨k,h⟩ := odd
  omega

theorem fourth : a 4 = 80 := by
  change a 4 = 3 ^ 4 - 1
  exact exact_for (by decide) fun _ _ hp odd lt eq =>
    first_range hp (three_le hp odd) lt (by decide) eq

end

section

variable {n b d : ℕ}

lemma eval_four (b : ℕ) : (cyclotomic 4 ℤ).eval (b : ℤ) = (b : ℤ)^2 + 1 := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) (by decide : Nat.Prime 2)
  change cyclotomic 4 ℤ = _ at h
  rw [h]
  simp [Finset.sum_range_succ, add_comm]

lemma eval_three (b : ℕ) :
    (cyclotomic 3 ℤ).eval (b : ℤ) = (b : ℤ)^2 + b + 1 := by
  simp [cyclotomic_three]

lemma eval_six (b : ℕ) :
    (cyclotomic 6 ℤ).eval (b : ℤ) = (b : ℤ)^2 - b + 1 := by
  simp [cyclotomic_six]

lemma five_window (hn : 5 ≤ n) (hm : n ≤ 2048) (lt : b + 1 < 3 ^ n) :
    ¬ (5 : ℤ) ^ n ∣ (b : ℤ)^2 + 1 := by
  intro h
  apply verify5 hn hm (show b < 1 * 3 ^ n by omega)
  exact_mod_cast h

lemma seven_plus (hn : 5 ≤ n) (hm : n ≤ 2048) (lt : b + 1 < 3 ^ n) :
    ¬ (7 : ℤ) ^ n ∣ (b : ℤ)^2 + b + 1 := by
  intro h
  have e : 4 * ((b : ℤ)^2 + b + 1) = ((2 * (b : ℤ) + 1)^2 + 3) := by ring
  have hd := dvd_mul_of_dvd_right h (4 : ℤ)
  rw [e] at hd
  apply verify7 hn hm (show 2 * b + 1 < 2 * 3 ^ n by omega)
  exact_mod_cast hd

lemma seven_minus (hn : 5 ≤ n) (hm : n ≤ 2048) (hb : 0 < b) (lt : b + 1 < 3 ^ n) :
    ¬ (7 : ℤ) ^ n ∣ (b : ℤ)^2 - b + 1 := by
  intro h
  have e : 4 * ((b : ℤ)^2 - b + 1) = ((↑(2*b-1 : ℕ) : ℤ)^2 + 3) := by
    push_cast [show 1 ≤ 2 * b by omega]
    ring
  have hd := dvd_mul_of_dvd_right h (4 : ℤ)
  rw [e] at hd
  apply verify7 hn hm (show 2 * b - 1 < 2 * 3 ^ n by omega)
  exact_mod_cast hd

lemma index_five (hd : 3 ≤ d) (dv : d ∣ 5-1) : d = 4 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 5-1) dv
  interval_cases d <;> norm_num at *

lemma index_seven (hd : 3 ≤ d) (dv : d ∣ 7-1) : d = 3 ∨ d = 6 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 7-1) dv
  interval_cases d <;> norm_num at *

theorem quadratic_cutoff {p : ℕ} (hp : p = 5 ∨ p = 7) (hd : 3 ≤ d) (dv : d ∣ p-1)
    (hn : 5 ≤ n) (hb : 0 < b) (lt : b + 1 < 3 ^ n)
    (hit : (p : ℤ) ^ n ∣ (cyclotomic d ℤ).eval (b : ℤ)) : 2048 < n := by
  by_contra! hm
  rcases hp with rfl|rfl
  · obtain rfl := index_five hd dv
    rw [eval_four] at hit
    exact five_window hn hm lt hit
  rcases index_seven hd dv with rfl|rfl
  · rw [eval_three] at hit
    exact seven_plus hn hm lt hit
  · rw [eval_six] at hit
    exact seven_minus hn hm hb lt hit

end

section

/-- Order four at the prime five, beyond the certified range. -/
def H1 : Prop := ∀ b : ℕ, 2048 ≤ Nat.log 3 (b+1) →
    ¬ (5 : ℤ) ^ (Nat.log 3 (b+1) + 1) ∣ (b : ℤ)^2 + 1

/-- Orders three and six at the prime seven. -/
def H2 : Prop := ∀ b : ℕ, 2048 ≤ Nat.log 3 (b+1) →
    (¬ (7 : ℤ) ^ (Nat.log 3 (b+1) + 1) ∣ (b : ℤ)^2 + b + 1) ∧
    (¬ (7 : ℤ) ^ (Nat.log 3 (b+1) + 1) ∣ (b : ℤ)^2 - b + 1)

/-- Higher degrees. For each fixed d only a finite set of primes remains. -/
def H3 : Prop := ∀ d : ℕ, 3 ≤ d → 4 ≤ d.totient →
    ∀ p : ℕ, p.Prime → 11 ≤ p → d ∣ p-1 → p < 3 ^ d.totient →
    ∀ b : ℕ, 80 ≤ b → p < b → d = orderOf (b : ZMod p) →
      ¬ (p : ℤ) ^ (Nat.log 3 (b+1) + 1) ∣ (cyclotomic d ℤ).eval (b : ℤ)

lemma precision_ge {b : ℕ} : 80 ≤ b ↔ 4 ≤ Nat.log 3 (b+1) := by
  rw [Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega : b+1 ≠ 0)]
  omega

theorem necessary (h : OMA.R_oeis_a267488_R1.H1) : H1 ∧ H2 ∧ H3 := by
  have avoid (p b d : ℕ) (hp : p.Prime) (odd : Odd p) (hb : p < b) (hd : d ∣ p-1)
      (hl : 4 ≤ Nat.log 3 (b+1)) :
      ¬ (p : ℤ) ^ (Nat.log 3 (b+1) + 1) ∣ (cyclotomic d ℤ).eval (b : ℤ) := by
    intro bad
    have := hp.two_le
    have hit := recombine hp (Nat.mem_divisors.mpr ⟨hd,by omega⟩) bad
    have le : a (Nat.log 3 (b+1) + 1) ≤ b := by
      unfold a
      exact Nat.sInf_le ⟨by omega,p,hp,odd,hb,hit⟩
    rw [h _ (by omega)] at le
    have up := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (b+1)
    omega
  refine ⟨?_,?_,?_⟩
  · intro b hl
    have lim := (precision_ge (b := b)).mpr (le_trans (by decide : 4 ≤ 2048) hl)
    rw [← eval_four]
    exact avoid 5 b 4 (by decide) (by decide) (by omega) (by decide) (by omega)
  · intro b hl
    have lim := (precision_ge (b := b)).mpr (le_trans (by decide : 4 ≤ 2048) hl)
    rw [← eval_three,← eval_six]
    exact ⟨avoid 7 b 3 (by decide) (by decide) (by omega) (by decide) (by omega),
      avoid 7 b 6 (by decide) (by decide) (by omega) (by decide) (by omega)⟩
  · intro d _ _ p hp h11 dv _ b h80 lt _
    exact avoid p b d hp (hp.odd_of_ne_two (by omega)) lt dv (precision_ge.mp h80)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a267488_R1.H1 := by
  intro h5 h7 high n hn
  apply exact_for hn
  intro b p hp odd pb eq
  have p3 := three_le hp odd
  have h80 := first_range hp p3 pb hn eq
  by_contra! short
  let k := Nat.log 3 (b+1) + 1
  have hk : 5 ≤ k := Nat.succ_le_succ (precision_ge.mp h80)
  have kn : k ≤ n := precision _ _ (by omega)
  have lt : b + 1 < 3 ^ k := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨d,hd,ord,hit⟩ := localize hp (show 0 < k by omega)
    (eq.of_dvd (pow_dvd_pow p kn))
  have pos := Nat.pos_of_mem_divisors hd
  have dv := (Nat.mem_divisors.mp hd).1
  have size := degree_bound (by omega : 1 < b) pos lt hit
  have d3 := large_index p3 pos size
  have lower := Nat.le_of_dvd (show 0 < p-1 by omega) dv
  by_cases h11 : 11 ≤ p
  · exact high d d3 (large_degree h11 d3 size) p hp h11 dv size b h80 pb ord hit
  have alternatives : p = 5 ∨ p = 7 := by
    have : 4 ≤ p := by omega
    have : p ≤ 10 := by omega
    interval_cases p <;> revert hp <;> decide
  have cutoff := quadratic_cutoff alternatives d3 dv hk (by omega) lt hit
  have tail : 2048 ≤ Nat.log 3 (b+1) := Nat.le_of_succ_le_succ cutoff
  rcases alternatives with rfl|rfl
  · obtain rfl := index_five d3 dv
    rw [eval_four] at hit
    exact h5 b tail hit
  rcases index_seven d3 dv with rfl|rfl
  · rw [eval_three] at hit
    exact (h7 b tail).1 hit
  · rw [eval_six] at hit
    exact (h7 b tail).2 hit

end

end OMA.R_oeis_a267488_R1_H1_R2

import OMAReductions.R_oeis_a352148_R1_H2_R1_H2_R1

/-!
# A352148, shifted odd cores with 1 ≤ k ≤ 300

A decimal mask has only digits 0 and 1. Write n = floor(sqrt c), x = a + 10^k*n.
A putative collision requires x²+n to be a mask. We eliminate the search over
all shifts and all masked suffixes a. For fixed n the pair (k,a) is unique if
it exists. The loop below reconstructs it from n alone.

Let j be the first non-mask position of n starting at the units position.
The digit there must be 8 or 9. The first non-mask position of x is k+j.
If s is a power of ten and t = x mod s, the next digit of x changes the
digit of t²+n at place s by twice that digit, modulo 10. Thus the two possible
bits have disjoint acceptance sets. A digit 8 or 9 of x makes both bits fail.
The first failure locates the shift, even when the non-mask digit of n is
arbitrarily far from its units position.

For d-digit n only the leading mask p = c / 10^d needs to be enumerated.
The tail bound gives at most two adjacent roots, at most one per residue
class. The cases left below are the units classes 9 and 0, each with just
one deterministic test per prefix. The finite certificate first excludes
all n below 10^9 in the assigned range. The number of digits is unbounded.

Based on the entry by Steven Lu at https://oeis.org/A352148. This step uses the public decimal splitting
lemmas allowed_step and mask_parts from the earlier A352148 reductions.
-/

namespace OMA.R_oeis_a352148_R1_H2_R1_H2_R1_H1_R1
open A352148

private theorem digit {z : ℕ} (hz : ∀ u ∈ Nat.digits 10 z, u = 0 ∨ u = 1)
    (i : ℕ) : z / 10^i % 10 ≤ 1 := by
  have h := ((allowed_step 1 _).1 (mask_parts i hz).2).1
  omega

private theorem first_bad {n : ℕ}
    (hn : ¬ ∀ u ∈ Nat.digits 10 n, u = 0 ∨ u = 1) :
    let j := ((Nat.digits 10 n).takeWhile (· ≤ 1)).length
    (∀ i < j, n / 10^i % 10 ≤ 1) ∧ 2 ≤ n / 10^j % 10 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp : n ≠ 0 := by
      rintro rfl
      exact hn (allowed_zero 1)
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n), List.takeWhile_cons]
    by_cases hu : n % 10 ≤ 1
    · have ht : ¬ ∀ u ∈ Nat.digits 10 (n / 10), u = 0 ∨ u = 1 := by
        intro h
        exact hn ((allowed_step 1 n).2 ⟨by omega, h⟩)
      obtain ⟨hl,hh⟩ := ih (n / 10) (Nat.div_lt_self (by omega) (by decide)) ht
      simp only [decide_eq_true_eq, hu, if_true, List.length_cons]
      constructor
      · intro i hi
        cases i with
        | zero => simpa using hu
        | succ i =>
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          exact hl i (Nat.lt_of_succ_lt_succ hi)
      · rw [pow_succ', ← Nat.div_div_eq_div_mul]
        exact hh
    · simp [hu]
      omega

/-- The change to digit i caused by the next digit of x is twice that digit. -/
private theorem square_digit {x : ℕ} (hx : x % 10 = 1) (n i : ℕ) (hi : 0 < i) :
    (x^2+n) / 10^i % 10 =
    (((x % 10^i)^2+n) / 10^i % 10 + 2*(x / 10^i % 10)) % 10 := by
  let p := 10^i
  have hp : 0 < p := by dsimp [p]; positivity
  have hd : 10 ∣ p := dvd_pow_self _ hi.ne'
  have hl : x % p % 10 = 1 := by rw [Nat.mod_mod_of_dvd _ hd, hx]
  have hz : p % 10 = 0 := Nat.mod_eq_zero_of_dvd hd
  have he : x^2+n = (x%p)^2+n + p * (2*(x%p)*(x/p) + p*(x/p)^2) := by
    calc
      _ = (x%p + p*(x/p))^2+n := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [he, Nat.add_mul_div_left _ _ hp, Nat.add_mod, Nat.add_mod (2*(x%p)*(x/p)),
      Nat.mul_mod p, hz, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod,
      Nat.mul_mod (2*(x%p)), Nat.mul_mod 2 (x%p), hl]
  change (_ + (2 % 10 * 1 % 10 * (x/p%10)) % 10) % 10 = _
  norm_num [p, Nat.add_mod_mod]
  omega

private theorem low_square_digit {x n i : ℕ} (hx : x % 10 = 1) (hn : n % 10 = 0)
    (hi : 0 < i) (h : x % 10^i = 1) :
    (x^2+n) / 10^i % 10 = (n / 10^i % 10 + 2*(x / 10^i % 10)) % 10 := by
  have hq : (1+n) / 10^i = n / 10^i := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul n]
    rw [show (1+n)/10 = n/10 by omega]
  rw [square_digit hx n i hi,h,one_pow,hq]

/-- Before the first bad digit of n, the square contributes just its units digit.
At the first bad digit an incoming two is the only possible correction. -/
private theorem bad_shape {x n j L : ℕ}
    (hx : x % 10 = 1) (hxL : ∀ i < L, x / 10^i % 10 ≤ 1) (hj : j < L)
    (hl : ∀ i < j, n / 10^i % 10 ≤ 1) (hh : 2 ≤ n / 10^j % 10)
    (hy : ∀ u ∈ Nat.digits 10 (x^2+n), u = 0 ∨ u = 1) :
    8 ≤ n / 10^j % 10 := by
  have hu := ((allowed_step 1 _).1 hy).1
  rw [Nat.add_mod, Nat.pow_mod, hx] at hu
  norm_num at hu
  by_cases hz : j = 0
  · simp only [hz, pow_zero, Nat.div_one] at hh ⊢
    omega
  have hn : n % 10 = 0 := by
    have h := hl 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h
    omega
  have small : ∀ i, 0 < i → i ≤ j → x % 10^i = 1 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro _ hij
      by_cases hi : i = 0
      · simpa [hi] using hx
      have ha := ih (by omega) (by omega)
      have h1 := digit hy i
      rw [low_square_digit hx hn (by omega) ha] at h1
      have h2 := hl i hij
      have h3 := hxL i (by omega)
      have hd : x / 10^i % 10 = 0 := by omega
      rw [pow_succ, Nat.mod_mul, ha, hd]
      simp
  have hh' := digit hy j
  rw [low_square_digit hx hn (by omega) (small _ (by omega) le_rfl)] at hh'
  have h4 := hxL j hj
  omega

/-- Recover the entire initial binary-digit block of x. At every position there
is at most one admissible bit. The 8 or 9 after the block forces a stop. -/
private theorem reconstruct {x n L f : ℕ} (hx : x % 10 = 1)
    (hy : ∀ u ∈ Nat.digits 10 (x^2+n), u = 0 ∨ u = 1)
    (hxL : ∀ i < L, x / 10^i % 10 ≤ 1) (hend : 8 ≤ x / 10^L % 10)
    (hL : 0 < L) (hf : L ≤ f) :
    let run := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ)
      (fun s t => (s,t))
      (fun _ go s t =>
        let e := (t^2+n) / s % 10
        if e ≤ 1 then go (s*10) t
        else if 8 ≤ e then go (s*10) (t+s)
        else (s,t))
    run f 10 1 = (10^L, x % 10^L) := by
  let run := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ)
      (fun s t => (s,t))
      (fun _ go s t =>
        let e := (t^2+n) / s % 10
        if e ≤ 1 then go (s*10) t
        else if 8 ≤ e then go (s*10) (t+s)
        else (s,t))
  have step (m s t : ℕ) : run (m+1) s t =
      (if (t^2+n) / s % 10 ≤ 1 then run m (s*10) t
       else if 8 ≤ (t^2+n) / s % 10 then run m (s*10) (t+s)
       else (s,t)) := rfl
  have go (m i : ℕ) (hi : 0 < i) (hil : i ≤ L) (hm : L < i+m) :
      run m (10^i) (x % 10^i) = (10^L,x % 10^L) := by
    induction m generalizing i with
    | zero => omega
    | succ m ih =>
      rw [step]
      have h := digit hy i
      rw [square_digit hx n i hi] at h
      by_cases hit : i = L
      · subst i
        rw [if_neg (by omega), if_neg (by omega)]
      have hd := hxL i (by omega)
      have next := ih (i+1) (by omega) (by omega) (by omega)
      rw [pow_succ, Nat.mod_mul] at next
      rcases show x / 10^i % 10 = 0 ∨ x / 10^i % 10 = 1 by omega with h0 | h1
      · rw [if_pos (by omega)]
        simpa only [h0, mul_zero, add_zero] using next
      · rw [if_neg (by omega), if_pos (by omega)]
        simpa only [h1, mul_one] using next
  exact (show run f 10 1 = _ from by simpa only [pow_one, hx] using go f 1 (by decide) hL (by omega))

private theorem split_low {n k a j : ℕ} (hk : 0 < k) (ha : a < 10^k)
    (hu : a % 10 = 1) (hm : ∀ z ∈ Nat.digits 10 a, z = 0 ∨ z = 1)
    (hlo : ∀ i < j, n / 10^i % 10 ≤ 1) :
    let x := a + 10^k*n
    x % 10 = 1 ∧ (∀ i < k+j, x / 10^i % 10 ≤ 1) ∧ x / 10^(k+j) = n / 10^j := by
  let x := a + 10^k*n
  have hrem : x % 10^k = a := by
    unfold x
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hdiv : x / 10^k = n := by
    unfold x
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
  change x % 10 = 1 ∧ (∀ i < k+j, x / 10^i % 10 ≤ 1) ∧ x / 10^(k+j) = n / 10^j
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.mod_mod_of_dvd x (dvd_pow_self 10 hk.ne'), hrem, hu]
  · intro i hi
    by_cases hik : i < k
    · have hd : 10^i*10 ∣ (10:ℕ)^k := by
        rw [← pow_succ]
        exact pow_dvd_pow _ hik
      calc
        _ = x % (10^i * 10) / 10^i := (Nat.mod_mul_right_div_self ..).symm
        _ = x % 10^k % (10^i * 10) / 10^i := by rw [Nat.mod_mod_of_dvd _ hd]
        _ ≤ 1 := by rw [hrem, Nat.mod_mul_right_div_self]; exact digit hm i
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
      rw [pow_add, ← Nat.div_div_eq_div_mul, hdiv]
      exact hlo b (by omega)
  · rw [pow_add, ← Nat.div_div_eq_div_mul, hdiv]

private theorem tail_bound (d r : ℕ) (hr : r < 10^d)
    (hm : ∀ z ∈ Nat.digits 10 r, z = 0 ∨ z = 1) : 9*r < 10^d := by
  induction d generalizing r with
  | zero => simp at hr; simp [hr]
  | succ d ih =>
    rw [pow_succ] at hr ⊢
    obtain ⟨hu,ht⟩ := (allowed_step 1 r).mp hm
    have h := ih (r/10) (by omega) ht
    omega

/-- In a block with a fixed leading mask p, the tail contributes less than
one ninth of the place value. There are at most two possible square roots. -/
private theorem prefix_pair {n c d : ℕ} (hn : n = c.sqrt)
    (hm : ∀ z ∈ Nat.digits 10 c, z = 0 ∨ z = 1)
    (hp : 2 ≤ n) (hd : 10^d ≤ 10*n) :
    let b := (c / 10^d) * 10^d
    (n = b.sqrt ∨ n = b.sqrt + 1) ∧ n^2 ≤ b + (10^d-1)/9 := by
  let b := (c / 10^d) * 10^d
  have he : b + c % 10^d = c := by
    unfold b
    rw [Nat.mul_comm, Nat.div_add_mod]
  have ht := tail_bound d _ (Nat.mod_lt c (by positivity)) (mask_parts d hm).1
  have hs : n^2 ≤ c := by rw [hn, pow_two]; exact Nat.sqrt_le _
  have hl : b.sqrt ≤ n := hn.symm ▸ Nat.sqrt_le_sqrt (show b ≤ c by omega)
  have hu : n ≤ b.sqrt + 1 := by
    by_contra! h
    have hlt := Nat.lt_succ_sqrt' b
    have hsq := Nat.pow_le_pow_left (show b.sqrt+1 ≤ n-1 by omega) 2
    have heq : (n-1)^2 + 2*n = n^2+1 := by
      have h1 : n = n-1+1 := by omega
      nlinarith
    change b < (b.sqrt+1)^2 at hlt
    omega
  exact ⟨by change n = b.sqrt ∨ n = b.sqrt + 1; omega, by change n^2 ≤ b + _; omega⟩

/- Verify every masked prefix of c with ten positions, discarding eight positions.
The Newton estimates only supply candidates. Both bracket inequalities are checked.
Eight steps suffice here because every surviving loop stops early, as checked by
the certificate and transferred to the full loop by stability. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem bounded {n c j s t : ℕ}
    (hc : n = c.sqrt) (hm : ∀ d ∈ Nat.digits 10 c, d = 0 ∨ d = 1)
    (hn : 10049880 ≤ n) (hu : n % 10 = 0 ∨ n % 10 = 9)
    (hlo : ∀ i < j, n / 10^i % 10 ≤ 1) (hh : 8 ≤ n / 10^j % 10)
    (hj : j < 12) (hs : 10^j < s)
    (hrec : (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ)
      (fun s t => (s,t))
      (fun _ go s t =>
        let e := (t^2+n) / s % 10
        if e ≤ 1 then go (s*10) t
        else if 8 ≤ e then go (s*10) (t+s)
        else (s,t))) (if n%10 = 9 then 300 else 312) 10 1 = (s,t))
    (hy : ∀ u ∈ Nat.digits 10 ((t+s*(n/10^j))^2+n), u = 0 ∨ u = 1) :
    10^9 ≤ n := by
  by_contra! hsmall
  let run (n : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ)
      (fun s t => (s,t))
      (fun _ go s t =>
        let e := (t^2+n) / s % 10
        if e ≤ 1 then go (s*10) t
        else if 8 ≤ e then go (s*10) (t+s)
        else (s,t))
  let skip (n : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun s => s) (fun _ go s => if n / s % 10 ≤ 1 then go (s*10) else s)
  let bits : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ go z => if z % 10 ≤ 1 then go (z / 10) else false)
  let exclude (n q s t : ℕ) : Bool := if s ≤ q then true else !(bits 12 ((t+s*(n/q))^2+n))
  let reject (n : ℕ) : Bool :=
    if n < 10049880 then true
    else if n % 10 = 0 ∨ n % 10 = 9 then
      let q : ℕ := skip n 12 1
      if n / q % 10 < 8 then true else
      let r : ℕ × ℕ := run n 8 10 1
      if 10^9 ≤ r.1 then false else exclude n q r.1 r.2
    else true
  let guess (b : ℕ) :=
    let init := if b < 10^15 then 10000000 else if b < 10^16 then 31622777
      else if b < 10^17 then 100000000 else 316227767
    let step := fun r : ℕ => (r+b/r)/2
    let u := step (step (step init))
    if b < u*u then u-1 else u
  let cover (p : ℕ) : Bool :=
    let b := p * 10^8
    if b+11111111 < 10049880^2 then true else
    let u := guess b
    if u^2 ≤ b ∧ b < (u+1)^2 then
      reject u && (if (u+1)^2 ≤ b+11111111 then reject (u+1) else true)
    else false
  let allBits : ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun p _ => cover p)
    (fun _ go p s => go p (s*10) && go (p+s) (s*10))
  have skip_ok (m i : ℕ) (hi : i ≤ j) (hf : j < i+m) :
      skip n m (10^i) = 10^j := by
    induction m generalizing i with
    | zero => omega
    | succ m ih =>
      change (if n / 10^i % 10 ≤ 1 then skip n m (10^i*10) else 10^i) = _
      by_cases he : i = j
      · subst i
        rw [if_neg (by omega)]
      · rw [if_pos (hlo i (by omega)), ← pow_succ]
        exact ih (i+1) (by omega) (by omega)
  have bits_ok (m z : ℕ) (h : ∀ u ∈ Nat.digits 10 z, u = 0 ∨ u = 1) :
      bits m z = true := by
    induction m generalizing z with
    | zero => rfl
    | succ m ih =>
      obtain ⟨hu,ht⟩ := (allowed_step 1 z).mp h
      change (if z % 10 ≤ 1 then bits m (z / 10) else false) = true
      rw [if_pos (by omega), ih _ ht]
  have stable (f m s t : ℕ) (hf : f ≤ m)
      (he : (run n f s t).1 < s*10^f) : run n f s t = run n m s t := by
    have step (u s t : ℕ) : run n (u+1) s t =
        (if (t^2+n)/s%10 ≤ 1 then run n u (s*10) t
         else if 8 ≤ (t^2+n)/s%10 then run n u (s*10) (t+s)
         else (s,t)) := rfl
    induction f generalizing m s t with
    | zero =>
      change s < s * 10^0 at he
      simp at he
    | succ f ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [step, pow_succ' 10 f, ← mul_assoc] at he
        rw [step f, step m]
        split
        next h =>
          rw [if_pos h] at he
          exact ih _ _ _ (by omega) he
        next h =>
          rw [if_neg h] at he
          split
          next h' =>
            rw [if_pos h'] at he
            exact ih _ _ _ (by omega) he
          next => rfl
  have forced : reject n = false := by
    have hq : skip n 12 1 = 10^j := by simpa using skip_ok 12 0 (by omega) (by omega)
    have hr : run n (if n%10 = 9 then 300 else 312) 10 1 = (s,t) := hrec
    unfold reject
    rw [if_neg (by omega), if_pos hu]
    dsimp (config := { iota := false }) only
    rw [hq, if_neg (by omega)]
    change (if 10^9 ≤ (run n 8 10 1).1 then false
            else exclude n (10^j) (run n 8 10 1).1 (run n 8 10 1).2) = false
    split
    next => rfl
    next h =>
      have he := stable 8 (if n%10 = 9 then 300 else 312) 10 1
        (by split <;> decide) (by omega)
      rw [he, hr]
      change exclude n (10^j) s t = false
      unfold exclude
      rw [if_neg (by omega), bits_ok _ _ hy]
      rfl
  have all_ok (m p w a : ℕ) (ha : a < 10^m)
      (hm : ∀ z ∈ Nat.digits 10 a, z = 0 ∨ z = 1)
      (hc : allBits m p w = true) : cover (p+w*a) = true := by
    induction m generalizing p w a with
    | zero =>
      have hh : a = 0 := by simpa using ha
      rw [hh, mul_zero, add_zero]
      exact hc
    | succ m ih =>
      change (allBits m p (w*10) && allBits m (p+w) (w*10)) = true at hc
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hu,ht⟩ := (allowed_step 1 a).mp hm
      rw [pow_succ] at ha
      have hd : a/10 < 10^m := by omega
      have he : p+w*a = p+w*(a%10)+(w*10)*(a/10) := by
        calc
          _ = p+w*(a%10+10*(a/10)) := by rw [Nat.mod_add_div]
          _ = _ := by ring
      rw [he]
      rcases hu with he0 | he1
      · rw [he0, mul_zero, add_zero]
        exact ih _ _ _ hd ht hl
      · rw [he1, mul_one]
        exact ih _ _ _ hd ht hr
  have cert : allBits 10 0 1 = true := by decide +kernel
  have clt : c < 10^18 := by
    have h := Nat.lt_succ_sqrt' c
    rw [← hc] at h
    exact h.trans_le (Nat.pow_le_pow_left (show n+1 ≤ 10^9 by omega) 2)
  have pp : c / 10^8 < 10^10 := by omega
  have h := all_ok 10 0 1 (c/10^8) pp (mask_parts 8 hm).2 cert
  rw [one_mul, zero_add] at h
  obtain ⟨hp,hl⟩ := prefix_pair (d := 8) hc hm (by omega) (by omega)
  let b := c / 10^8 * 10^8
  change n^2 ≤ b + 11111111 at hl
  have hmin : 10049880^2 ≤ n^2 := Nat.pow_le_pow_left hn 2
  change (if b+11111111 < 10049880^2 then true else
    if (guess b)^2 ≤ b ∧ b < (guess b+1)^2 then
      reject (guess b) && (if (guess b+1)^2 ≤ b+11111111 then reject (guess b+1) else true)
    else false) = true at h
  rw [if_neg (by omega)] at h
  split at h
  next hbr =>
    have hg : guess b = b.sqrt := Nat.eq_sqrt'.mpr hbr
    rw [hg] at h
    obtain ⟨hu0,hu1⟩ := Bool.and_eq_true_iff.mp h
    rcases (show n = b.sqrt ∨ n = b.sqrt+1 from hp) with he | he
    · rw [← he,forced] at hu0
      exact (by decide : false ≠ true) hu0
    · rw [← he, if_pos hl, forced] at hu1
      exact (by decide : false ≠ true) hu1
  next => exact (by decide : false ≠ true) h

/-- Units digit 9. There is a unique possible root in this residue class,
and the digit loop already returns the shift power and suffix. -/
def H1 : Prop :=
  ∀ d p : ℕ, 10 ≤ d → p < 10^d → (∀ z ∈ Nat.digits 10 p, z = 0 ∨ z = 1) →
    let b := p * 10^d
    let n := 10*(b.sqrt/10)+9
    10^(d-1) ≤ n → n < 10^d → b < (n+1)^2 → n^2 ≤ b + (10^d-1)/9 →
    let r := (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ)
      (fun s t => (s,t))
      (fun _ go s t =>
        let e := (t^2+n) / s % 10
        if e ≤ 1 then go (s*10) t
        else if 8 ≤ e then go (s*10) (t+s)
        else (s,t))) (max d 300) 10 1
    r.1 ≤ 10^300 →
    ¬ ∀ z ∈ Nat.digits 10 ((r.2+r.1*n)^2+n), z = 0 ∨ z = 1

/-- Units digit 0. The same loop must pass the first bad position of n.
Remove the j extra digits to read the shift and suffix. -/
def H2 : Prop :=
  ∀ d p : ℕ, 10 ≤ d → p < 10^d → (∀ z ∈ Nat.digits 10 p, z = 0 ∨ z = 1) →
    let b := p * 10^d
    let n := 10*((b.sqrt+1)/10)
    10^(d-1) ≤ n → n < 10^d → b < (n+1)^2 → n^2 ≤ b + (10^d-1)/9 →
    let j := ((Nat.digits 10 n).takeWhile (· ≤ 1)).length
    8 ≤ n / 10^j % 10 →
    let r := (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ)
      (fun s t => (s,t))
      (fun _ go s t =>
        let e := (t^2+n) / s % 10
        if e ≤ 1 then go (s*10) t
        else if 8 ≤ e then go (s*10) (t+s)
        else (s,t))) (300+j) 10 1
    let B := r.1 / 10^j
    10 ≤ B → B ≤ 10^300 →
    ¬ ∀ z ∈ Nat.digits 10 ((r.2%B+B*n)^2+n), z = 0 ∨ z = 1

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_oeis_a352148_R1_H2_R1_H2_R1.H1 := by
  intro h9 h0 k c a hkmax hk hc hn hbad ha hu hm hy
  let n := c.sqrt
  let j := ((Nat.digits 10 n).takeWhile (· ≤ 1)).length
  let x := a + 10^k*n
  change 10049880 ≤ n at hn
  change ∀ u ∈ Nat.digits 10 (x^2+n), u = 0 ∨ u = 1 at hy
  obtain ⟨hlo,hhi⟩ := first_bad hbad
  change ∀ i < j, n / 10^i % 10 ≤ 1 at hlo
  change 2 ≤ n / 10^j % 10 at hhi
  obtain ⟨hx,hxl,hdiv⟩ := split_low hk ha hu hm hlo
  change x % 10 = 1 at hx
  change ∀ i < k+j, x / 10^i % 10 ≤ 1 at hxl
  change x / 10^(k+j) = n / 10^j at hdiv
  have hh := bad_shape hx hxl (by omega : j < k+j) hlo hhi hy
  have hend : 8 ≤ x / 10^(k+j) % 10 := by rw [hdiv]; exact hh
  have hunit : n%10 = 0 ∨ n%10 = 9 := by
    have hz := ((allowed_step 1 _).mp hy).1
    rw [Nat.add_mod, Nat.pow_mod, hx] at hz
    norm_num at hz
    omega
  have hB : 10 ≤ (10:ℕ)^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hk
  have hBmax := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hkmax
  have hnlarge : 10^9 ≤ n := by
    by_cases h : 10^9 ≤ n
    · exact h
    have hj : j < 12 := by
      by_contra! hj
      have ht : (10:ℕ)^12 ≤ 10^j := Nat.pow_le_pow_right (by decide) hj
      rw [Nat.div_eq_of_lt (by omega : n < 10^j)] at hh
      omega
    have hf : k+j ≤ (if n%10 = 9 then 300 else 312) := by
      split
      next h9 =>
        by_cases hj0 : j = 0
        · omega
        have hl := hlo 0 (by omega)
        simp [h9] at hl
      next => omega
    have hr := reconstruct hx hy hxl hend (by omega) hf
    have hs : 10^j < (10:ℕ)^(k+j) := Nat.pow_lt_pow_right (by decide) (by omega)
    apply bounded (n:=n) (c:=c) rfl hc hn hunit hlo hh hj hs hr
    rw [← hdiv, Nat.mod_add_div]
    exact hy
  let d := Nat.log 10 n + 1
  let p := c / 10^d
  let b := p * 10^d
  have hloN : 10^(d-1) ≤ n := Nat.pow_log_le_self _ (by omega)
  have hhiN : n < 10^d := Nat.lt_pow_succ_log_self (by decide) n
  have hd : 10 ≤ d := by
    by_contra! hd
    have h := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show d ≤ 9 by omega)
    omega
  have hdn : 10^d ≤ 10*n := by
    unfold d
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ hloN
  have hp : p < 10^d := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10:ℕ)^d)).mpr
    rw [← pow_two]
    exact (Nat.lt_succ_sqrt' c).trans_le (Nat.pow_le_pow_left hhiN 2)
  have hpp := (mask_parts d hc).2
  have hb : b < (n+1)^2 := (Nat.div_mul_le_self c (10^d)).trans_lt (Nat.lt_succ_sqrt' c)
  obtain ⟨huv,hb'⟩ := prefix_pair (n:=n) (c:=c) rfl hc (by omega) hdn
  change n = b.sqrt ∨ n = b.sqrt+1 at huv
  rcases hunit with hz | hz
  · have he : 10*((b.sqrt+1)/10) = n := by omega
    have hrest := h0 d p hd hp hpp
    unfold b at he
    dsimp (config := { iota := false }) only at hrest
    rw [he] at hrest
    have htest := hrest hloN hhiN hb hb' hh
    have hr := reconstruct (f:=300+j) hx hy hxl hend (by omega) (by omega)
    dsimp (config := { iota := false }) only at hr
    rw [hr] at htest
    have hquot : (10:ℕ)^(k+j) / 10^j = 10^k := by
      rw [pow_add, Nat.mul_div_cancel _ (by positivity)]
    have hrem : x % 10^(k+j) % 10^k = a := by
      rw [pow_add, Nat.mod_mul_right_mod]
      unfold x
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    dsimp (config := { iota := false }) only at htest
    rw [hquot, hrem] at htest
    exact htest hB hBmax hy
  · have he : 10*(b.sqrt/10)+9 = n := by omega
    have hj : j = 0 := by
      by_contra! hj
      have hl := hlo 0 (by omega)
      simp [hz] at hl
    have hrest := h9 d p hd hp hpp
    unfold b at he
    dsimp (config := { iota := false }) only at hrest
    rw [he] at hrest
    have htest := hrest hloN hhiN hb hb'
    have hr := reconstruct (f:=max d 300) hx hy hxl hend (by omega) (by omega)
    rw [hj, add_zero] at hr
    dsimp (config := { iota := false }) only at hr
    rw [hr] at htest
    have hrem : x % 10^k = a := by
      unfold x
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    dsimp (config := { iota := false }) only at htest
    rw [hrem] at htest
    exact htest hBmax hy

end OMA.R_oeis_a352148_R1_H2_R1_H2_R1_H1_R1

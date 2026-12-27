import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H1_R2

-- Step OeisA215926.conjecture_1.R1.H2.R1.H2.R2.H1.R2.H2
-- Credit: @huynd2210
-- Scan adapted from my proof of the square case.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382322

/-!
A215926. Exponent boxes as suggested in the reduction by @kumagi.
See Shnoudi, On the Almost Perfect Number Conjecture, Computation 7.9.

The ratio of the divisor sum to the prime power increases with its exponent
and is bounded by p/(p-1). This gives a lower and an upper endpoint for
the quotient of the two integers in the test. Boxes for which these bounds
do not decide the obstruction are split until an exact check suffices.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace ExponentBoxes

private def sig (p u : Nat) := (p*u - 1) / (p-1)

private def prune (n p r u v : Nat) (g h : Bool) : Bool :=
  let x := sig p u
  let y := sig r v
  let a := n * u * v
  let d := a - (n-1)*x*y
  let s := a / d
  let t := a % d
  if g || h then
    let l := n * (if g then p-1 else u) * (if h then r-1 else v)
    let w := (n-1) * (if g then p else x) * (if h then r else y)
    Nat.beq d 0 || ((Nat.ble s r || Nat.ble d (t*s)) && Nat.blt l ((s+1)*(l-w)))
  else
    Nat.beq d 0 || Nat.ble s r || Nat.ble d (t*s) || Nat.beq t 0 ||
      !Nat.beq ((a-s)%t) 0

private def boxes (n p r : Nat) : Nat → Nat → Nat → Bool → Bool → Bool
  | 0, _, _, _, _ => false
  | k+1, e, f, g, h =>
    Nat.blt 92 (e+f) || prune n p r (p^(2*e)) (r^(2*f)) g h ||
      if g && (!h || Nat.ble e f) then
        boxes n p r k e f false h && boxes n p r k (e+1) f g h
      else if h then
        boxes n p r k e f g false && boxes n p r k e (f+1) g h
      else false

private def scan (f : Nat → Bool) (step : Nat) : Nat → Nat → Bool
  | 0, i => f i
  | n + 1, i => scan f step n i && scan f step n (Nat.add i (Nat.shiftLeft step n))

private def fac : Nat → Nat
  | 0 => 1
  | n+1 => Nat.mul (n+1) (fac n)

private def small (n : Nat) := fac (min n 80)

private def test (n p hi r : Nat) : Bool :=
  Nat.blt hi (r/2) || !Nat.beq (Nat.gcd r (fac (min n 512))) 1 ||
    boxes n p r 94 1 1 true true

private def row (n m j p : Nat) : Bool :=
  !Nat.beq (Nat.gcd p (small n)) 1 ||
    let v := n * p^2
    let c := (n-1) * (p^2+p+1)
    let lo := max ((c / (v-c) + 1) / 2) ((p+1)/2)
    let hi := n * (p-1) / (p-n)
    scan (test n p hi) (2*m) (((hi-lo) / m).log2 + 1) (2*(lo+j)+1)

private def part (a m j : Nat) : Bool :=
  let n := 2^(a+1)
  scan (row n m j) 2 (a+1) (n+1)

-- An obstruction consists of exactly the residual conditions of the step.
private def Bad (r a b : Nat) : Prop :=
  let d := a-b
  let s := a/d
  let t := a%d
  0 < d ∧ r < s ∧ 0 < t ∧ t*s < d ∧ t ∣ a-s

-- With a positive gap, the quotient a/(a-b) increases with b/a.
private lemma below {a b A B : Nat} (ha : 0 < a) (h : b*A ≤ B*a)
    (hd : 0 < A-B) : 0 < a-b ∧ a*(A-B) ≤ A*(a-b) := by
  have hb : b < a := by
    apply Nat.lt_of_mul_lt_mul_left (a := A)
    have h' := Nat.mul_lt_mul_of_pos_right (Nat.sub_pos_iff_lt.mp hd) ha
    nlinarith
  refine ⟨by omega, ?_⟩
  have h₁ : a*(A-B+B) = a*A := by rw [Nat.sub_add_cancel (by omega : B ≤ A)]
  have h₂ : A*(a-b+b) = A*a := by rw [Nat.sub_add_cancel hb.le]
  nlinarith

-- Bound the quotient between two consecutive integers. The remainder
-- divided by the gap is then monotone as well.
private lemma interval {r a b A B l w : Nat}
    (hbad : Bad r A B) (ha : 0 < a) (hl : b*A ≤ B*a) (hu : B*l ≤ w*A)
    (hs : a/(a-b) ≤ r ∨ a-b ≤ a%(a-b)*(a/(a-b)))
    (hw : l < (a/(a-b)+1)*(l-w)) : False := by
  let s := a/(a-b)
  let d := a-b
  let D := A-B
  obtain ⟨hD, hr, _, ht, _⟩ := hbad
  obtain ⟨hd, hlow⟩ := below ha hl hD
  have hw' : 0 < l-w := by
    by_contra! h
    rw [show l-w = 0 by omega, mul_zero] at hw
    omega
  have hlpos : 0 < l := by omega
  have hu' := (below (show 0 < A by omega) hu hw').2
  have hsle : s ≤ A/D := by
    apply (Nat.le_div_iff_mul_le hD).mpr
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d * (s * D) = (d*s)*D := by ring
      _ ≤ a*D := Nat.mul_le_mul_right _ (Nat.mul_div_le a d)
      _ ≤ A*d := hlow
      _ = d*A := mul_comm _ _
  have hslt : A/D < s+1 := by
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    apply Nat.lt_of_mul_lt_mul_left (a := l)
    calc
      l*A = A*l := mul_comm _ _
      _ < A*((s+1)*(l-w)) := Nat.mul_lt_mul_of_pos_left hw (by omega)
      _ = (s+1)*(A*(l-w)) := by ring
      _ ≤ (s+1)*(l*D) := Nat.mul_le_mul_left _ hu'
      _ = l*((s+1)*D) := by ring
  have eq : A/D = s := by omega
  change r < A/D at hr
  change A%D*(A/D) < D at ht
  rw [eq] at hr ht
  rcases hs with hs | hs
  · exact (not_lt.mpr hs) hr
  have h₁ : a%d + d*s = a := Nat.mod_add_div a d
  have h₂ : A%D + D*s = A := by rw [← eq, Nat.mod_add_div]
  have hrem : a%d*D ≤ A%D*d := by
    change a*D ≤ A*d at hlow
    nlinarith only [hlow, congrArg (· * D) h₁, congrArg (· * d) h₂]
  have hfinal : D*d < D*d := by
    calc
      D*d ≤ D*(a%d*s) := Nat.mul_le_mul_left D hs
      _ = a%d*D*s := by ring
      _ ≤ A%D*d*s := Nat.mul_le_mul_right _ hrem
      _ = A%D*s*d := by ring
      _ < D*d := Nat.mul_lt_mul_of_pos_right ht hd
  exact lt_irrefl _ hfinal

private lemma sig_eq {p : Nat} (hp : p.Prime) (e : Nat) :
    sig p (p^e) = σ 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp, Nat.geomSum_eq hp.two_le, pow_succ', sig]

private lemma sig_identity {p : Nat} (hp : p.Prime) (e : Nat) :
    (p-1)*sig p (p^e) + 1 = p*p^e := by
  rw [sig_eq hp]
  have he := OMA.R_OeisA215926_conjecture_1_R1_H2_R1.sigma_prime_pow_mul p e hp
  rw [pow_succ'] at he
  have he' : ((p : ℤ)-1)*(σ 1 (p^e) : ℤ) + 1 = (p : ℤ)*(p : ℤ)^e := by linarith
  have := hp.two_le
  zify [show 1 ≤ p by omega]
  exact he'

private lemma sig_mono {p i j : Nat} (hp : p.Prime) (hij : i ≤ j) :
    sig p (p^i)*p^j ≤ sig p (p^j)*p^i := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 from Nat.sub_pos_of_lt hp.one_lt)
  have he := congrArg (· * p^j) (sig_identity hp i)
  have hf := congrArg (· * p^i) (sig_identity hp j)
  have hpow : p^i ≤ p^j := Nat.pow_le_pow_right hp.pos hij
  nlinarith only [he, hf, hpow]

private lemma sig_upper {p i j : Nat} {g : Bool}
    (hp : p.Prime) (hg : g = false → i = j) :
    sig p (p^j) * (if g then p-1 else p^i) ≤ (if g then p else sig p (p^i)) * p^j := by
  cases g
  · rw [hg rfl]
    exact le_rfl
  · simpa only [if_true, mul_comm (sig p (p^j))] using
      (show (p-1)*sig p (p^j) ≤ p*p^j by have := sig_identity hp j; omega)

private lemma product_bound {x X y Y u U v V : Nat} (n : Nat)
    (hp : x*U ≤ X*u) (hr : y*V ≤ Y*v) :
    (n-1)*x*y * (n*U*V) ≤ (n-1)*X*Y * (n*u*v) := by
  calc
    _ = (n-1)*n * (x*U * (y*V)) := by ring
    _ ≤ (n-1)*n * (X*u * (Y*v)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hr)
    _ = _ := by ring

private lemma exact_case {r a b : Nat} (h : Bad r a b) :
    let d := a-b
    let s := a/d
    let t := a%d
    (Nat.beq d 0 || Nat.ble s r || Nat.ble d (t*s) || Nat.beq t 0 ||
      !Nat.beq ((a-s)%t) 0) ≠ true := by
  intro d s t
  change 0 < d ∧ r < s ∧ 0 < t ∧ t*s < d ∧ t ∣ a-s at h
  obtain ⟨hd, hr, ht, hsmall, hdiv⟩ := h
  rw [Nat.mod_eq_zero_of_dvd hdiv]
  simp [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, hd.ne', ht.ne', not_le.mpr hr, not_le.mpr hsmall]

private def obstruction (n p r E F : Nat) : Prop :=
  Bad r (n*p^(2*E)*r^(2*F)) ((n-1)*sig p (p^(2*E))*sig r (r^(2*F)))

private lemma prune_sound {n p r E F e f : Nat} {g h : Bool}
    (hn : 0 < n) (hp : p.Prime) (hr : r.Prime) (bad : obstruction n p r E F)
    (he : e ≤ E) (hf : f ≤ F) (hg : g = false → e = E) (hh : h = false → f = F)
    (check : prune n p r (p^(2*e)) (r^(2*f)) g h = true) : False := by
  by_cases flag : (g || h) = true
  · have hl := product_bound n (sig_mono hp (Nat.mul_le_mul_left 2 he))
      (sig_mono hr (Nat.mul_le_mul_left 2 hf))
    have hu := product_bound n
      (sig_upper (i := 2*e) (j := 2*E) (g := g) hp (fun h => by rw [hg h]))
      (sig_upper (i := 2*f) (j := 2*F) (g := h) hr (fun h => by rw [hh h]))
    have ha : 0 < n*p^(2*e)*r^(2*f) := by have := hp.pos; have := hr.pos; positivity
    simp only [prune, flag, if_true, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq,
      Nat.ble_eq, Nat.blt_eq] at check
    rcases check with hz | ⟨hs, hw⟩
    · exact (below ha hl bad.1).1.ne' hz
    · exact interval bad ha hl hu hs hw
  · have hg' : g = false := by cases g <;> simp_all
    have hh' : h = false := by cases h <;> simp_all
    simp only [prune, if_neg flag, hg hg', hh hh'] at check
    exact exact_case bad check

-- The flags specify which exponents can still grow. When a box is not
-- excluded, split one exponent into its lower endpoint and its remaining tail.
private lemma boxes_sound {n p r E F : Nat}
    (hn : 0 < n) (hp : p.Prime) (hr : r.Prime)
    (bad : obstruction n p r E F) (hEF : E+F ≤ 92)
    {k e f : Nat} {g h : Bool} (he : e ≤ E) (hf : f ≤ F)
    (hg : g = false → e = E) (hh : h = false → f = F)
    (check : boxes n p r k e f g h = true) : False := by
  induction k generalizing e f g h with
  | zero => simp [boxes] at check
  | succ k ih =>
    rw [boxes, Bool.or_eq_true, Bool.or_eq_true, Nat.blt_eq] at check
    rcases check with (hsmall | hprune) | rest
    · omega
    · exact prune_sound hn hp hr bad he hf hg hh hprune
    split at rest
    · rename_i hsplit
      rw [Bool.and_eq_true] at rest
      by_cases h0 : e = E
      · exact ih he hf (fun _ => h0) hh rest.1
      · exact ih (by omega : e+1 ≤ E) hf (fun h => (h0 (hg h)).elim) hh rest.2
    · split at rest
      · rw [Bool.and_eq_true] at rest
        by_cases h0 : f = F
        · exact ih he hf hg (fun _ => h0) rest.1
        · exact ih he (by omega : f+1 ≤ F) hg (fun h => (h0 (hh h)).elim) rest.2
      · contradiction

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
    (hp : p.Prime) (hnp : n < p) (hr : Odd r) (hrp : r.Prime) (hpr : p < r)
    (hlo : (((n-1)*(p^2+p+1)) / (n*p^2 - (n-1)*(p^2+p+1)) + 1)/2 ≤ r/2)
    (hhi : r/2 ≤ n*(p-1)/(p-n)) (h : ∀ j < m, row n m j p = true) :
    boxes n p r 94 1 1 true true = true := by
  let v := n*p^2
  let c := (n-1)*(p^2+p+1)
  let lo := max ((c/(v-c)+1)/2) ((p+1)/2)
  let hi := n*(p-1)/(p-n)
  have hlo : lo ≤ r/2 := max_le hlo (Nat.div_le_div_right hpr)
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
  have run := scan_sound hj hx
  have he : j + m*((r/2-lo)/m) = r/2-lo := Nat.mod_add_div _ _
  have hid : 2*(lo+j)+1 + 2*m*((r/2-lo)/m) = r := by
    rw [Nat.mul_assoc 2 m]
    obtain ⟨b, hb⟩ := hr
    omega
  change test n p hi (2*(lo+j)+1 + 2*m*((r/2-lo)/m)) = true at run
  rw [hid] at run
  have hg' : Nat.gcd r (fac (min n 512)) = 1 := by
    rw [fac_eq]
    exact hrp.coprime_iff_not_dvd.mpr (fun bad =>
      (not_le.mpr (hnp.trans hpr)) ((hrp.dvd_factorial.mp bad).trans (min_le_left _ _)))
  simpa only [test, hg', Nat.beq_refl, Bool.not_true, Bool.or_eq_true, Nat.blt_eq,
    not_lt.mpr hhi, Bool.false_eq_true, or_self, false_or] using run

private lemma run_sound {a m p r : Nat} (hm : 0 < m)
    (h : ∀ j < m, part a m j = true)
    (hp : p.Prime) (hr : r.Prime) (hpr : p < r) :
    let n := 2^(a+1)
    let v := n * p^2
    let c := (n-1) * (p^2+p+1)
    n < p → p < 3*n → p*r + 2*n < n*r + 2*n*p →
    0 < v*r^2 - c*(r^2+r+1) → boxes n p r 94 1 1 true true = true := by
  intro n v c hnp hp3 hbound hgap
  obtain ⟨b, hb⟩ : 2 ∣ n := dvd_pow_self 2 (Nat.succ_ne_zero a)
  have hn : 2 ≤ n := Nat.le_self_pow (by omega) 2
  have hodd := hr.odd_of_ne_two (by omega)
  apply row_sound hm hp hnp hodd hr hpr (lower_bound hr.pos (Nat.sub_pos_iff_lt.mp hgap))
    (upper_bound hnp hbound)
  intro j hj
  obtain ⟨d, hd⟩ := hp.odd_of_ne_two (by omega)
  have hi : (p-(n+1))/2 < 2^(a+1) := by change _ < n; omega
  have test := scan_sound (f := row n m j) (step := 2) (i := n+1) (h j hj) hi
  rwa [show n+1+2*((p-(n+1))/2) = p by omega] at test


private lemma initial_gap {n p r E F : Nat} (hn : 0 < n) (hp : p.Prime) (hr : r.Prime)
    (he : 1 ≤ E) (hf : 1 ≤ F) (bad : obstruction n p r E F) :
    0 < n*p^2*r^2 - (n-1)*(p^2+p+1)*(r^2+r+1) := by
  have hl := product_bound n (sig_mono hp (show 2 ≤ 2*E by omega))
    (sig_mono hr (show 2 ≤ 2*F by omega))
  rw [sig_eq hp 2, sig_eq hr 2, OMA.R_OeisA215926_conjecture_1_R1_H2_R1.sigma_sq hp,
    OMA.R_OeisA215926_conjecture_1_R1_H2_R1.sigma_sq hr] at hl
  have ha : 0 < n*p^2*r^2 := Nat.mul_pos (Nat.mul_pos hn (pow_pos hp.pos _)) (pow_pos hr.pos _)
  exact (below ha hl bad.1).1

-- The largest level is divided into eight independent blocks. This keeps
-- each individual kernel check small without requiring an external oracle.

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem cert1 : ∀ j : ℕ, j < 1 → part 1 1 j = true := by
  intro j hj
  interval_cases j
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem cert2 : ∀ j : ℕ, j < 1 → part 2 1 j = true := by
  intro j hj
  interval_cases j
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem cert3 : ∀ j : ℕ, j < 1 → part 3 1 j = true := by
  intro j hj
  interval_cases j
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem cert4 : ∀ j : ℕ, j < 1 → part 4 1 j = true := by
  intro j hj
  interval_cases j
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem cert5 : ∀ j : ℕ, j < 1 → part 5 1 j = true := by
  intro j hj
  interval_cases j
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem cert6 : ∀ j : ℕ, j < 1 → part 6 1 j = true := by
  intro j hj
  interval_cases j
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem cert7 : ∀ j : ℕ, j < 4 → part 7 4 j = true := by
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem cert8 : ∀ j : ℕ, j < 8 → part 8 8 j = true := by
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem cert9 : ∀ j : ℕ, j < 32 → part 9 32 j = true := by
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem block0 : ∀ j : ℕ, 0 ≤ j → j < 16 → part 10 128 j = true := by
  intro j hlo hhi
  interval_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem block1 : ∀ j : ℕ, 16 ≤ j → j < 32 → part 10 128 j = true := by
  intro j hlo hhi
  interval_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem block2 : ∀ j : ℕ, 32 ≤ j → j < 48 → part 10 128 j = true := by
  intro j hlo hhi
  interval_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem block3 : ∀ j : ℕ, 48 ≤ j → j < 64 → part 10 128 j = true := by
  intro j hlo hhi
  interval_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem block4 : ∀ j : ℕ, 64 ≤ j → j < 80 → part 10 128 j = true := by
  intro j hlo hhi
  interval_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem block5 : ∀ j : ℕ, 80 ≤ j → j < 96 → part 10 128 j = true := by
  intro j hlo hhi
  interval_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem block6 : ∀ j : ℕ, 96 ≤ j → j < 112 → part 10 128 j = true := by
  intro j hlo hhi
  interval_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private theorem block7 : ∀ j : ℕ, 112 ≤ j → j < 128 → part 10 128 j = true := by
  intro j hlo hhi
  interval_cases j <;> decide +kernel

private theorem cert10 : ∀ j : ℕ, j < 128 → part 10 128 j = true := by
  intro j hj
  by_cases h0 : j < 16
  · exact block0 j (by omega) h0
  by_cases h1 : j < 32
  · exact block1 j (by omega) h1
  by_cases h2 : j < 48
  · exact block2 j (by omega) h2
  by_cases h3 : j < 64
  · exact block3 j (by omega) h3
  by_cases h4 : j < 80
  · exact block4 j (by omega) h4
  by_cases h5 : j < 96
  · exact block5 j (by omega) h5
  by_cases h6 : j < 112
  · exact block6 j (by omega) h6
  exact block7 j (by omega) hj

end ExponentBoxes

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H1_R2.H2 := by
  intro a p r e f ha ha' hp hr hpr he hf _ hEF n A B Δ s D hnp hp3 hbound hgap hs ht hsmall hdvd
  have hc : ∃ m : ℕ, 0 < m ∧ ∀ j < m, ExponentBoxes.part a m j = true := by
    interval_cases a
    · exact ⟨_, by exact Nat.zero_lt_succ _, ExponentBoxes.cert1⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ExponentBoxes.cert2⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ExponentBoxes.cert3⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ExponentBoxes.cert4⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ExponentBoxes.cert5⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ExponentBoxes.cert6⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ExponentBoxes.cert7⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ExponentBoxes.cert8⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ExponentBoxes.cert9⟩
    · exact ⟨_, by exact Nat.zero_lt_succ _, ExponentBoxes.cert10⟩
  obtain ⟨m, hm, hall⟩ := hc
  have hn : 0 < n := Nat.two_pow_pos _
  have bad : ExponentBoxes.obstruction n p r e f := by
    unfold ExponentBoxes.obstruction
    rw [ExponentBoxes.sig_eq hp, ExponentBoxes.sig_eq hr, mul_assoc n, mul_assoc (n-1)]
    change 0 < Δ ∧ r < s ∧ 0 < A%Δ ∧ A%Δ*s < Δ ∧ A%Δ ∣ A-s
    have hm' : A%Δ = D := by rw [Nat.mod_eq_sub_mul_div, mul_comm Δ]
    rw [hm']
    exact ⟨hgap, hs, ht, hsmall, hdvd⟩
  have hbase := ExponentBoxes.initial_gap hn hp hr he hf bad
  have htest := ExponentBoxes.run_sound hm hall hp hr hpr hnp hp3 hbound hbase
  exact ExponentBoxes.boxes_sound hn hp hr bad hEF he hf (by simp) (by simp) htest

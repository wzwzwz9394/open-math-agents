import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1

-- Reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1 of step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

open Finset Real Chebyshev

/- Separate the numerical and analytic inputs for the lower theta bound.
The finite sieve at the square roots, higher prime powers, interpolation
and the passage from integrated to pointwise error are proved below.

The table before Corollary 9.1 in Broadbent, Kadiri, Lumley, Ng and
Wilk (arXiv:2002.11068) gives the Büthe estimate needed at the grid
points. Table 8, starting at b = 30, 50 and 100 respectively, gives
room in each of the three constant-error bands. For the tail, the
first integral of psi permits an absolutely convergent zero sum.
The cutoff is deliberately large so that a weak log-power remainder
suffices. The three inputs remain to be formalized. -/

/-- A bounded grid of 38,000,001 evaluations including both endpoints. -/
def H1 : Prop := ∀ n : ℕ, 1500000000000 ≤ n → n ≤ 32000000000000 →
    (if n < 2000000000000 then 40000 else if n < 5000000000000 then 250000 else 2000000) ∣ n →
    (n : ℝ) - psi n ≤ 0.86 * √(n:ℝ)

/-- Constant relative errors on three bounded bands. -/
def H2 : Prop := ∀ n : ℕ, 32000000000000 < n → log n ≤ 16384 →
    (n : ℝ) - psi n ≤
      (if log n ≤ 50 then 0.00000030 else if log n ≤ 100 then 0.00000009
       else 0.000000000003) * n

/-- A first integral estimate in the asymptotic range. -/
def H3 : Prop := ∀ x : ℝ, 0 < x → 8192 ≤ log x →
    |(∫ t in (0:ℝ)..x, psi t) - x^2/2| * (log x)^6 ≤ x^2

/-- A linear function stays below this exponential past b, by the
tangent inequality for exp at b. -/
lemma line {a b c t : ℝ} (hb : 0 < b) (ht : b ≤ t) (m : 1 ≤ a*b) (s : b ≤ c * exp (a*b)) :
    t ≤ c * exp (a*t) := by
  have ha : 0 ≤ a := by nlinarith
  have w : 0 ≤ a*(t-b) := mul_nonneg ha (by linarith)
  have e := Real.add_one_le_exp (a*(t-b))
  have y : t ≤ b*(a*(t-b)+1) := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr m)]
  calc
    _ ≤ b * (a*(t-b)+1) := y
    _ ≤ c * exp (a*b) * exp (a*(t-b)) :=
      mul_le_mul s e (by linarith) (by linarith)
    _ = _ := by rw [mul_assoc, ← Real.exp_add];ring_nf

lemma epow (k : ℕ) : (2.718:ℝ)^k ≤ exp k ∧ exp k ≤ (2.72:ℝ)^k := by
  rw [show (k:ℝ) = (k:ℝ)*1 by ring, Real.exp_nat_mul]
  exact ⟨pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k,
    pow_le_pow_left₀ (le_of_lt (exp_pos _)) (by linarith [Real.exp_one_lt_d9]) k⟩

lemma lowerLog {x : ℝ} (hx : 1500000000000 ≤ x) : 28 ≤ log x := by
  apply (Real.le_log_iff_exp_le (by linarith : 0 < x)).mpr
  have u := (epow 28).2
  norm_num at u
  linarith

lemma logScale {x b c : ℝ} (hx : 0 < x) (hb : 4 ≤ b) (ht : b ≤ log x)
    (s : b ≤ c * exp (1/4*b)) :
    (log x)^2 ≤ c^2 * √x := by
  have v := line (by linarith : 0 < b) ht (by linarith : 1 ≤ (1/4:ℝ)*b) s
  have t := pow_le_pow_left₀ (by linarith : 0 ≤ log x) v 2
  rw [mul_pow, sq (exp _), ← Real.exp_add, show (1:ℝ)/4*log x + 1/4*log x =
    log x * (1/2) by ring, ← Real.rpow_def_of_pos hx, ← Real.sqrt_eq_rpow] at t
  exact t

lemma largeLog {x : ℝ} (hx : 32000000000000 ≤ x) : (log x)^2 ≤ 0.014^2*√x := by
  have ht : 31 ≤ log x := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < x)).mpr
    have u := (epow 31).2
    norm_num at u
    linarith
  refine logScale (by linarith) (by norm_num : (4:ℝ) ≤ 31) ht ?_
  have h := (epow 7).1
  have d := Real.add_one_le_exp (3/32)
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/32+1) d 8
  have q := mul_le_mul h e (by positivity) (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_add] at q
  norm_num at q ⊢
  linarith

lemma splitRoot {x a c : ℝ} (hx : 0 < x)
    (h : 1 ≤ c * exp ((1/2-a)*log x)) : x ^ a ≤ c * √x := by
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hx]
  have y := mul_le_mul_of_nonneg_right h (exp_pos (log x*a)).le
  rw [one_mul,mul_assoc,← Real.exp_add,show (1/2-a)*log x + log x*a = log x*(1/2) by ring] at y
  exact y

lemma cube {x : ℝ} (hx : 1500000000000 ≤ x) : x ^ ((1:ℝ)/3) ≤ 0.01 * √x := by
  apply splitRoot (by linarith)
  have v := Real.add_one_le_exp (1/6)
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/6 + 1) v 4
  have h := mul_le_mul (epow 4).1 b (by positivity) (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_add] at h
  have e : exp ((4:ℕ) + (4:ℕ)*(1/6:ℝ)) ≤ exp ((1/2-1/3)*log x) := by
    apply Real.exp_le_exp.mpr
    push_cast
    linarith [lowerLog hx]
  have u := h.trans e
  norm_num at u
  linarith

lemma fourth {x : ℝ} (hx : 1500000000000 ≤ x) : x ^ ((1:ℝ)/4) ≤ 0.001 * √x := by
  apply splitRoot (by linarith)
  have h := (epow 7).1
  norm_num at h
  have : exp 7 ≤ exp ((1/2-1/4)*log x) := Real.exp_le_exp.mpr (by linarith [lowerLog hx])
  linarith

lemma tail {x : ℝ} (hx : 1500000000000 ≤ x) :
    log x * x ^ ((1:ℝ)/5) ≤ 0.007 * √x := by
  have p : 0 < x := by linarith
  have b : (28:ℝ) ≤ 0.007 * exp ((3/10)*28) := by
    have h := mul_le_mul (epow 8).1 (Real.add_one_le_exp (2/5)) (by positivity) (by positivity)
    rw [← Real.exp_add] at h
    norm_num at h ⊢
    linarith
  have v := line (by norm_num) (lowerLog hx) (by norm_num) b
  have z := mul_le_mul_of_nonneg_right v (exp_pos (log x*(1/5))).le
  rw [mul_assoc 0.007, ← Real.exp_add,show (3/10)*log x + log x*(1/5) = log x*(1/2) by ring] at z
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos p,Real.rpow_def_of_pos p]
  exact z

lemma four : log 4 ≤ 1.39 ∧ log 4 ≤ 2*log 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  push_cast
  exact ⟨by linarith [Real.log_two_lt_d9],le_rfl⟩

/-- A geometric sum marks exactly the multiples of p below p*n.
Only the forward implication is needed for the sieve. -/
lemma pattern {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (2^(p*(n+1))-1)/(2^p-1) = 2^p*((2^(p*n)-1)/(2^p-1))+1 := by
  have two : 2 ≤ 2^p := Nat.succ_le_of_lt (one_lt_pow₀ (by decide) hp.ne')
  rw [pow_mul, pow_mul, ← Nat.geomSum_eq two, ← Nat.geomSum_eq two,
    sum_range_succ', mul_sum]
  simp [pow_succ']

lemma mark {p : ℕ} (hp : 0 < p) (n j : ℕ)
    (h : ((2^(p*n)-1)/(2^p-1)).testBit j = true) : p ∣ j := by
  induction n generalizing j with
  | zero => simp at h
  | succ n ih =>
    let z := (2^(p*n)-1)/(2^p-1)
    have two : 1 < 2^p := one_lt_pow₀ (by decide) hp.ne'
    rw [pattern hp] at h
    by_cases l : j < p
    · have t := Nat.testBit_mod_two_pow (2^p*z+1) p j
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt two,decide_eq_true l,h] at t
      have e : (2^0:ℕ).testBit j = true := by simpa using t
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at e
      exact e ▸ dvd_zero p
    · have d : ((2^p*z+1)/2^p).testBit (j-p) = true := by
        rw [Nat.testBit_div_two_pow,Nat.sub_add_cancel (by omega)]
        exact h
      rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt two,add_zero] at d
      have s := dvd_add (ih _ d) (dvd_refl p)
      rwa [Nat.sub_add_cancel (by omega)] at s

lemma maskDiv (x y k : ℕ) :
    (x &&& y) / 2^k = (x / 2^k) &&& (y / 2^k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_div_two_pow,Nat.testBit_and]

lemma maskMod (x y k : ℕ) :
    (x &&& y) % 2^k = (x % 2^k) &&& (y % 2^k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and]
  cases decide (i < k) <;> simp

lemma stripeStep (z n : ℕ) :
    (z &&& ((2^(16*(n+1))-1)/(2^16-1))) =
      2^16 * ((z/2^16) &&& ((2^(16*n)-1)/(2^16-1))) + z%2 := by
  rw [pattern (show 0 < 16 by decide)]
  let w := (2^(16*n)-1)/(2^16-1)
  have h := Nat.div_add_mod (z &&& (2^16*w+1)) (2^16)
  have aux : (z%2^16 &&& 1) = z%2 := by
    have a := Nat.and_two_pow_sub_one_eq_mod (z%2^16) 1
    exact a.trans (Nat.mod_mod_of_dvd z (by decide : 2^1 ∣ 2^16))
  rw [maskDiv,maskMod,Nat.mul_add_mod,Nat.mod_eq_of_lt (by decide : 1 < 2^16),
    Nat.mul_add_div (by decide),Nat.div_eq_of_lt (by decide : 1 < 2^16),add_zero,aux] at h
  exact h.symm

/-- Reduction modulo 2^16-1 counts one bit every 16 places.
There are too few such places for the counter to wrap. -/
lemma stripe (n : ℕ) (h : n ≤ 256) (z : ℕ) :
    (z &&& ((2^(16*n)-1)/(2^16-1))) % 65535 =
      ∑ i ∈ range n, (z >>> (16*i)) % 2 := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [stripeStep,sum_range_succ']
    have move (i : ℕ) : z >>> (16*(i+1)) = (z/2^16) >>> (16*i) := by
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
        ← pow_add,show 16*(i+1)=16+16*i by ring]
    simp_rw [move]
    let k := ((z/2^16) &&& ((2^(16*n)-1)/(2^16-1)))
    have e : k%65535 = ∑ i ∈ range n, ((z/2^16) >>> (16*i)) % 2 := ih (by omega) _
    have b : k%65535 ≤ n := by
      rw [e]
      calc
        _ ≤ ∑ _i ∈ range n, 1 := sum_le_sum (fun _ _ => by omega)
        _ = _ := by simp
    rw [← e]
    change (65536*k+z%2)%65535 = k%65535+z%2
    omega

lemma rows (f : ℕ → ℕ) (d n : ℕ) :
    ∑ i ∈ range (d*n), f i =
      ∑ j ∈ range d, ∑ i ∈ range n, f (j+d*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ _ n]
    rw [sum_add_distrib]
    apply congrArg (_ + ·)
    exact sum_congr rfl (fun i _ => congrArg f (Nat.add_comm (d*n) i))

lemma weightAux (z n : ℕ) (hn : n ≤ 256) :
    ((List.range 16).map fun i => ((z >>> i) &&& ((2^(16*n)-1)/(2^16-1))) % 65535).sum =
      ∑ i ∈ range (16*n), (z >>> i) % 2 := by
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    rows]
  apply sum_congr rfl
  intro i mi
  refine (stripe n hn (z >>> i)).trans ?_
  apply sum_congr rfl
  intro j _
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, pow_add]

lemma weight (z : ℕ) :
    ((List.range 16).map fun i => ((z >>> i) &&& ((2^4096-1)/65535)) % 65535).sum =
      ∑ i ∈ range 4096, (z >>> i) % 2 := by
  have u := weightAux z 256 le_rfl
  rw [show (16:ℕ)*256=4096 by decide, show (2:ℕ)^16-1=65535 by decide] at u
  exact u

lemma unmarked {p : ℕ} (hp : p.Prime) (lo : 4096 ≤ p)
    (ds : List ℕ) (good : ∀ d ∈ ds, 2 ≤ d ∧ d < 4096) :
    let muls (d : ℕ) := (2^(d*(5701632/d+1))-1)/(2^d-1)
    ∀ z : ℕ, z.testBit p = false →
    (ds.foldl (fun t d => t ||| muls d) z).testBit p = false := by
  intro muls
  induction ds with
  | nil => exact fun _ h => h
  | cons d ds ih =>
    intro z hz
    obtain ⟨l,r⟩ := good d (List.mem_cons_self ..)
    have e : (muls d).testBit p = false := by
      by_contra! h
      have div := mark (by omega : 0 < d) (5701632/d+1) p (Bool.eq_true_of_not_eq_false h)
      have := (Nat.dvd_prime hp).mp div
      omega
    rw [List.foldl_cons]
    apply ih (fun t ht => good t (List.mem_cons_of_mem _ ht))
    rw [Nat.testBit_or,hz,e]
    rfl

lemma price (b k : ℕ) (hb : 0 < b) :
    1000000 * log (b:ℝ) ≤
      ((k*693148 + (b*1000000+2^k-1)/2^k - 1000000 : ℕ) : ℝ) := by
  let q := (b*1000000 + 2^k - 1) / 2^k
  let c := k*693148 + q - 1000000
  have dp : 0 < 2^k := by positivity
  have qh : b*1000000 ≤ q*2^k := by
    have y : b*1000000+2^k-1 < (q+1)*2^k :=
      (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self q)
    rw [add_mul,one_mul] at y
    omega
  have rq : (b:ℝ)*1000000 ≤ (q:ℝ)*2^k := by exact_mod_cast qh
  have rc : (k:ℝ)*693148 + q ≤ (c:ℝ)+1000000 := by
    have aux (x n : ℕ) : x ≤ x-n+n := by omega
    have e : k*693148 + q ≤ c + 1000000 := aux _ _
    exact_mod_cast e
  have ln := Real.log_le_sub_one_of_pos (show (0:ℝ) < (b:ℝ) / 2^k by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at ln
  have ratio : (b:ℝ) / 2^k ≤ q/1000000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact rq
  have kl := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) k)
  change 1000000 * log (b:ℝ) ≤ (c:ℝ)
  linarith [Nat.cast_nonneg (α:=ℝ) k]

lemma thetaBefore (b : ℕ) :
    (∑ j ∈ range b, if j.Prime then log j else 0) = theta ((b-1:ℕ):ℝ) := by
  rw [← sum_filter, theta, Nat.floor_natCast]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter,mem_range,mem_Ioc]
  by_cases h : Nat.Prime p
  · have := h.two_le
    exact and_congr_left (fun _ => by omega)
  · simp [h]

lemma incr (tab a r : ℕ) (ha : 4096 ≤ a)
    (rate : 1000000 * log (↑(a+4096:ℕ)) ≤ (r:ℝ))
    (survive : ∀ p : ℕ, p.Prime → a ≤ p → p < a+4096 → tab.testBit p = true) :
    let z := (tab >>> a) % 2^4096
    let count := ((List.range 16).map fun i => ((z >>> i) &&& ((2^4096-1)/65535)) % 65535).sum
    1000000 * theta ((a+4096-1:ℕ):ℝ) ≤ 1000000 * theta ((a-1:ℕ):ℝ) + ((count*r:ℕ):ℝ) := by
  intro z count
  have ew : count = ∑ i ∈ range 4096, (z >>> i) % 2 := weight z
  rw [← thetaBefore,← thetaBefore,sum_range_add, mul_add,ew,Nat.cast_mul,Nat.cast_sum,sum_mul]
  apply add_le_add (le_refl _)
  rw [mul_sum]
  apply sum_le_sum
  intro i mi
  by_cases h : Nat.Prime (a+i)
  · have il := mem_range.mp mi
    have p := survive _ h (by omega) (by omega)
    have e : (z >>> i)%2=1 := by
      rw [Nat.shiftRight_eq_div_pow]
      apply of_decide_eq_true
      rw [← Nat.testBit_eq_decide_div_mod_eq]
      unfold z
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, p, decide_eq_true il];rfl
    rw [if_pos h,e,Nat.cast_one,one_mul]
    have c : (0:ℝ) < ↑(a+i:ℕ) := by exact_mod_cast (show 0<a+i by omega)
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log c
      (by exact_mod_cast (show a+i ≤ a+4096 by omega))) (by norm_num)).trans rate
  · rw [if_neg h,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The sieve only removes multiples of small divisors. Any composites
it leaves behind can only increase the upper estimate. -/
lemma safe (ds : List ℕ) (good : ∀ d ∈ ds, 2 ≤ d ∧ d < 4096) :
  let muls (p : ℕ) := (2^(p*(5701632/p+1))-1)/(2^p-1)
  let tab := (2^5701632-1) ^^^ ds.foldl (fun t p => t ||| muls p) 0
  let count (a : ℕ) :=
    let z := (tab >>> a) % 2^4096
    ((List.range 16).map fun i => ((z >>> i) &&& ((2^4096-1)/65535)) % 65535).sum
  let cost (b : ℕ) :=
    let l := b.log2
    let k := if b*1000000 > 1386296 * 2^l then l+1 else l
    k*693148 + (b*1000000+2^k-1)/2^k - 1000000
  ∀ a : ℕ, 4096 ≤ a → a + 4096 ≤ 5701632 →
    1000000 * theta ((a+4096-1:ℕ):ℝ) ≤ 1000000 * theta ((a-1:ℕ):ℝ) +
      ((count a * cost (a+4096) : ℕ) : ℝ) := by
  intro muls tab count cost a ha am
  have survive (p : ℕ) (hp : p.Prime) (l : a ≤ p) (r : p < a+4096) :
      tab.testBit p = true := by
    have h := unmarked hp (ha.trans l) ds good 0 (by simp)
    unfold tab
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : p < 5701632)]
    change (true ^^ (ds.foldl (fun t p => t ||| muls p) 0).testBit p) = true
    rw [show (ds.foldl (fun t p => t ||| muls p) 0).testBit p = false from h]
    rfl
  apply incr tab a (cost (a+4096)) ha _ survive
  unfold cost
  exact price (a+4096) _ (by omega)

lemma sweep (cnt cost : ℕ → ℕ)
    (h : ∀ a : ℕ, 4096 ≤ a → a+4096 ≤ 5701632 →
      1000000 * theta ((a+4096-1:ℕ):ℝ) ≤ 1000000 * theta ((a-1:ℕ):ℝ) +
        ((cnt a * cost (a+4096) : ℕ) : ℝ)) :
  let adv (s : ℕ × ℕ) :=
    let a := s.1
    let y := s.2 + cnt a * cost (a+4096)
    if y ≤ 1010000 * max a 1200000 then (a+4096,y) else s
  ∀ (n : ℕ), n ≤ 1391 →
    let s := adv^[n] (4096,4096*1390000)
    4096 ≤ s.1 ∧ s.1 ≤ 4096*(n+1) ∧ 1000000 * theta ((s.1-1:ℕ):ℝ) ≤ s.2 ∧
    (∀ t : ℝ, 1200000 ≤ t → t < s.1 → theta t ≤ 1.01*t) := by
  intro adv n
  induction n with
  | zero =>
    intro hn
    simp only [Function.iterate_zero_apply]
    refine ⟨le_rfl,by norm_num,?_,?_⟩
    · have w := (theta_le_log4_mul_x (x:=((4096-1:ℕ):ℝ)) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right four.1 (Nat.cast_nonneg _))
      norm_num at w ⊢
      linarith
    · intro t l u
      norm_num at u
      linarith
  | succ n ih =>
    intro hn
    let s := adv^[n] (4096,4096*1390000)
    let a := s.1
    let y := s.2 + cnt a * cost (a+4096)
    obtain ⟨lo,hi,prev,done⟩ := ih (by omega)
    change 4096 ≤ a at lo
    change a ≤ 4096*(n+1) at hi
    rw [Function.iterate_succ_apply']
    by_cases next : y ≤ 1010000 * max a 1200000
    · have step : adv s = (a+4096,y) := if_pos next
      rw [step]
      have stepBound : 1000000 * theta ((a+4096-1:ℕ):ℝ) ≤ y := by
        unfold y
        rw [Nat.cast_add]
        exact (h a lo (by omega)).trans (add_le_add prev le_rfl)
      refine ⟨show 4096 ≤ a+4096 by omega,show a+4096 ≤ 4096*(n+1+1) by omega,stepBound,?_⟩
      intro t tl tu
      by_cases early : t < a
      · exact done t tl early
      have i : ⌊t⌋₊ < a+4096 := (Nat.floor_lt (by linarith : 0 ≤ t)).mpr tu
      have j : theta t ≤ theta ((a+4096-1:ℕ):ℝ) := by
        rw [theta_eq_theta_coe_floor t]
        exact theta_mono (by exact_mod_cast (show ⌊t⌋₊ ≤ a+4096-1 by omega))
      have k : (y:ℝ) ≤ 1010000 * ↑(max a 1200000 : ℕ) := by exact_mod_cast next
      have m : (↑(max a 1200000 : ℕ):ℝ) ≤ t := by
        rw [Nat.cast_max,Nat.cast_ofNat]
        exact max_le (le_of_not_gt early) tl
      linarith
    · have step : adv s = s := if_neg next
      rw [step]
      exact ⟨lo,show a ≤ 4096*(n+1+1) by omega,prev,done⟩

/- Finite estimate needed at the square roots. The costs are rounded
up in millionths using log u ≤ u - 1 after scaling by a power of two.
The sieve modulus list only needs to consist of integers in [2,4096). -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem squareEstimate : ∀ t : ℝ, 1200000 ≤ t → t ≤ 5700000 → theta t ≤ 1.01*t := by
  let ds : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099]
  let muls (p : ℕ) := (2^(p*(5701632/p+1))-1)/(2^p-1)
  let tab := (2^5701632-1) ^^^ ds.foldl (fun t p => t ||| muls p) 0
  let count (a : ℕ) :=
    let z := (tab >>> a) % 2^4096
    ((List.range 16).map fun i => ((z >>> i) &&& ((2^4096-1)/65535)) % 65535).sum
  let cost (b : ℕ) :=
    let l := b.log2
    let k := if b*1000000 > 1386296 * 2^l then l+1 else l
    k*693148 + (b*1000000+2^k-1)/2^k - 1000000
  let adv (s : ℕ × ℕ) :=
    let a := s.1
    let y := s.2 + count a * cost (a+4096)
    if y ≤ 1010000 * max a 1200000 then (a+4096,y) else s
  have good : ∀ p ∈ ds, 2 ≤ p ∧ p < 4096 := by
    exact (List.all_iff_forall_prop (l:=ds) (p:=fun p : ℕ => 2 ≤ p ∧ p < 4096)).mp (by decide +kernel)
  have run : 5701631 < (adv^[1391] (4096,4096*1390000)).1 := by
    decide +kernel
  intro t ht tu
  have result := sweep count cost (safe ds good) 1391 le_rfl
  refine result.2.2.2 t ht ?_
  have e : (5700000:ℝ) < ((adv^[1391] (4096,4096*1390000)).1:ℝ) := by
    exact_mod_cast ((by decide : 5700000 ≤ 5701631).trans_lt run)
  exact tu.trans_lt e

/-- All powers above the squares cost at most 0.03 √x in total. -/
theorem rest {x : ℝ} (hx : 1500000000000 ≤ x) :
    psi x ≤ theta x + theta (√x) + 0.03*√x := by
  let m := ⌊log x / log 2⌋₊
  let f (k : ℕ) := theta (x ^ ((1:ℝ)/(k:ℝ)))
  have px : 0 < x := by linarith
  have ux : 1 ≤ x := by linarith
  have p2 : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have p4 : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
  have ui : (m:ℝ) ≤ log x/log 2 := Nat.floor_le (div_nonneg (Real.log_nonneg ux) p2.le)
  have sum5 : ∑ n ∈ Icc 5 m, f n ≤ 0.014 * √x := by
    have e5 : (↑(Icc 5 m).card:ℝ) * log 4 ≤ 2 * log x := by
      have z : (Icc 5 m).card ≤ m := by rw [Nat.card_Icc];omega
      calc
        _ ≤ (m:ℝ)*(2*log 2) :=
          mul_le_mul (by exact_mod_cast z) four.2 p4 (by positivity)
        _ ≤ _ := by linarith [(le_div_iff₀ p2).mp ui]
    calc
      _ ≤ ∑ _ ∈ Icc 5 m, log 4 * x ^ ((1:ℝ)/5) := by
        apply sum_le_sum
        intro k mk
        have hk : (5:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp mk).1
        exact (theta_le_log4_mul_x (by positivity)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le ux (one_div_le_one_div_of_le (by norm_num) hk)) p4)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_assoc]
        linarith [mul_le_mul_of_nonneg_right e5 (Real.rpow_nonneg px.le ((1:ℝ)/5)),tail hx]
  have high : 4 ≤ m := by
    apply Nat.le_floor
    rw [le_div_iff₀ p2]
    push_cast
    linarith [lowerLog hx,Real.log_two_lt_d9]
  have take (k : ℕ) (h : k ≤ m) :
      ∑ n ∈ Icc k m, f n = f k + ∑ n ∈ Icc (k+1) m, f n := by
    rw [show Icc k m = insert k (Icc (k+1) m) by
        ext n; simp only [mem_insert,mem_Icc]; omega, sum_insert (by simp)]
  have three : f 3 ≤ 1.39 * (0.01 * √x) := by
    unfold f
    push_cast
    exact (theta_le_log4_mul_x (by positivity)).trans (mul_le_mul four.1 (cube hx)
      (by positivity) (by norm_num))
  have f4 : f 4 ≤ 1.39 * (0.001 * √x) := by
    unfold f
    push_cast
    exact (theta_le_log4_mul_x (by positivity)).trans (mul_le_mul four.1 (fourth hx)
      (by positivity) (by norm_num))
  have f2 : f 2 = theta (√x) := by simp [f,Real.sqrt_eq_rpow]
  rw [psi_eq_theta_add_sum_theta (by linarith : 2 ≤ x)]
  change theta x + ∑ n ∈ Icc 2 m, f n ≤ _
  rw [take 2 (by omega),take 3 (by omega),take 4 high,f2]
  linarith [Real.sqrt_nonneg x]

lemma finish {x : ℝ} (hx : 0 ≤ x) {c e : ℝ} (he : 0 ≤ e)
    (a : (log x)^2 ≤ c^2 * √x) (d : x - theta x ≤ e*√x) :
    (x - theta x)*(log x)^2 ≤ e*c^2*x := by
  calc
    _ ≤ (e*√x) * (c^2 * √x) := mul_le_mul d a (sq_nonneg _) (by positivity)
    _ = e*c^2*(√x)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hx]

lemma log28plus {x d : ℝ} (hx : 0 < x) 
    (bound : (2.7183:ℝ)^28 ≤ (1-d)*x) : 28+d ≤ log x := by
  apply (Real.le_log_iff_exp_le hx).mpr
  rw [Real.exp_add, ← le_div_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg]
  have q := pow_le_pow_left₀ (exp_pos 1).le
    (by linarith [Real.exp_one_lt_d9] : exp 1 ≤ 2.7183) 28
  rw [← Real.exp_nat_mul] at q
  simp only [Nat.cast_ofNat, mul_one] at q
  exact (q.trans bound).trans (by nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d)) hx.le])

lemma gridLog₁ {x : ℝ} (hx : 1500000000000 ≤ x) : (log x)^2 ≤ 0.0254^2*√x := by
  have t := log28plus (by linarith : 0 < x) (d:=0.03)
    (by norm_num; linarith)
  refine logScale (by linarith) (by norm_num) t ?_
  have q := mul_le_mul (epow 7).1 (add_one_le_exp (0.03/4)) (by norm_num) (by positivity)
  rw [← Real.exp_add] at q
  norm_num at q ⊢
  linarith

lemma gridLog₂ {x : ℝ} (hx : 2000000000000 ≤ x) : (log x)^2 ≤ 0.0243^2*√x := by
  have t := log28plus (by linarith : 0 < x) (d:=0.25)
    (by norm_num; linarith)
  refine logScale (by linarith) (by norm_num) t ?_
  have q := mul_le_mul (epow 7).1 (add_one_le_exp (0.25/4)) (by norm_num) (by positivity)
  rw [← Real.exp_add] at q
  norm_num at q ⊢
  linarith

lemma gridLog₃ {x : ℝ} (hx : 5000000000000 ≤ x) : (log x)^2 ≤ 0.021^2*√x := by
  have t : 29 ≤ log x := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < x)).mpr
    have u := (epow 29).2
    norm_num at u
    linarith
  refine logScale (by linarith) (by norm_num) t ?_
  have d := Real.add_one_le_exp (1/8)
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8+1) d 2
  have q := mul_le_mul (epow 7).1 e (by positivity) (by positivity)
  rw [← Real.exp_nat_mul, ← Real.exp_add] at q
  norm_num at q ⊢
  linarith

/-- The three ranges use respectively 12.5, 12 and 13.5 million cells.
Only the left endpoint of each cell needs a psi evaluation. -/
lemma onGrid (sample : ∀ n : ℕ, 1500000000000 ≤ n → n ≤ 32000000000000 →
    (if n < 2000000000000 then 40000 else if n < 5000000000000 then 250000 else 2000000) ∣ n →
    (n : ℝ) - psi n ≤ 0.86 * √(n:ℝ))
    {x : ℕ} (lo : 1500000000000 ≤ x) (hi : x ≤ 32000000000000)
    (cost : psi x ≤ theta x + 1.04 * √(x:ℝ)) :
    ((x:ℝ) - theta x)*(log x)^2 ≤ 0.00125*x := by
  let d := if x < 2000000000000 then 40000 else if x < 5000000000000 then 250000 else 2000000
  let y := x - x % d
  have hy : 1500000000000 ≤ y ∧ y ≤ x ∧
      (if y < 2000000000000 then 40000 else if y < 5000000000000 then 250000 else 2000000) ∣ y ∧
      x < y + d := by
    unfold y d
    split_ifs <;> omega
  have sm := sample y hy.1 (hy.2.1.trans hi) hy.2.2.1
  have u : (y:ℝ) ≤ x := by exact_mod_cast hy.2.1
  have dist : (x:ℝ) < y + (d:ℝ) := by exact_mod_cast hy.2.2.2
  have h : (x:ℝ) - theta x ≤ 1.90 * √(x:ℝ) + d := by
    linarith [psi_mono u, Real.sqrt_le_sqrt u]
  have px : 0 ≤ (x:ℝ) := by positivity
  have z := Real.sq_sqrt px
  have r := sqrt_nonneg (x:ℝ)
  by_cases a : x < 2000000000000
  · have xx : (1500000000000:ℝ) ≤ x := by exact_mod_cast lo
    simp only [d, if_pos a, Nat.cast_ofNat] at h
    have v : 1224000 ≤ √(x:ℝ) := by nlinarith
    have w : (x:ℝ) - theta x ≤ 1.933 * √(x:ℝ) := by linarith
    exact (finish px (by norm_num) (gridLog₁ xx) w).trans
      (mul_le_mul_of_nonneg_right (by norm_num) px)
  by_cases b : x < 5000000000000
  · have xx : (2000000000000:ℝ) ≤ x := by exact_mod_cast le_of_not_gt a
    simp only [d, if_neg a, if_pos b, Nat.cast_ofNat] at h
    have v : 1414000 ≤ √(x:ℝ) := by nlinarith
    have w : (x:ℝ) - theta x ≤ 2.08 * √(x:ℝ) := by linarith
    exact (finish px (by norm_num) (gridLog₂ xx) w).trans
      (mul_le_mul_of_nonneg_right (by norm_num) px)
  have xx : (5000000000000:ℝ) ≤ x := by exact_mod_cast le_of_not_gt b
  simp only [d, if_neg a, if_neg b, Nat.cast_ofNat] at h
  have v : 2236000 ≤ √(x:ℝ) := by nlinarith
  have w : (x:ℝ) - theta x ≤ 2.80 * √(x:ℝ) := by linarith
  exact (finish px (by norm_num) (gridLog₃ xx) w).trans
    (mul_le_mul_of_nonneg_right (by norm_num) px)

lemma average {x y : ℝ} (h : y ≤ x) :
    (∫ t in (0:ℝ)..x, psi t) - (∫ t in (0:ℝ)..y, psi t) ≤ (x-y)*psi x := by
  have i : ∀ a b : ℝ, IntervalIntegrable psi MeasureTheory.volume a b :=
    fun _ _ => psi_mono.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 y) (i y x), add_sub_cancel_left]
  have e := intervalIntegral.integral_mono_on h (i y x)
    (intervalIntegrable_const (c := psi x)) (fun t ht => psi_mono ht.2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using e

/-- Difference the first integral on a backwards interval of length
x / (log x)^3.  This allows the use of an absolutely convergent
explicit formula for the smoothed remainder. -/
lemma fromIntegral (S : ∀ x : ℝ, 0 < x → 8192 ≤ log x →
    |(∫ t in (0:ℝ)..x, psi t) - x^2/2| * (log x)^6 ≤ x^2)
    {x : ℝ} (hx : 0 < x) (hl : 16384 < log x) :
    (x-psi x)*(log x)^2 ≤ 0.00097*x := by
  let h := x / (log x)^3
  let y := x-h
  have l : 0 < log x := by linarith
  have hp : 0 < h := by unfold h; positivity
  have he : h*(log x)^3 = x := div_mul_cancel₀ _ (by positivity)
  have hs : h^2*(log x)^6 = x^2 := by
    rw [← show 3*2 = (6:ℕ) by decide, pow_mul, ← mul_pow, he]
  have hy : x/2 ≤ y := by
    have w : 2 ≤ (log x)^3 := le_trans (by norm_num : (2:ℝ) ≤ 2^3)
      (pow_le_pow_left₀ (by norm_num) (by linarith : 2 ≤ log x) 3)
    unfold y
    linarith [mul_le_mul_of_nonneg_left w hp.le]
  have yp : 0 < y := by linarith
  have yu : y ≤ x := by unfold y; linarith
  have yl : 0.9 * log x ≤ log y := by
    have e := Real.log_le_log (by positivity) hy
    rw [Real.log_div hx.ne' (by norm_num)] at e
    linarith [Real.log_two_lt_d9]
  have e₁ : |(∫ t in (0:ℝ)..x, psi t) - x^2/2| ≤ h^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (log x)^6 by positivity)
    rw [hs]
    exact S x hx (by linarith)
  have e₂ : |(∫ t in (0:ℝ)..y, psi t) - y^2/2| ≤ 2*h^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (log y)^6 from pow_pos (by linarith) _)
    calc
      _ ≤ y^2 := S y yp (by linarith)
      _ ≤ x^2 := pow_le_pow_left₀ yp.le yu 2
      _ = h^2*(log x)^6 := hs.symm
      _ ≤ 2*h^2 * (log y)^6 := by
        have le := pow_le_pow_left₀ (by positivity) yl 6
        rw [mul_pow] at le
        have ee : (log x)^6 ≤ 2*(log y)^6 := by linarith [show 0 ≤ (log x)^6 by positivity]
        linarith [mul_le_mul_of_nonneg_left ee (sq_nonneg h)]
  have point : x - psi x ≤ 3.5*h := by
    apply le_of_mul_le_mul_right _ hp
    have a := average yu
    have b := (abs_le.mp e₁).1
    have c := (abs_le.mp e₂).2
    unfold y at c a
    linarith
  calc
    _ ≤ 3.5*h*(log x)^2 := mul_le_mul_of_nonneg_right point (sq_nonneg _)
    _ ≤ 0.00097*(h*(log x)^3) := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : 3.5 ≤ 0.00097 * log x)
        (show 0 ≤ h*(log x)^2 by positivity)]
    _ = _ := by rw [he]

lemma fromTable (T : ∀ n : ℕ, 32000000000000 < n → log n ≤ 16384 →
    (n : ℝ) - psi n ≤
      (if log n ≤ 50 then 0.00000030 else if log n ≤ 100 then 0.00000009
       else 0.000000000003) * n)
    (S : ∀ x : ℝ, 0 < x → 8192 ≤ log x →
    |(∫ t in (0:ℝ)..x, psi t) - x^2/2| * (log x)^6 ≤ x^2) :
    ∀ n : ℕ, 32000000000000 < n →
      ((n : ℝ) - psi n) * (log n)^2 ≤ 0.00097 * n := by
  intro n hn
  have p : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hi : log n ≤ 16384
  · have d := T n hn hi
    have l := lowerLog (show (1500000000000:ℝ) ≤ n by exact_mod_cast (by omega : 1500000000000 ≤ n))
    have hl : 0 ≤ log n := by linarith
    suffices h : (if log n ≤ 50 then (0.00000030:ℝ) else if log n ≤ 100 then 0.00000009
         else 0.000000000003) * (log n)^2 ≤ 0.00097 by
      apply (mul_le_mul_of_nonneg_right d (sq_nonneg _)).trans
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right h p.le
    split_ifs with a b
    · linarith [pow_le_pow_left₀ hl a 2]
    · linarith [pow_le_pow_left₀ hl b 2]
    · linarith [pow_le_pow_left₀ hl hi 2]
  exact fromIntegral S p (lt_of_not_ge hi)

lemma bridge (small : ∀ n : ℕ, 1500000000000 ≤ n → n ≤ 32000000000000 →
    (if n < 2000000000000 then 40000 else if n < 5000000000000 then 250000 else 2000000) ∣ n →
    (n : ℝ) - psi n ≤ 0.86 * √(n:ℝ))
    (mid : ∀ t : ℝ, 1200000 ≤ t → t ≤ 5700000 → theta t ≤ 1.01*t)
    (large : ∀ n : ℕ, 32000000000000 < n →
      ((n : ℝ) - psi n) * (log n)^2 ≤ 0.00097 * n) :
    ∀ x : ℕ, 1500000000000 ≤ x →
    ((x : ℝ) - Chebyshev.theta x) * (Real.log x)^2 ≤ 0.00125 * x := by
  intro x hx
  have lo : (1500000000000:ℝ) ≤ x := by exact_mod_cast hx
  have px : 0 ≤ (x:ℝ) := by positivity
  have rr := rest lo
  have rs := Real.sqrt_nonneg (x:ℝ)
  have sx := Real.sq_sqrt px
  by_cases h : x ≤ 32000000000000
  · have hi : (x:ℝ) ≤ 32000000000000 := by exact_mod_cast h
    have m := mid (√(x:ℝ)) (by nlinarith) (by nlinarith)
    exact onGrid small hx h (by linarith)
  · have hi : (32000000000000:ℝ) ≤ x := by exact_mod_cast (Nat.le_of_not_ge h)
    have d : psi x - theta x ≤ 1.42 * √(x:ℝ) := by
      have u := (theta_le_log4_mul_x rs).trans (mul_le_mul_of_nonneg_right four.1 rs)
      linarith
    have e := mul_le_mul d (largeLog hi) (sq_nonneg _) (by positivity)
    have v : psi x * (log x)^2 - theta x*(log x)^2 ≤ 1.42*0.014^2*(x:ℝ) := by
      rw [sub_mul] at e
      calc
        _ ≤ _ := e
        _ = 1.42*0.014^2*(√(x:ℝ))^2 := by ring
        _ = _ := by rw [sx]
    linarith [large x (Nat.lt_of_not_ge h)]

theorem main : H1 → H2 → H3 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro sample bands smooth
  exact bridge sample squareEstimate (fromTable bands smooth)

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

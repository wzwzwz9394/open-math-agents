import OMAReductions.R_Erdos263_erdos_263_parts_i_R1_H2_R1

-- Reduction Erdos263.erdos_263.parts.i.R1.H2.R1.H1.R1 of step Erdos263.erdos_263.parts.i.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

/-!
# Positive gaps and cancellation in the dyadic reciprocal problem

Let p/q be the reduced remainder, a the chosen denominator, b the prescribed
power of two, and t = (a-1)p-q. A prime on a variable means the next index.
On the tail under consideration we have 0 < 4t < p. Cancelling h gives
h p' = p+t and h q' = a q. The square comparison (p+t)a' < pa² forces
b < a, and then b t < 3p(a-b). The numerator grows at most subexponentially,
so even a single relative error smaller than (M/(M+1))^n is excluded
eventually, for each fixed positive M.

Once cancellation stops, eliminating q leaves a linear recurrence in p.
The a's are pairwise coprime. For each K the Chinese remainder theorem
puts a block of K forbidden values ahead of every sufficiently late p.
Thus some jump exceeds K in every window of 2q(K) steps. The open issue
is to get a jump comparable to p with a constant independent of K.

If cancellation continues, instead divide a² t by p+t. The remainder
is h t', and the next reduced pair is (p',t'). Infinitely many strict
records of p are followed by a drop of over a third. Before such a record
the last K steps must eventually all increase, for any prescribed K.
The second question concerns this modular recurrence alone.

For background see the parent reduction by @i-qedaudit, J. Koizumi on
centered reciprocal expansions (https://math.colgate.edu/~integers/aa28/aa28.pdf),
and W. Cook on bounded increments and coprimality
(https://wcook04.github.io/practical-formal-verification/maths/problems/erdos_243.html).
All the integer estimates used here are proved below.
-/

open Filter
open scoped Topology

namespace DyadicRemainder

/-- The two unreduced coordinates have the same positive cancellation factor. -/
lemma next_num {x y : ℚ} {a : ℕ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (step : y = x - 1 / (a:ℚ)) :
    ∃ h : ℕ, 0 < h ∧ h * y.num.natAbs + x.den = a * x.num.natAbs ∧
      h * y.den = a * x.den := by
  have ap : (0:ℚ) < a := by exact_mod_cast ha
  have dp : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have yp : (0:ℚ) < y.den := by exact_mod_cast y.den_pos
  have rep (z : ℚ) (hz : 0 < z) : (z.num.natAbs:ℚ) = z * z.den := by
    have E := (div_eq_iff (by exact_mod_cast z.den_pos.ne' : (z.den:ℚ) ≠ 0)).mp z.num_div_den
    simpa only [Int.cast_natCast] using
      (congrArg (fun n : ℤ => (n:ℚ)) (Int.natAbs_of_nonneg (Rat.num_pos.mpr hz).le)).trans E
  have eq : (y.num.natAbs:ℚ) * ((a:ℚ) * x.den) + x.den * (y.den:ℚ) =
      (a:ℚ) * x.num.natAbs * y.den := by
    rw [rep x hx, rep y hy, step]
    field_simp
    ring
  have E : y.num.natAbs * (a * x.den) + x.den * y.den = a * x.num.natAbs * y.den := by
    exact_mod_cast eq
  have dvd : y.den ∣ y.num.natAbs * (a * x.den) := by
    apply (Nat.dvd_add_iff_left (dvd_mul_left y.den x.den)).mpr
    rw [E]
    exact dvd_mul_left _ _
  obtain ⟨h, he⟩ := y.reduced.symm.dvd_of_dvd_mul_left dvd
  rw [he, mul_comm y.den] at E
  refine ⟨h, Nat.pos_of_ne_zero ?_, ?_, by rw [he,mul_comm]⟩
  · intro z
    rw [z, mul_zero] at he
    exact (Nat.mul_pos ha x.den_pos).ne' he
  · apply Nat.eq_of_mul_eq_mul_right y.den_pos
    rw [add_mul, mul_assoc h, mul_left_comm h, E]

lemma gap_integer {x : ℚ} (hx : 0 < x) (a : ℕ) :
    (x.num.natAbs:ℝ) * ((a:ℝ) - 1 - (x:ℝ)⁻¹) + x.den + x.num.natAbs =
    (a:ℝ) * x.num.natAbs := by
  have pos : (0:ℝ) < x := by exact_mod_cast hx
  have rep : (x.num.natAbs:ℝ) = (x:ℝ) * x.den := by
    have E : (x.num:ℝ) / x.den = x := by exact_mod_cast x.num_div_den
    simpa only [Int.cast_natCast] using
      (congrArg (fun n : ℤ => (n:ℝ)) (Int.natAbs_of_nonneg (Rat.num_pos.mpr hx).le)).trans
        ((div_eq_iff (by exact_mod_cast x.den_pos.ne' : (x.den:ℝ) ≠ 0)).mp E)
  rw [rep]
  field_simp
  ring

lemma extract {x y : ℚ} {a : ℕ} (hx : 0 < x) (hy : 0 < y)
    (step : y = x - 1 / (a:ℚ)) (g : ℝ)
    (eg : g = (a:ℝ) - 1 - (x:ℝ)⁻¹) (pos : 0 < g) (small : g < 1/4) :
    ∃ h t : ℕ, 1 < a ∧ 0 < h ∧ 0 < t ∧ 4*t < x.num.natAbs ∧
      h*y.num.natAbs = x.num.natAbs + t ∧ h*y.den = a*x.den ∧
      x.num.natAbs + t + x.den = a*x.num.natAbs ∧ (t:ℝ) = x.num.natAbs*g := by
  have ha : 1 < a := by
    have xp : (0:ℝ) < (x:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hx)
    exact_mod_cast (show 1 < (a:ℝ) by linarith)
  obtain ⟨h,hh,hn,hd⟩ := next_num hx hy (Nat.zero_lt_of_lt ha) step
  have E := gap_integer hx a
  rw [← eg] at E
  have nn : (h:ℝ)*y.num.natAbs + x.den = (a:ℝ)*x.num.natAbs := by exact_mod_cast hn
  have xp : (0:ℝ) < x.num.natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (Rat.num_pos.mpr hx).ne'
  have gt : x.num.natAbs < h * y.num.natAbs := by
    exact_mod_cast (show (x.num.natAbs:ℝ) < h*(y.num.natAbs:ℝ) by nlinarith)
  let t := h*y.num.natAbs - x.num.natAbs
  have he : h*y.num.natAbs = x.num.natAbs + t := (Nat.add_sub_of_le gt.le).symm
  have eq : x.num.natAbs + t + x.den = a*x.num.natAbs := by rwa [he] at hn
  have ns : (x.num.natAbs:ℝ) + t + x.den = (a:ℝ)*x.num.natAbs := by exact_mod_cast eq
  have te : (t:ℝ) = x.num.natAbs*g := by linarith
  refine ⟨h,t,ha,hh,by omega,?_,he,hd,eq,te⟩
  exact_mod_cast (show 4*(t:ℝ) < x.num.natAbs by nlinarith)

lemma integral_small (p t : ℕ → ℕ) (g : ℕ → ℝ) (hp : ∀ k, 0 < p k)
    (ht : ∀ k, (t k : ℝ) = p k * g k)
    (hg : Tendsto g atTop (𝓝 0)) (M : ℕ) :
    ∃ N, ∀ k ≥ N, M*t k < p k := by
  have h : Tendsto (fun k => (M:ℝ)*g k) atTop (𝓝 0) := by
    simpa using hg.const_mul (M:ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  refine ⟨N, fun k hk => ?_⟩
  have P : 0 < (p k:ℝ) := by exact_mod_cast hp k
  have e := mul_lt_mul_of_pos_left (show (M:ℝ)*g k < 1 from hN k hk) P
  exact_mod_cast (show (M:ℝ)*t k < p k by rw [ht]; linarith)

/-- On this tail, equality of successive numerators is impossible. -/
lemma loss {p r t h : ℕ} (hh : 0 < h) (hu : 4*t < p) (eq : h*r = p+t) :
    r ≤ p+t ∧ (h = 1 ∧ r = p+t ∨ 3*r < 2*p) := by
  have le := Nat.mul_le_mul_right r (show 1 ≤ h from hh)
  refine ⟨by omega,?_⟩
  by_cases h1 : h = 1
  · left; rw [h1,one_mul] at eq; exact ⟨h1,eq⟩
  · have le' := Nat.mul_le_mul_right r (show 2 ≤ h by omega)
    right; omega

/-- Clear the two consecutive fractions before comparing with a square. -/
lemma square_step {p q a p' q' a' h t t' : ℕ}
    (hq : 0 < q) (hh : 0 < h)
    (hn : h * p' + q = a * p) (hd : h * q' = a * q)
    (hg : h * p' = p + t) (ht : 0 < t) (ht' : t' < p')
    (hgn : p' + t' + q' = a' * p') :
    (p + t) * a' < p * a ^ 2 ∧ a' < a ^ 2 := by
  have ha : 2 ≤ a := by
    by_contra! h
    have H := Nat.mul_le_mul_right p (show a ≤ 1 by omega)
    omega
  have h1 : a' * p' < q' + 2 * p' := by omega
  have h2 := Nat.mul_lt_mul_of_pos_left h1 hh
  have h3 := Nat.mul_le_mul_right (h * p') ha
  have eq : p * a ^ 2 = h * q' + a * (h * p') := by
    rw [hd, ← mul_add, add_comm q, hn]
    ring
  have h4 : (p + t) * a' < p * a ^ 2 := by
    rw [← hg, eq]
    linarith
  exact ⟨h4, lt_of_mul_lt_mul_left
    ((Nat.mul_le_mul_right a' (show p ≤ p + t by omega)).trans_lt h4) (Nat.zero_le _)⟩

/-- A ratio at most one would stay uniformly below one after the next step. -/
lemma lower_barrier (a b : ℕ → ℕ) (hb : ∀ k, 0 < b k)
    (sq : ∀ k, b (k+1) = b k ^ 2)
    (ha : ∀ k, a (k+1) < a k ^ 2)
    (ht : Tendsto (fun k => (a k : ℝ) / b k) atTop (𝓝 1)) :
    ∀ k, b k < a k := by
  let u (k : ℕ) := (a k : ℝ) / b k
  have dec (k : ℕ) : u (k+1) < u k ^ 2 := by
    dsimp [u]
    rw [div_pow, sq, Nat.cast_pow]
    exact div_lt_div_of_pos_right (by exact_mod_cast ha k) (by have := hb k; positivity)
  intro k
  by_contra! H
  have low : u (k+1) < 1 := by
    have e : u k ≤ 1 := (div_le_one (by exact_mod_cast hb k : (0:ℝ) < b k)).mpr
      (by exact_mod_cast H)
    have hh : 0 ≤ u k := by dsimp [u]; positivity
    exact (dec k).trans_le (by nlinarith)
  have le (n : ℕ) (hn : k+1 ≤ n) : u n ≤ u (k+1) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hh : 0 ≤ u n := by dsimp [u]; positivity
      exact (dec n).le.trans (by nlinarith)
  exact low.not_ge (le_of_tendsto (f := u) ht (eventually_atTop.mpr ⟨k+1,le⟩))

lemma separation {a b c p t : ℕ} (ht : 0 < t)
    (ha : b < a) (hu : a < 2*b) (hc : b^2 < c)
    (h : (p+t)*c < p*a^2) : b ≤ b*t ∧ b*t < 3*p*(a-b) := by
  refine ⟨Nat.le_mul_of_pos_right _ ht, ?_⟩
  have e : (p+t)*b^2 < p*a^2 := (Nat.mul_le_mul_left _ hc.le).trans_lt h
  have E : (a-b)*(a+b) + b^2 = a^2 := by
    have H : a-b+b = a := Nat.sub_add_cancel ha.le
    nlinarith
  have aux : b*(b*t) < b*(3*p*(a-b)) := by
    have m := Nat.mul_le_mul_left (p*(a-b)) (show a+b ≤ 3*b by omega)
    linarith [congrArg (fun x => p*x) E]
  exact lt_of_mul_lt_mul_left aux (Nat.zero_le _)

/-- A periodic block of K consecutive values, each hit by one forbidden divisor. -/
lemma forbidden_block (a : ℕ → ℕ) (K Q X : ℕ) (hq : 0 < Q)
    (ha : ∀ i, 1 < a i) (divs : ∀ i < K, a i ∣ Q)
    (cop : ∀ i j, i < j → Nat.Coprime (a i) (a j)) :
    ∃ z, X < z ∧ z ≤ X + 2*Q ∧ ∀ i < K, a i ∣ z + i := by
  let v (i : ℕ) := (i+1)*a i - i
  obtain ⟨w,hw⟩ := Nat.chineseRemainderOfFinset v a (Finset.range K)
    (fun i _ => (Nat.zero_lt_of_lt (ha i)).ne') (by
       intro i _ j _ ne
       rcases lt_or_gt_of_ne ne with h | h
       · exact cop i j h
       · exact (cop j i h).symm)
  let z := w % Q + (Q*(X/Q) + Q)
  have lo := Nat.div_add_mod X Q
  have rp := Nat.mod_lt X hq
  have wp := Nat.mod_lt w hq
  refine ⟨z, by dsimp [z]; omega, by dsimp [z]; omega, ?_⟩
  intro i hi
  have hwq : Nat.ModEq Q (w % Q) w := by
    show (w % Q) % Q = w % Q
    rw [Nat.mod_mod]
  have hzq : Nat.ModEq Q z w := by
    have hm : Nat.ModEq Q (Q*(X/Q) + Q) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_mul_right _ _) (dvd_refl _))
    simpa only [z, add_zero] using hwq.add hm
  have hm := ((hzq.of_dvd (divs i hi)).trans (hw i (Finset.mem_range.mpr hi))).add_right i
  have hv : v i + i = (i+1)*a i :=
    Nat.sub_add_cancel (by have := Nat.mul_le_mul_left (i+1) (show 1 ≤ a i by exact (ha i).le); omega)
  rw [hv] at hm
  exact Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)))

/-- Stop at the first numerator at or above the block. It has to clear the whole block. -/
lemma jump (p a : ℕ → ℕ) (K Q n : ℕ) (hq : 0 < Q)
    (ha : ∀ i, 1 < a i) (divs : ∀ i < K, a i ∣ Q)
    (cop : ∀ i j, i < j → Nat.Coprime (a i) (a j))
    (inc : ∀ i, p i < p (i+1))
    (avoid : ∀ m ≥ n, ∀ i < K, Nat.Coprime (a i) (p m)) :
    ∃ j, n ≤ j ∧ j < n + 2*Q ∧ p j + K < p (j+1) := by
  obtain ⟨z,hz,hu,h⟩ := forbidden_block a K Q (p n) hq ha divs cop
  have gr (i : ℕ) : p n + i ≤ p (n+i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [← Nat.add_assoc n]; have := inc (n+i); omega
  have ex : ∃ i : ℕ, z ≤ p (n+i) := ⟨2*Q,hu.trans (gr _)⟩
  have lo := Nat.find_spec ex
  have hi : Nat.find ex ≤ 2*Q := Nat.find_min' ex (hu.trans (gr _))
  have big : z + K ≤ p (n+Nat.find ex) := by
    by_contra! bad
    let i := p (n+Nat.find ex) - z
    have lt : i < K := by dsimp [i]; omega
    have d := h i lt
    rw [show z+i = p (n+Nat.find ex) by dsimp [i]; omega] at d
    exact (ha i).ne' ((avoid (n+Nat.find ex) (by omega) i lt).eq_one_of_dvd d)
  generalize he : Nat.find ex = m at lo hi big
  cases m with
  | zero => simp only [add_zero] at lo; omega
  | succ m =>
    have prev := Nat.find_min ex (show m < Nat.find ex by omega)
    refine ⟨n+m, by omega, by omega, ?_⟩
    rw [← Nat.add_assoc n m] at big
    omega

/-- Apply the block obstruction with the accumulated denominator as period. -/
lemma sieve_window (p q a : ℕ → ℕ) (hq : ∀ k, 0 < q k)
    (ha : ∀ k, 1 < a k)
    (rp : ∀ k, Nat.Coprime (p k) (q k))
    (num : ∀ k, p (k+1) + q k = a k * p k)
    (den : ∀ k, q (k+1) = a k * q k)
    (inc : ∀ k, p k < p (k+1)) :
    (∀ i j, i < j → Nat.Coprime (a i) (a j)) ∧
    (∀ K, ∃ L : ℕ, ∀ n ≥ K, ∃ j, n ≤ j ∧ j < n+L ∧ p j + K < p (j+1)) := by
  have divides (i j : ℕ) (lt : i < j) : a i ∣ q j := by
    induction j, lt using Nat.le_induction with
    | base => rw [den]; exact dvd_mul_right _ _
    | succ j _ ih => rw [den]; exact dvd_mul_of_dvd_right ih _
  have cop (i j : ℕ) (lt : i < j) : Nat.Coprime (a i) (a j) := by
    have E := divides i j lt
    have D : Nat.gcd (a i) (a j) ∣ a j := Nat.gcd_dvd_right _ _
    have F : Nat.gcd (a i) (a j) ∣ q j := dvd_trans (Nat.gcd_dvd_left _ _) E
    have G : Nat.gcd (a i) (a j) ∣ p (j+1) := by
      rw [Nat.dvd_add_iff_left F, num]
      exact dvd_mul_of_dvd_left D _
    exact ((rp (j+1)).symm.of_dvd_left (dvd_trans D (divides j _ (Nat.lt_succ_self _)))).eq_one_of_dvd G
  refine ⟨cop, fun K => ⟨2*q K, fun n hn => ?_⟩⟩
  exact jump p a K (q K) n (hq K) ha (fun i hi => divides i K hi)
    cop inc (fun m hm i hi => (rp m).symm.of_dvd_left (divides i m (by omega)))

lemma linear_step {a b p r s q w : ℕ} (hn : r + q = a*p)
    (hd : w = a*q) (hn' : s + w = b*r) :
    s + a^2*p = (b+a)*r := by
  linarith [congrArg (fun x => a*x) hn]

lemma coprime_gap {p t q a : ℕ} (cop : Nat.Coprime p q)
    (id : p + t + q = a * p) : Nat.Coprime p t := by
  have D : Nat.gcd p t ∣ p := Nat.gcd_dvd_left _ _
  have E : Nat.gcd p t ∣ t := Nat.gcd_dvd_right _ _
  have F : Nat.gcd p t ∣ q := by
    rw [Nat.dvd_add_iff_right (dvd_add D E), id]
    exact dvd_mul_of_dvd_right D _
  exact (cop.of_dvd_left D).eq_one_of_dvd F

/-- The quotient formula and the scaled next gap in Euclidean division. -/
lemma residue_step {a b p r s q w h t u : ℕ}
    (hh : 0 < h) (hu : u < r)
    (hn : p+t+q = a*p) (hhp : h*r = p+t)
    (hd : h*w = a*q) (hn' : r+u+w = b*r)
    (hs : s = a^2+1-a-b) :
    a^2*t = s*(p+t) + h*u := by
  have E : a^2*p + h*u + (p+t) = (a+b)*(p+t) := by
    linarith [congrArg (fun x => a*x) hn, congrArg (fun x => h*x) hn',
      congrArg (fun x => b*x) hhp]
  have gt : h*u < p+t := hhp ▸ Nat.mul_lt_mul_of_pos_left hu hh
  have le : a+b ≤ a^2+1 := by
    by_contra! bad
    have aux := Nat.mul_le_mul_right (p+t) (show a^2+2 ≤ a+b by omega)
    linarith [Nat.zero_le (a^2*t)]
  have eq : s + (a+b) = a^2+1 := by omega
  linarith [congrArg (fun x => x*(p+t)) eq]

lemma peak {p : ℕ → ℕ} (grow : Tendsto p atTop atTop)
    (falls : ∀ N, ∃ k ≥ N, p (k+1) < p k)
    (strict : ∀ k, p (k+1) ≠ p k) (N : ℕ) :
    ∃ j ≥ N, p (j+1) < p j ∧ ∀ i < j, p i < p j := by
  let C := (Finset.range N).sup p
  obtain ⟨u,hu⟩ := (grow.eventually (eventually_gt_atTop C)).exists
  have ex : ∃ i, C < p i := ⟨u,hu⟩
  let m := Nat.find ex
  have hm : C < p m := Nat.find_spec ex
  have hN : N ≤ m := by
    by_contra! lt
    exact hm.not_ge (Finset.le_sup (f := p) (Finset.mem_range.mpr lt))
  have ex' := falls m
  let j := Nat.find ex'
  have hj : m ≤ j ∧ p (j+1) < p j := Nat.find_spec ex'
  have inc (i : ℕ) (lo : m ≤ i) (hi : i < j) : p i < p (i+1) :=
    lt_of_le_of_ne (not_lt.mp (fun bad => Nat.find_min ex' hi ⟨lo,bad⟩)) (strict i).symm
  have recd (n : ℕ) (mn : m ≤ n) (nj : n ≤ j) : ∀ i < n, p i < p n := by
    induction n, mn using Nat.le_induction with
    | base =>
      exact fun i hi => lt_of_le_of_lt (not_lt.mp (Nat.find_min ex hi)) hm
    | succ n hn ih =>
      intro i hi
      have h := inc n hn (by omega)
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with e|l
      · exact e ▸ h
      · exact (ih (by omega) i l).trans h
  exact ⟨j,hN.trans hj.1,hj.2,recd j hj.1 le_rfl⟩

/-- A drop in the preceding K steps costs more than all subsequent gains combined. -/
lemma clean_run (p t : ℕ → ℕ) (grow : Tendsto p atTop atTop)
    (falls : ∀ N, ∃ k ≥ N, p (k+1) < p k)
    (strict : ∀ k, p (k+1) ≠ p k)
    (drop : ∀ k, p (k+1) < p k → 3*p (k+1) < 2*p k)
    (step : ∀ k, p (k+1) ≤ p k + t k)
    (small : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M*t k < p k)
    (K N : ℕ) : ∃ j ≥ N+K, 3*p (j+1) < 2*p j ∧
      (∀ i < j, p i < p j) ∧ ∀ i < j, j ≤ i+K → p i < p (i+1) := by
  obtain ⟨L,hL⟩ := small (3*K)
  obtain ⟨j,hj,hfall,hrec⟩ := peak grow falls strict (N+L+K)
  refine ⟨j,by omega,drop j hfall,hrec,?_⟩
  intro i hi hK
  by_contra! bad
  have hd := drop i (lt_of_le_of_ne bad (strict i))
  have lo : 0 < K := by omega
  have B (n : ℕ) (hn : n ≤ j) (h : i+1 ≤ n) :
      3*K*p n ≤ 3*K*p (i+1) + (n-(i+1))*p j := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have e := ih (by omega)
      have e' := (hL n (by omega)).trans (hrec n (by omega))
      have grow' := Nat.mul_le_mul_left (3*K) (step n)
      rw [show n+1-(i+1)=n-(i+1)+1 by omega]
      linarith
  have e := B j le_rfl hi
  have e' := Nat.mul_le_mul_right (p j) (show j-(i+1) ≤ K by omega)
  have f := Nat.mul_lt_mul_of_pos_left hd lo
  have f' := Nat.mul_lt_mul_of_pos_left (hrec i hi) lo
  linarith

/-- Eventually the loss of a factor of three still leaves every geometric upper bound. -/
lemma subexp (p t : ℕ → ℕ) (hp : ∀ k, 0 < p k)
    (step : ∀ k, p (k+1) ≤ p k + t k)
    (small : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M*t k < p k)
    (M : ℕ) (hm : 0 < M) : ∃ N, ∀ n ≥ N, 3*p n*M^n < (M+1)^n := by
  obtain ⟨s,hs⟩ := small (2*M)
  let u (n : ℕ) := ((M:ℝ)+1)^n / (3*(p n:ℝ)*M^n)
  let r : ℝ := (2*M+2)/(2*M+1 : ℝ)
  have hr : 1 < r := by
    dsimp [r]
    rw [one_lt_div (by positivity)]
    linarith
  have grow (n : ℕ) (h : s ≤ n) : u n * r ≤ u (n+1) := by
    have P : (0:ℝ) < p n := by exact_mod_cast hp n
    have P' : (0:ℝ) < p (n+1) := by exact_mod_cast hp (n+1)
    have e : 2*(M:ℝ)*p (n+1) ≤ (2*M+1 : ℝ)*p n := by
      exact_mod_cast (show 2*M*p (n+1) ≤ (2*M+1)*p n by
        linarith [Nat.mul_le_mul_left (2*M) (step n), hs n h])
    dsimp [u,r]
    rw [pow_succ, pow_succ]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ M+1 by positivity)]
  have pu : 0 < u s := by have := hp s; dsimp [u]; positivity
  have cmp (k : ℕ) : u s * r^k ≤ u (s+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_right ih (by linarith)).trans (grow _ (by omega))
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually (eventually_gt_atTop (1 / u s)))
  refine ⟨s+L,fun n hn => ?_⟩
  have lo := (div_lt_iff₀ pu).mp (hL (n-s) (by omega))
  rw [mul_comm] at lo
  have big := lo.trans_le (cmp (n-s))
  rw [Nat.add_sub_of_le (show s ≤ n by omega)] at big
  have pn := hp n
  exact_mod_cast (one_lt_div (by positivity : (0:ℝ) < 3*(p n:ℝ)*M^n)).mp big

lemma slow_error (a b p : ℕ → ℕ)
    (bar : ∀ k, b k < 3*p k*(a k-b k))
    (sub : ∀ M : ℕ, 0 < M → ∃ N, ∀ n ≥ N, 3*p n*M^n < (M+1)^n)
    (M : ℕ) (hm : 0 < M) :
    ∃ N, ∀ n ≥ N, M^n*b n < (M+1)^n*(a n-b n) := by
  obtain ⟨N,h⟩ := sub M hm
  refine ⟨N,fun n hn => ?_⟩
  have e := Nat.mul_lt_mul_of_pos_left (bar n) (pow_pos hm n)
  have f := Nat.mul_le_mul_right (a n-b n) (h n hn).le
  linarith

lemma stable_tail (p : ℕ → ℕ) (N : ℕ) :
    ∃ L ≥ N, (∀ i, p (L+i) ≤ p (L+(i+1))) ∨
      (∀ K, ∃ i ≥ K, p (L+(i+1)) < p (L+i)) := by
  by_cases inc : ∃ M, ∀ i ≥ M, p i ≤ p (i+1)
  · obtain ⟨M,hM⟩ := inc
    exact ⟨N+M,by omega,Or.inl (fun i => hM _ (by omega))⟩
  push Not at inc
  refine ⟨N,le_rfl,Or.inr (fun K => ?_)⟩
  obtain ⟨i,hi,h⟩ := inc (N+K)
  refine ⟨i-N,by omega,?_⟩
  rwa [← Nat.add_assoc, Nat.add_sub_of_le (by omega : N ≤ i)]

lemma dyadic_sq (s k : ℕ) :
    (2^(2^(s+(k+1))) : ℕ) = (2^(2^(s+k)) : ℕ)^2 := by
  rw [← Nat.add_assoc, pow_succ 2 (s+k), pow_mul]

end DyadicRemainder

namespace OMA.R_Erdos263_erdos_263_parts_i_R1_H2_R1_H1_R1

open DyadicRemainder

/-- Linear recurrence with pairwise coprime coefficients. Are jumps that
occupy a fixed fraction of the previous value forced infinitely often? -/
def H1 : Prop := ∀ (s : ℕ) (a p : ℕ → ℕ),
  let b (k : ℕ) := (2^(2^(s+k)) : ℕ)
  (∀ k, b k < a k ∧ a k < 2*b k) →
  (∀ k, p k < p (k+1) ∧ 4*(p (k+1)-p k) < p k ∧ Nat.Coprime (p k) (p (k+1))) →
  (∀ i j, i < j → Nat.Coprime (a i) (a j)) →
  (∀ k, p (k+2) + a k^2*p k = (a (k+1)+a k)*p (k+1)) →
  (∀ K, ∃ L : ℕ, ∀ n ≥ K, ∃ j, n ≤ j ∧ j < n+L ∧ p j + K < p (j+1)) →
  (∀ k, b k*(p (k+1)-p k) < 3*p k*(a k-b k)) →
  (∀ M : ℕ, 0 < M → ∃ N, ∀ n ≥ N, M^n*b n < (M+1)^n*(a n-b n)) →
  ∃ C : ℕ, ∀ N, ∃ k ≥ N, p k ≤ C*(p (k+1)-p k)

/-- Square residues with recurrent cancellation. Can the record drops after
long increasing runs occur without a fixed positive relative residue recurring? -/
def H2 : Prop := ∀ (s : ℕ) (a p t h : ℕ → ℕ),
  let b (k : ℕ) := (2^(2^(s+k)) : ℕ)
  (∀ k, b k < a k ∧ a k < 2*b k) →
  (∀ k, 0 < t k ∧ 4*t k < p k ∧ Nat.Coprime (p k) (t k)) →
  (∀ k, 0 < h k ∧ h k*p (k+1) = p k+t k) →
  (∀ k, a k^2*t k = (a k^2+1-a k-a (k+1))*(p k+t k) + h k*t (k+1)) →
  (∀ K N : ℕ, ∃ j ≥ N+K, 3*p (j+1) < 2*p j ∧
    (∀ i < j, p i < p j) ∧ ∀ i < j, j ≤ i+K → p i < p (i+1)) →
  (∀ k, b k*t k < 3*p k*(a k-b k)) →
  (∀ M : ℕ, 0 < M → ∃ N, ∀ n ≥ N, M^n*b n < (M+1)^n*(a n-b n)) →
  ∃ C : ℕ, ∀ N, ∃ k ≥ N, p k ≤ C*t k

/-- Apply the integer alternatives on a tail where the gap is positive and small. -/
lemma exclude (h₁ : H1) (h₂ : H2) (s : ℕ)
    (x : ℕ → ℚ) (a : ℕ → ℕ) (g : ℕ → ℝ)
    (hx : ∀ k, 0 < x k) (step : ∀ k, x (k+1) = x k - 1/(a k:ℚ))
    (eqg : ∀ k, g k = (a k:ℝ) - 1 - (x k:ℝ)⁻¹)
    (grow : Tendsto (fun k => (x k).num.natAbs) atTop atTop)
    (hg : Tendsto g atTop (𝓝 0)) (pos : ∀ k, 0 < g k) (tiny : ∀ k, g k < 1/4)
    (ratio : Tendsto (fun k => (a k:ℝ)/((2^(2^(s+k)) : ℕ):ℝ)) atTop (𝓝 1))
    (upper : ∀ k, a k < 2*(2^(2^(s+k)) : ℕ))
    (change : (∀ k, (x k).num.natAbs ≤ (x (k+1)).num.natAbs) ∨
      ∀ N, ∃ k ≥ N, (x (k+1)).num.natAbs < (x k).num.natAbs) : False := by
  let b (k : ℕ) := (2^(2^(s+k)) : ℕ)
  let p (k : ℕ) := (x k).num.natAbs
  let q (k : ℕ) := (x k).den
  have hp (k : ℕ) : 0 < p k := Int.natAbs_pos.mpr (Rat.num_pos.mpr (hx k)).ne'
  have hq (k : ℕ) : 0 < q k := (x k).den_pos
  have rp (k : ℕ) : Nat.Coprime (p k) (q k) := (x k).reduced
  choose h t ha hh ht hu hn hd id te using
    fun k => extract (hx k) (hx (k+1)) (step k) (g k) (eqg k) (pos k) (tiny k)
  change ∀ k, 4*t k < p k at hu
  change ∀ k, h k*p (k+1) = p k+t k at hn
  change ∀ k, h k*q (k+1) = a k*q k at hd
  change ∀ k, p k+t k+q k = a k*p k at id
  have cop (k) := coprime_gap (rp k) (id k)
  have sml := integral_small p t g hp te hg
  have ls (k) := loss (hh k) (hu k) (hn k)
  have st (k) := (ls k).1
  have sq (k) := square_step (hq k) (hh k)
    (show h k*p (k+1) + q k = a k*p k by rw [hn, id])
    (hd k) (hn k) (ht k)
    (show t (k+1) < p (k+1) by have := hu (k+1); omega) (id (k+1))
  have bp (k) : 0 < b k := by dsimp [b]; positivity
  have low := lower_barrier a b bp (dyadic_sq s) (fun k => (sq k).2) ratio
  have band (k) : b k < a k ∧ a k < 2*b k := ⟨low k,upper k⟩
  have sep (k) := separation (ht k) (low k) (upper k)
    (show b k ^ 2 < a (k+1) by rw [← show b (k+1) = b k ^ 2 from dyadic_sq s k]; exact low _)
    (sq k).1
  have slow := slow_error a b p (fun k => (sep k).1.trans_lt (sep k).2)
    (subexp p t hp st sml)
  have no : ¬ ∃ C : ℕ, ∀ N, ∃ k ≥ N, p k ≤ C*t k := by
    rintro ⟨C,hC⟩
    obtain ⟨N,hN⟩ := sml C
    obtain ⟨k,hk,he⟩ := hC N
    exact (hN k hk).not_ge he
  apply no
  rcases change with inc | falls
  · change ∀ k, p k ≤ p (k+1) at inc
    have ok (k) : h k = 1 ∧ p (k+1) = p k + t k :=
      (ls k).2.resolve_right (by have := inc k; omega)
    have num (k) : p (k+1) + q k = a k*p k := by rw [(ok k).2, id]
    have den (k) : q (k+1) = a k*q k := by simpa only [(ok k).1,one_mul] using hd k
    have rise (k) : p k < p (k+1) := by rw [(ok k).2]; exact Nat.lt_add_of_pos_right (ht k)
    obtain ⟨pc,windows⟩ := sieve_window p q a hq ha rp num den rise
    have diff (k) : p (k+1) - p k = t k := by rw [(ok k).2, Nat.add_sub_cancel_left]
    have cp (k) : Nat.Coprime (p k) (p (k+1)) := by
      rw [(ok k).2]
      simpa only [Nat.add_comm (t k) (p k)] using Nat.coprime_add_self_right.mpr (cop k)
    have lin (k) := linear_step (num k) (den k) (num (k+1))
    have jumps := h₁ s a p band (fun k => ⟨rise k,by rw [diff]; exact hu k,cp k⟩)
      pc lin windows (fun k => by rw [diff]; exact (sep k).2) slow
    simpa only [diff] using jumps
  · change ∀ N, ∃ k ≥ N, p (k+1) < p k at falls
    have strict (k) : p (k+1) ≠ p k := by
      have := ht k
      rcases (ls k).2 with e|e <;> omega
    have drop (k) : p (k+1) < p k → 3*p (k+1) < 2*p k := by
      rcases (ls k).2 with e|e <;> omega
    exact h₂ s a p t h band (fun k => ⟨ht k,hu k,cop k⟩) (fun k => ⟨hh k,hn k⟩)
      (fun k => residue_step (hh k) (by have := hu (k+1); omega : t (k+1) < p (k+1))
        (id k) (hn k) (hd k) (id (k+1)) rfl)
      (clean_run p t grow falls strict drop st sml) (fun k => (sep k).2) slow

theorem main : H1 → H2 → OMA.R_Erdos263_erdos_263_parts_i_R1_H2_R1.H1 := by
  intro h₁ h₂
  unfold OMA.R_Erdos263_erdos_263_parts_i_R1_H2_R1.H1
  intro r _ s D F x a g hx grow hg _ _ pos ratio
  let b (i : ℕ) := (2^(2^(s+i)) : ℕ)
  have upper := ratio.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
  have tiny := hg.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (pos.and (tiny.and upper))
  obtain ⟨L,hL,change⟩ := stable_tail (fun k => (x k).num.natAbs) N
  let I (k : ℕ) := L+k
  have hi : Tendsto I atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_left k L) tendsto_id
  have far (k) : N ≤ I k := hL.trans (Nat.le_add_right L k)
  have B (k) : (2^(2^((s+L)+k)) : ℕ) = b (I k) := by
    dsimp [b,I]
    rw [Nat.add_assoc]
  refine exclude h₁ h₂ (s+L) (x ∘ I) (a ∘ I) (g ∘ I)
    (fun k => hx (I k)) ?_ (fun _ => rfl) (grow.comp hi) (hg.comp hi)
    (fun k => (hN _ (far k)).1) (fun k => (hN _ (far k)).2.1) ?_ ?_ change
  · intro k
    change F^[I k + 1] r = F (F^[I k] r)
    exact Function.iterate_succ_apply' F (I k) r
  · simp only [B, Function.comp_apply]
    exact ratio.comp hi
  · intro k
    rw [B, Function.comp_apply]
    have hp : (0:ℝ) < b (I k) := by dsimp [b]; positivity
    exact_mod_cast (div_lt_iff₀ hp).mp (hN _ (far k)).2.2

end OMA.R_Erdos263_erdos_263_parts_i_R1_H2_R1_H1_R1

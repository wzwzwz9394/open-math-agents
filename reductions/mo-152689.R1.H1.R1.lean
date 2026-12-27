import OMAReductions.R_mo_152689_R1

-- Reduction mo-152689.R1.H1.R1 of step mo-152689.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_mo_152689_R1_H1_R1

open Polynomial Finset

/- Victor Wang, MathOverflow 152689, question 2. The finite-field
argument uses the square directions of the graph of partial sums
on each block of length p-1. Interpolating at the negatives of the
function values bounds the degree of every power through (p-1)/2.
This removes a primorial from the successive differences. -/
-- Source: https://mathoverflow.net/questions/152689
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/122897 (cyclic reduction by @UlteriorAI)

/-- Fixed, finite three-letter rigidity. The symbol values may be arbitrarily large. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℤ) (A B C : ℤ), A ≠ B → A ≠ C → B ≠ C →
    (∀ i < 48, a i = A ∨ a i = B ∨ a i = C) →
    (∀ s k : ℕ, 1 ≤ k → k ≤ 45 → s+k ≤ 48 →
      ∃ m : ℤ, (∑ i ∈ range k, a (s+i)) = (k:ℤ)*m^2) →
    ∀ i < 48, a i = a 47

/-- A normalized primitive cycle needs only one 48-letter block on an alphabet
of at most three integers. Unused letters are allowed. -/
def H2 : Prop :=
  ∃ K : ℕ, 45 ≤ K ∧ ∀ (p : ℕ), 0 < p → ∀ (b : ℕ → ℤ) (x : ℤ),
    b 0 = 0 → (∀ s, b (s+p) = b s) →
    (∀ d : ℕ, 0 < d → (∀ s, b (s+d) = b s) → p ≤ d) →
    K < (p+1)*(2*p+1)*(3*p+1) →
    (∀ s k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
      (primorial (K+1) : ℤ) * (∑ i ∈ range k, b (s+i)) = (k:ℤ)*(m^2-x^2)) →
    ∃ s : ℕ, ∃ A B C : ℤ, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      ∀ i < 48, b (s+i) = A ∨ b (s+i) = B ∨ b (s+i) = C

/-- If every secant slope is a square or zero, a repeated value forces
the whole function to be constant. -/
theorem slope_inj {p : ℕ} [Fact p.Prime] (hp : 2 < p) (f : ZMod p → ZMod p)
    (hs : ∀ x y, ∃ t, f x - f y = (x-y)*t^2) :
    Function.Injective f ∨ ∀ x, f x = f 0 := by
  by_cases inj : Function.Injective f
  · exact Or.inl inj
  right
  unfold Function.Injective at inj
  push Not at inj
  obtain ⟨a,b,he,hab⟩ := inj
  by_cases con : ∀ x, f x = f a
  · exact fun x => (con x).trans (con 0).symm
  push Not at con
  obtain ⟨c,hc⟩ := con
  obtain ⟨d,hpd⟩ := (Fact.out : p.Prime).odd_of_ne_two hp.ne'
  have hd : 0 < d := by omega
  have power (x y : ZMod p) (h : f x ≠ f y) :
      (f x - f y)^d = (x-y)^d := by
    obtain ⟨t,ht⟩ := hs x y
    have ht0 : t ≠ 0 := by
      intro hz
      apply sub_ne_zero.mpr h
      rw [ht, hz]
      simp
    rw [ht, mul_pow, ← pow_mul, show 2*d = p-1 by omega,
      ZMod.pow_card_sub_one_eq_one ht0, mul_one]
  let R := nthRootsFinset d (1 : ZMod p)
  have size : R.card ≤ d := by
    unfold R
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  -- A fixed point c outside the fiber gives an injective inverse slope on the fiber.
  have inside : (univ.filter fun x => f x = f a).card ≤ R.card := by
    apply Finset.card_le_card_of_injOn (fun x => (c-x)/(f c-f a))
    · intro x hx
      have h := (mem_filter.mp hx).2
      have pw := power c x (by rwa [h])
      rw [h] at pw
      exact (mem_nthRootsFinset hd _).mpr (by
        rw [div_pow, ← pw, div_self (pow_ne_zero _ (sub_ne_zero.mpr hc))])
    · intro x _ y _ h
      exact sub_right_inj.mp ((div_left_inj' (sub_ne_zero.mpr hc)).mp h)
  -- The ratio of the two slopes at a and b is injective off the fiber.
  have outside : (univ.filter fun x => ¬f x = f a).card ≤ R.card := by
    have nb (x : ZMod p) (hx : f x ≠ f a) : x-b ≠ 0 := by
      apply sub_ne_zero.mpr
      rintro rfl
      exact hx he.symm
    apply Finset.card_le_card_of_injOn (fun x => (x-a)/(x-b))
    · intro x hx
      have h := (mem_filter.mp hx).2
      have pw : (x-a)^d = (x-b)^d := by
        rw [← power x a h, he, power x b (by rwa [← he])]
      exact (mem_nthRootsFinset hd _).mpr (by
        rw [div_pow, pw, div_self (pow_ne_zero _ (nb x h))])
    · intro x hx y hy h
      have cross := (div_eq_div_iff (nb x (mem_filter.mp hx).2) (nb y (mem_filter.mp hy).2)).mp h
      have eq : (x-y)*(a-b) = 0 := by linear_combination cross
      exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hab))
  have total := Finset.card_filter_add_card_filter_not (s := univ) (fun x => f x = f a)
  rw [card_univ, ZMod.card] at total
  omega


theorem slope_powers {p : ℕ} [pr : Fact p.Prime] (hp : 3 ≤ p) (f : ZMod p → ZMod p)
    (inj : Function.Injective f) (hs : ∀ x y, ∃ t, f x - f y = (x-y)*t^2) :
    ∀ i : ℕ, 1 ≤ i → i ≤ (p-1)/2 →
    ∃ P : (ZMod p)[X], P.natDegree ≤ (p-1)/2 ∧ ∀ x, P.eval x = f x ^ i := by
  let d := (p-1)/2
  have hd : d < p := by unfold d; omega
  have power (x y : ZMod p) : (f x - f y)^d = (x-y)^d := by
    obtain ⟨t,ht⟩ := hs x y
    by_cases h : x = y
    · simp [h]
    have hn : t ≠ 0 := by
      intro he
      simp only [he, zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
      exact h (inj (sub_eq_zero.mp ht))
    have even : 2*d = p-1 := by
      obtain ⟨k,hk⟩ := pr.out.odd_of_ne_two (by omega)
      unfold d
      omega
    rw [ht, mul_pow, ← pow_mul, even, ZMod.pow_card_sub_one_eq_one hn, mul_one]
  let v : ZMod p → ZMod p := fun y => -f y
  have hv : Set.InjOn v (↑(univ : Finset (ZMod p)) : Set (ZMod p)) :=
    fun _ _ _ _ e => inj (neg_injective e)
  intro i _ hi
  change i ≤ d at hi
  let b : ZMod p := d.choose (d-i)
  have bn : b ≠ 0 := by
    intro he
    have hu := (ZMod.natCast_eq_zero_iff _ _).mp he
    have hf : p ∣ d.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (Nat.sub_le d i)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu _) _
    have hg : Nat.gcd p d.factorial = 1 := pr.out.coprime_factorial_of_lt hd
    rw [Nat.gcd_eq_left hf] at hg
    omega
  let a := fun y => (Lagrange.basis univ v y).coeff (d-i)
  refine ⟨C b⁻¹ * (∑ y : ZMod p, C (a y) * (X-C y)^d), ?_, ?_⟩
  · apply (natDegree_C_mul_le _ _).trans
    apply natDegree_sum_le_of_forall_le
    intro y _
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  intro x
  have interp : (X + C (f x))^d = Lagrange.interpolate univ v (fun y => (x-y)^d) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ hv
    · apply lt_of_le_of_lt degree_le_natDegree
      rw [natDegree_pow, natDegree_X_add_C, mul_one, card_univ, ZMod.card]
      exact_mod_cast hd
    · intro y _
      simpa only [v, eval_pow, eval_add, eval_X, eval_C, neg_add_eq_sub] using power x y
  have h := congrArg (fun P : (ZMod p)[X] => P.coeff (d-i)) interp
  simp only [coeff_X_add_C_pow, Nat.sub_sub_self hi, Lagrange.interpolate_apply,
    finsetSum_coeff, coeff_C_mul] at h
  simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_X]
  simp_rw [mul_comm (a _)]
  rw [← h]
  change b⁻¹ * (f x ^ i * b) = _
  field_simp

theorem affine_degree {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (f : ZMod p → ZMod p)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ (p-1)/2 → ∃ P : (ZMod p)[X],
      P.natDegree ≤ (p-1)/2 ∧ ∀ x, P.eval x = f x ^ i) :
    ∀ x, f x = f 0 + x * (f 1 - f 0) := by
  let d := (p-1)/2
  have hd : 1 ≤ d := by unfold d; omega
  have hdp : d+d < p := by unfold d; omega
  obtain ⟨P,hP,hf⟩ := h 1 le_rfl hd
  simp only [pow_one] at hf
  -- A product of two representatives has degree below the field size,
  -- so its values determine it uniquely.
  have bound (i : ℕ) (hi : i ≤ d) : (P^i).natDegree ≤ d := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨Q,hQ,hq⟩ := h (i+1) (by omega) hi
      have eq : P^i * P = Q := by
        apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
        · intro x
          simp only [id_eq, eval_mul, eval_pow, hf, hq, pow_succ]
        · rw [ZMod.card]
          have hm := natDegree_mul_le_of_le (ih (by omega)) hP
          exact max_lt (lt_of_le_of_lt hm hdp) (lt_of_le_of_lt hQ (by omega))
      rw [pow_succ, eq]
      exact hQ
  have hN := bound d le_rfl
  rw [natDegree_pow] at hN
  have hlin : P.natDegree ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ hd
    simpa only [Nat.mul_one] using hN
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hlin
  intro x
  rw [← hf x, ← hf 0, ← hf 1]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem slope_affine {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (f : ZMod p → ZMod p)
    (hs : ∀ x y, ∃ t, f x - f y = (x-y)*t^2) :
    ∀ x, f x = f 0 + x * (f 1 - f 0) := by
  rcases slope_inj hp f hs with hi | hc
  · exact affine_degree hp f (slope_powers hp f hi hs)
  intro x
  rw [hc 1, sub_self, mul_zero, add_zero, hc x]

/-- Every checked length up to K forces agreement of consecutive terms
modulo every odd prime up to K+1, with no assumption of periodicity. -/
theorem prime_gap (a : ℕ → ℤ) (K : ℕ)
    (win : ∀ s k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
        ∑ i ∈ range k, a (s+i) = k*m^2)
    (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hK : p ≤ K+1) (s : ℕ) :
    (p:ℤ) ∣ a (s+1) - a s := by
  let f (x : ZMod p) : ZMod p := ((∑ i ∈ range x.val, a (s+i) : ℤ) : ZMod p)
  have slope (x y : ZMod p) (lt : y.val < x.val) : ∃ t, f x - f y = (x-y)*t^2 := by
    have := x.val_lt
    obtain ⟨m, hm⟩ := win (s+y.val) (x.val-y.val) (by omega) (by omega)
    have h : (∑ i ∈ range x.val, a (s+i)) - (∑ i ∈ range y.val, a (s+i)) =
        ((x.val-y.val:ℕ):ℤ)*m^2 := by
      rw [← hm]
      conv_lhs =>
        lhs
        rw [← Nat.add_sub_of_le lt.le, sum_range_add]
      simp only [← Nat.add_assoc, add_sub_cancel_left]
    refine ⟨m, ?_⟩
    have h' := congrArg (fun z : ℤ => (z:ZMod p)) h
    simpa only [f, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Nat.cast_sub lt.le, ZMod.natCast_zmod_val] using h'
  have allpairs (x y : ZMod p) : ∃ t, f x - f y = (x-y)*t^2 := by
    rcases lt_trichotomy y.val x.val with l | e | l
    · exact slope x y l
    · rw [show y = x from ZMod.val_injective p e]
      exact ⟨0, by ring⟩
    · obtain ⟨m, h⟩ := slope y x l
      exact ⟨m, by linear_combination -h⟩
  have two : (2 : ZMod p).val = 2 := by
    simpa using ZMod.val_natCast_of_lt (show 2 < p from hp)
  have he := slope_affine hp f allpairs 2
  have one : (1 : ZMod p).val = 1 := ZMod.val_one _
  simp [f, two, one, sum_range_succ] at he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub]
  linear_combination he


theorem primorial_step (a : ℕ → ℤ) (K : ℕ) (hK : 2 ≤ K)
    (win : ∀ s k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ, ∑ i ∈ range k, a (s+i) = k*m^2)
    (s : ℕ) : (primorial (K+1) : ℤ) ∣ a (s+1) - a s := by
  rw [Int.natCast_dvd, primorial_eq_prod_primesLE]
  apply prod_primes_dvd _ (fun q hq => (Nat.mem_primesLE.mp hq).2.prime)
  intro p hp
  rw [← Int.natCast_dvd]
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
  rcases pr.eq_two_or_odd with rfl | ho
  · obtain ⟨m,hm⟩ := win s 2 (by decide) hK
    simp [sum_range_succ] at hm
    exact ⟨m^2 - a s, by push_cast; linarith⟩
  have : Fact p.Prime := ⟨pr⟩
  have := pr.two_le
  exact prime_gap a K win p (by omega) le s

theorem primorial_all (a : ℕ → ℤ) (K : ℕ) (hK : 2 ≤ K)
    (win : ∀ s k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ, ∑ i ∈ range k, a (s+i) = k*m^2)
    (n : ℕ) : (primorial (K+1) : ℤ) ∣ a n - a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simpa only [sub_add_sub_cancel] using dvd_add (primorial_step a K hK win n) ih


theorem main : H1 → H2 → OMA.R_mo_152689_R1.H1 := by
  intro small normalized
  obtain ⟨K,hK,step⟩ := normalized
  refine ⟨K, ?_⟩
  intro p hp w minimal long windows
  let a (n : ℕ) := w ⟨n%p, Nat.mod_lt _ hp⟩
  have per (n : ℕ) : a (n+p) = a n := by simp [a]
  obtain ⟨x,hx⟩ := windows 0 1 le_rfl (by omega)
  change ∑ i ∈ range 1, a (0+i) = (1:ℕ)*x^2 at hx
  simp at hx
  let D : ℤ := primorial (K+1)
  have dn : D ≠ 0 := by
    have := primorial_pos (K+1)
    dsimp only [D]
    exact_mod_cast this.ne'
  choose b hb using (show ∀ n, D ∣ a n - a 0 from
    primorial_all a K (by omega) windows)
  have rep (n : ℕ) : a n = D*b n+x^2 := by rw [← hx, ← hb]; ring
  have eq (m n : ℕ) : b m = b n ↔ a m = a n := by
    rw [rep m, rep n, add_left_inj, mul_right_inj' dn]
  have zero : b 0 = 0 := by
    have h := hb 0
    rw [sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left dn
  have scaled (s k : ℕ) (lo : 1 ≤ k) (hi : k ≤ K) :
      ∃ m : ℤ, D * (∑ i ∈ range k, b (s+i)) = (k:ℤ)*(m^2-x^2) := by
    obtain ⟨m,hm⟩ := windows s k lo hi
    change ∑ i ∈ range k, a (s+i) = (k:ℤ)*m^2 at hm
    simp_rw [rep] at hm
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hm
    exact ⟨m, by linear_combination hm⟩
  obtain ⟨s,A,B,C,h1,h2,h3,pal⟩ := step p hp b x zero (fun n => (eq _ _).mpr (per n))
    (fun d hd h => minimal d hd (fun t => (eq _ _).mp (h t))) long scaled
  have block := small (fun i => a (s+i)) (D*A+x^2) (D*B+x^2) (D*C+x^2)
  have diff (u v : ℤ) (hu : u ≠ v) : D*u+x^2 ≠ D*v+x^2 :=
    fun e => hu (mul_left_cancel₀ dn (add_right_cancel e))
  have flat := block (diff _ _ h1) (diff _ _ h2) (diff _ _ h3)
    (by
      intro i hi
      rw [rep]
      rcases pal i hi with e|e|e
      · exact Or.inl (by rw [e])
      · exact Or.inr (Or.inl (by rw [e]))
      · exact Or.inr (Or.inr (by rw [e])))
    (by
      intro t k h ht _
      obtain ⟨m,hm⟩ := windows (s+t) k h (by omega)
      exact ⟨m, by simpa only [← Nat.add_assoc, a] using hm⟩)
  exact ⟨s,a (s+47),a (s+47),fun i hi => Or.inl (flat i (by omega))⟩

end OMA.R_mo_152689_R1_H1_R1

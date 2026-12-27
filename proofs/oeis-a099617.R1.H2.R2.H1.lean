import OMAReductions.R_oeis_a099617_R1_H2_R2

-- Credit: @thematthewdunlop-cpu

/-!
The odd derivatives of sec + tan, signed by (-1)^(n/2), have odd
binomial transform 1. The alternating moments have odd binomial
transform -1 by telescoping. The triangle has diagonal 1, even
over ZMod q for arbitrary odd q, so the sequences are negatives.
-/

open Filter Topology Finset
open OMA.S_oeis_a099617

namespace OddZigzagMoments

-- The calculus for the defining recurrence comes from the parent reduction by @IvanWest33.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/176d3672885639b89e4c660b8e6de83dbaae6600/reductions/oeis-a099617.R1.lean#L13-L14 (via LTS Wiki)
private lemma cos_ne_zero_eventually : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x ≠ 0 :=
  Real.continuous_cos.continuousAt.eventually_ne (by simp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/176d3672885639b89e4c660b8e6de83dbaae6600/reductions/oeis-a099617.R1.lean#L16-L23 (via LTS Wiki)
private lemma one_sub_sin_ne_zero_of_cos_ne_zero {x : ℝ} (hc : Real.cos x ≠ 0) :
    1 - Real.sin x ≠ 0 := by
  intro h
  have h1 : Real.sin x = 1 := by linarith
  have h2 := Real.sin_sq_add_cos_sq x
  rw [h1] at h2
  have : Real.cos x ^ 2 = 0 := by linarith
  exact hc (sq_eq_zero_iff.mp this)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/176d3672885639b89e4c660b8e6de83dbaae6600/reductions/oeis-a099617.R1.lean#L25-L36 (via LTS Wiki)
private lemma hasDerivAt_secPlusTan {x : ℝ} (hc : Real.cos x ≠ 0) :
    HasDerivAt OMA.S_oeis_a099617.secPlusTan ((1 - Real.sin x)⁻¹) x := by
  have h1 : HasDerivAt (fun y => (Real.cos y)⁻¹) (-(-Real.sin x) / Real.cos x ^ 2) x :=
    (Real.hasDerivAt_cos x).inv hc
  have h2 : HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := Real.hasDerivAt_tan hc
  have h3 := h1.add h2
  have hsub : 1 - Real.sin x ≠ 0 := one_sub_sin_ne_zero_of_cos_ne_zero hc
  have heq : -(-Real.sin x) / Real.cos x ^ 2 + 1 / Real.cos x ^ 2 = (1 - Real.sin x)⁻¹ := by
    field_simp [hc, hsub]
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [heq] at h3
  exact h3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/176d3672885639b89e4c660b8e6de83dbaae6600/reductions/oeis-a099617.R1.lean#L45-L52 (via LTS Wiki)
private lemma two_mul_deriv_secPlusTan_eventuallyEq :
    (fun x => (2 : ℝ) * deriv OMA.S_oeis_a099617.secPlusTan x) =ᶠ[𝓝 (0 : ℝ)]
      fun x => 1 + OMA.S_oeis_a099617.secPlusTan x * OMA.S_oeis_a099617.secPlusTan x := by
  filter_upwards [cos_ne_zero_eventually] with x hc
  rw [(hasDerivAt_secPlusTan hc).deriv, OMA.S_oeis_a099617.secPlusTan, Real.tan_eq_sin_div_cos]
  have hsub : 1 - Real.sin x ≠ 0 := one_sub_sin_ne_zero_of_cos_ne_zero hc
  field_simp [hc, hsub]
  nlinarith [Real.sin_sq_add_cos_sq x]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/176d3672885639b89e4c660b8e6de83dbaae6600/reductions/oeis-a099617.R1.lean#L54-L66 (via LTS Wiki)
private lemma contDiffAt_secPlusTan (n : ℕ∞) :
    ContDiffAt ℝ n OMA.S_oeis_a099617.secPlusTan 0 := by
  have hcos : ContDiffAt ℝ n Real.cos 0 := Real.contDiff_cos.contDiffAt
  have hsin : ContDiffAt ℝ n Real.sin 0 := Real.contDiff_sin.contDiffAt
  have hne : Real.cos 0 ≠ 0 := by simp
  have h1 : ContDiffAt ℝ n (fun x => (Real.cos x)⁻¹) 0 := hcos.inv hne
  have h2 : ContDiffAt ℝ n (fun x => Real.sin x / Real.cos x) 0 := hsin.div hcos hne
  have h3 := h1.add h2
  have heq : OMA.S_oeis_a099617.secPlusTan = fun x => (Real.cos x)⁻¹ + Real.sin x / Real.cos x := by
    ext x
    simp [OMA.S_oeis_a099617.secPlusTan, Real.tan_eq_sin_div_cos]
  rw [heq]
  exact h3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/176d3672885639b89e4c660b8e6de83dbaae6600/reductions/oeis-a099617.R1.lean#L76-L78 (via LTS Wiki)
private lemma iteratedDeriv_secPlusTan_zero :
    iteratedDeriv 0 OMA.S_oeis_a099617.secPlusTan 0 = 1 := by
  simp [OMA.S_oeis_a099617.secPlusTan]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/176d3672885639b89e4c660b8e6de83dbaae6600/reductions/oeis-a099617.R1.lean#L80-L83 (via LTS Wiki)
private lemma iteratedDeriv_secPlusTan_one :
    iteratedDeriv 1 OMA.S_oeis_a099617.secPlusTan 0 = 1 := by
  rw [iteratedDeriv_one, (hasDerivAt_secPlusTan (by simp)).deriv]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/176d3672885639b89e4c660b8e6de83dbaae6600/reductions/oeis-a099617.R1.lean#L85-L121 (via LTS Wiki)
private lemma iteratedDeriv_secPlusTan_rec (m : ℕ) (hm : 1 ≤ m) :
    2 * iteratedDeriv (m + 1) OMA.S_oeis_a099617.secPlusTan 0 =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * iteratedDeriv j OMA.S_oeis_a099617.secPlusTan 0 *
          iteratedDeriv (m - j) OMA.S_oeis_a099617.secPlusTan 0 := by
  have hL :
      iteratedDeriv m (fun x => (2 : ℝ) * deriv OMA.S_oeis_a099617.secPlusTan x) 0 =
        2 * iteratedDeriv (m + 1) OMA.S_oeis_a099617.secPlusTan 0 := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_succ']
  have hEq :
      iteratedDeriv m (fun x => (2 : ℝ) * deriv OMA.S_oeis_a099617.secPlusTan x) 0 =
        iteratedDeriv m
          (fun x => 1 + OMA.S_oeis_a099617.secPlusTan x * OMA.S_oeis_a099617.secPlusTan x) 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq m two_mul_deriv_secPlusTan_eventuallyEq
  have hCD : ContDiffAt ℝ m OMA.S_oeis_a099617.secPlusTan 0 := contDiffAt_secPlusTan m
  have hCDmul : ContDiffAt ℝ m
      (fun x => OMA.S_oeis_a099617.secPlusTan x * OMA.S_oeis_a099617.secPlusTan x) 0 :=
    hCD.mul hCD
  have hR :
      iteratedDeriv m
          (fun x => 1 + OMA.S_oeis_a099617.secPlusTan x * OMA.S_oeis_a099617.secPlusTan x) 0 =
        iteratedDeriv m (fun _ : ℝ => (1 : ℝ)) 0 +
          iteratedDeriv m
            (fun x => OMA.S_oeis_a099617.secPlusTan x * OMA.S_oeis_a099617.secPlusTan x) 0 :=
    iteratedDeriv_add (contDiffAt_const) hCDmul
  have hC : iteratedDeriv m (fun _ : ℝ => (1 : ℝ)) 0 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [iteratedDeriv_succ']
    simp
  have hMul :
      iteratedDeriv m
          (fun x => OMA.S_oeis_a099617.secPlusTan x * OMA.S_oeis_a099617.secPlusTan x) 0 =
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * iteratedDeriv j OMA.S_oeis_a099617.secPlusTan 0 *
            iteratedDeriv (m - j) OMA.S_oeis_a099617.secPlusTan 0 := by
    exact iteratedDeriv_fun_mul hCD hCD
  rw [← hL, hEq, hR, hC, zero_add, hMul]

private lemma derivative_eq (E : ℕ → ℕ) (h0 : E 0 = 1) (h1 : E 1 = 1)
    (recE : ∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ range (m + 1), m.choose j * E j * E (m - j))
    (n : ℕ) : iteratedDeriv n secPlusTan 0 = (E n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [h0, Nat.cast_one, iteratedDeriv_secPlusTan_zero]
    | 1 => rw [h1, Nat.cast_one, iteratedDeriv_secPlusTan_one]
    | k + 2 =>
      let m := k+1
      have hc := congrArg (fun a : ℕ => (a : ℝ)) (recE m (Nat.succ_pos k))
      push_cast at hc
      apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      rw [iteratedDeriv_secPlusTan_rec m (Nat.succ_pos k), hc]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [ih j hj', ih (m-j) (by omega)]

private lemma cos_at_zero (d : ℕ) :
    iteratedDeriv d Real.cos 0 = if Even d then (-1 : ℝ)^(d/2) else 0 := by
  by_cases hd : Even d
  · rw [if_pos hd, show d = 2*(d/2) by rw [Nat.mul_div_cancel' hd.two_dvd]]
    simp [Real.iteratedDeriv_even_cos]
  · rw [if_neg hd]
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hd
    simp

private lemma signed_identity (E : ℕ → ℕ) (n : ℕ) (hn : Odd n)
    (he : (∑ i ∈ range (n+1), (n.choose i : ℝ) * (E i : ℝ) *
      (if Even (n-i) then (-1 : ℝ)^((n-i)/2) else 0)) = (-1 : ℝ)^(n/2)) :
    (∑ i ∈ range (n+1), if Odd i then
      (n.choose i : ℝ) * ((-1 : ℝ)^(i/2) * E i) else 0) = 1 := by
  have hn' : n % 2 = 1 := Nat.odd_iff.mp hn
  have hsign (j : ℕ) : (-1 : ℝ)^j * (-1 : ℝ)^j = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have he' := congrArg (fun a => (-1 : ℝ)^(n/2) * a) he
  rw [hsign, mul_sum] at he'
  refine Eq.trans (sum_congr rfl ?_) he'
  intro i hi
  have := mem_range.mp hi
  simp only [Nat.even_iff, Nat.odd_iff]
  split_ifs with hi' hd
  · have eq : n/2 = i/2 + (n-i)/2 := by omega
    rw [eq, pow_add]
    linear_combination -(n.choose i : ℝ) * (-1 : ℝ)^(i/2) * E i * hsign ((n-i)/2)
  · omega
  · omega
  · simp

/-- Differentiate (sec + tan) cos = 1 + sin and extract the odd part. -/
private lemma real_sum (E : ℕ → ℕ)
    (hE : ∀ i, iteratedDeriv i secPlusTan 0 = (E i : ℝ)) (n : ℕ) (hn : Odd n) :
    (∑ i ∈ range (n+1), if Odd i then
      (n.choose i : ℝ) * ((-1 : ℝ)^(i/2) * E i) else 0) = 1 := by
  have h : (fun x => secPlusTan x * Real.cos x) =ᶠ[𝓝 (0 : ℝ)]
      fun x => 1 + Real.sin x := by
    filter_upwards [cos_ne_zero_eventually] with x hx
    rw [secPlusTan, Real.tan_eq_sin_div_cos, add_mul, inv_mul_cancel₀ hx, div_mul_cancel₀ _ hx]
  have he := Filter.EventuallyEq.iteratedDeriv_eq n h
  have hn' : n % 2 = 1 := Nat.odd_iff.mp hn
  have hs : iteratedDeriv n Real.sin 0 = (-1 : ℝ)^(n/2) := by
    obtain ⟨a, rfl⟩ := hn
    rw [Real.iteratedDeriv_odd_sin, show (2*a+1)/2 = a by omega]
    simp
  have hc : ContDiffAt ℝ n Real.cos 0 := Real.contDiff_cos.contDiffAt
  rw [iteratedDeriv_fun_mul (contDiffAt_secPlusTan n) hc,
    iteratedDeriv_const_add (by omega : 0 < n), hs] at he
  apply signed_identity E n hn
  simpa only [hE, cos_at_zero] using he

private lemma cast_sum (E : ℕ → ℕ)
    (hE : ∀ i, iteratedDeriv i secPlusTan 0 = (E i : ℝ))
    {R : Type*} [CommRing R] (n : ℕ) (hn : Odd n) :
    (∑ i ∈ range (n+1), if Odd i then (n.choose i : R) * ((-1 : R)^(i/2) * E i) else 0) = 1 := by
  have hz : (∑ i ∈ range (n+1), if Odd i then
      (n.choose i : ℤ) * ((-1 : ℤ)^(i/2) * E i) else 0) = 1 := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_sum, Int.cast_one, ← real_sum E hE n hn]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : Odd i <;> simp [hi]
  have hc := congrArg (fun z : ℤ => (z : R)) hz
  rw [Int.cast_sum, Int.cast_one] at hc
  refine Eq.trans (sum_congr rfl ?_) hc
  intro i _
  by_cases hi : Odd i <;> simp [hi]

private lemma odd_expansion {R : Type*} [CommRing R] (n : ℕ) (hn : Odd n) (x : R) :
    (x+1)^n + (x-1)^n = 2 * ∑ i ∈ range (n+1),
      if Odd i then (n.choose i : R) * x^i else 0 := by
  rw [add_pow, sub_pow, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : Odd i
  · rw [if_pos hi, (hi.add_odd hn).neg_one_pow, one_pow]
    ring
  · rw [if_neg hi, ((Nat.not_odd_iff_even.mp hi).add_odd hn).neg_one_pow, one_pow]
    ring

private def moment (q n : ℕ) : ZMod q :=
  ∑ j ∈ range q, (-1 : ZMod q)^j * (2 * (j : ZMod q))^n

/-- Adjacent values of (2j-1)^n cancel, including across the modulus. -/
private lemma moment_sum (q n : ℕ) (hq : Odd q) (hn : Odd n) :
    (∑ i ∈ range (n+1), if Odd i then (n.choose i : ZMod q) * moment q i else 0) = -1 := by
  have hu : IsUnit (2 : ZMod q) := by
    simpa using (ZMod.isUnit_iff_coprime 2 q).mpr hq.coprime_two_left
  apply hu.mul_left_cancel
  let f (j : ℕ) := (-1 : ZMod q)^j * (2 * (j : ZMod q) - 1)^n
  calc
    _ = 2 * ∑ i ∈ range (n+1), ∑ j ∈ range q, (-1 : ZMod q)^j *
        (if Odd i then (n.choose i : ZMod q) * (2 * (j : ZMod q))^i else 0) := by
      congr 1
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : Odd i
      · simp only [if_pos hi, moment, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        ring
      · simp [hi]
    _ = ∑ j ∈ range q, (f j - f (j+1)) := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, mul_left_comm, ← odd_expansion n hn]
      dsimp only [f]
      rw [pow_succ, Nat.cast_succ,
        show 2 * ((j : ZMod q) + 1) - 1 = 2 * (j : ZMod q) + 1 by ring]
      ring
    _ = _ := by
      rw [sum_range_sub']
      simp only [f, pow_zero, Nat.cast_zero, mul_zero, zero_sub, hn.neg_one_pow,
        hq.neg_one_pow, ZMod.natCast_self]
      ring

/-- Uniqueness for the odd triangular system does not require a field. -/
private lemma triangular {R : Type*} [CommRing R] (a b : ℕ → R)
    (ha : ∀ n : ℕ, Odd n →
      (∑ i ∈ range (n+1), if Odd i then (n.choose i : R) * a i else 0) = 1)
    (hb : ∀ n : ℕ, Odd n →
      (∑ i ∈ range (n+1), if Odd i then (n.choose i : R) * b i else 0) = -1)
    (n : ℕ) (hn : Odd n) : a n + b n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := congrArg₂ (· + ·) (ha n hn) (hb n hn)
    rw [← sum_add_distrib, add_neg_cancel, sum_range_succ] at he
    have hs : (∑ i ∈ range n, ((if Odd i then (n.choose i : R) * a i else 0) +
        (if Odd i then (n.choose i : R) * b i else 0))) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      by_cases ho : Odd i
      · rw [if_pos ho, if_pos ho, ← mul_add, ih i (mem_range.mp hi) ho, mul_zero]
      · simp [ho]
    rw [hs, zero_add, if_pos hn, if_pos hn, Nat.choose_self, Nat.cast_one, one_mul, one_mul] at he
    exact he

end OddZigzagMoments

open OddZigzagMoments

theorem OMA.solution : OMA.R_oeis_a099617_R1_H2_R2.H1 := by
  intro E h0 h1 recE n q hn hq
  have he := triangular (fun i => (-1 : ZMod q)^(i/2) * E i) (moment q)
    (cast_sum E (derivative_eq E h0 h1 recE)) (fun j hj => moment_sum q j hq hj) n hn
  change q ∣ E n ↔ moment q n = 0
  rw [← ZMod.natCast_eq_zero_iff, ← neg_one_pow_mul_eq_zero_iff (n := n/2)]
  exact ⟨fun ha => by rw [ha, zero_add] at he; exact he,
         fun hb => by rw [hb, add_zero] at he; exact he⟩

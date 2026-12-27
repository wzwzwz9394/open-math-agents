import OMAReductions.R_oeis_a290740_R1_H2_R1

-- Reduction oeis-a290740.R1.H2.R1.H1.R1 of step oeis-a290740.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a290740_R1_H2_R1_H1_R1

open Finset


lemma sum_invert (X : ℕ) (f g : ℕ → ℚ)
    (h : ∀ d : ℕ, Odd d → (∑ i ∈ d.divisors, f i) = g d) :
    (∑ d ∈ (Icc 1 X).filter Odd, f d) =
      ∑ d ∈ (Icc 1 X).filter Odd, g d *
        (∑ k ∈ (Icc 1 (X / d)).filter Odd, ((ArithmeticFunction.moebius k : ℤ) : ℚ)) := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := f) (g := g) {d | Odd d} (fun _ _ hd hn => Odd.of_dvd_nat hn hd)).mp
      (fun d _ ho => h d ho)
  calc
    _ = ∑ n ∈ (Icc 1 X).filter Odd, ∑ p ∈ n.divisorsAntidiagonal,
        ((ArithmeticFunction.moebius p.1 : ℤ) : ℚ) * g p.2 := by
      apply sum_congr rfl
      intro n hn
      have ho := (mem_filter.mp hn).2
      exact (hinv n ho.pos ho).symm
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun p _ => ⟨p.2.2, p.2.1⟩)
        (fun p _ => ⟨p.2 * p.1, p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨n, k, d⟩ hp
        simp only [mem_sigma, mem_filter, mem_Icc, Nat.mem_divisorsAntidiagonal] at hp ⊢
        obtain ⟨⟨⟨_, hle⟩, ho⟩, rfl, _⟩ := hp
        obtain ⟨hk, hd⟩ := Nat.odd_mul.mp ho
        exact ⟨⟨⟨hd.pos, (Nat.le_mul_of_pos_left d hk.pos).trans hle⟩, hd⟩,
          ⟨hk.pos, (Nat.le_div_iff_mul_le hd.pos).mpr hle⟩, hk⟩
      · rintro ⟨d, k⟩ hp
        simp only [mem_sigma, mem_filter, mem_Icc, Nat.mem_divisorsAntidiagonal] at hp ⊢
        obtain ⟨⟨_, hd⟩, ⟨_, hle⟩, hk⟩ := hp
        have hpos := (hk.mul hd).pos
        exact ⟨⟨⟨hpos, (Nat.le_div_iff_mul_le hd.pos).mp hle⟩, hk.mul hd⟩, True.intro, hpos.ne'⟩
      · rintro ⟨n, k, d⟩ hp
        have he : k*d = n := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hp).2).1
        subst n
        rfl
      · intro p _
        rfl
      · intro p _
        exact mul_comm _ _


-- Integer box check inspired by @Cameron-Lyons in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a290740.R1.H2.R1.lean#L428-L442
/- A lower bound for the triangular count suffices, so only the first
few triangular numbers in each coordinate are needed for the check. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma box_check : ∀ v : Fin 60,
    let n := v.val + 22
    let X := Nat.sqrt (4*n-1)
    let R := fun d : ℕ => (((range d).filter (fun k => d ∣ 2*n+1+k*(k+1))).card : ℤ)
    let r := range 11
    let T := ((r ×ˢ (r ×ˢ r)).filter (fun p =>
      p.1*(p.1+1)/2 + p.2.1*(p.2.1+1)/2 + p.2.2*(p.2.2+1)/2 = n)).card
    7 * (∑ d ∈ (Icc 1 X).filter Odd, R d *
      (∑ k ∈ (Icc 1 (X / d)).filter Odd, ArithmeticFunction.moebius k)) ≤ 2 * (T : ℤ) := by
  decide +kernel

lemma small_bound (n : ℕ) (hn : 22 ≤ n) (hu : n ≤ 81) :
    let X := Nat.sqrt (4*n-1)
    let R := fun d : ℕ => (((range d).filter (fun k => d ∣ 2*n+1+k*(k+1))).card : ℚ)
    let T := ((range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))).filter (fun p =>
      p.1*(p.1+1)/2 + p.2.1*(p.2.1+1)/2 + p.2.2*(p.2.2+1)/2 = n)).card
    7 * (∑ d ∈ (Icc 1 X).filter Odd, R d *
      (∑ k ∈ (Icc 1 (X / d)).filter Odd, ((ArithmeticFunction.moebius k : ℤ) : ℚ))) ≤
      2 * (T : ℚ) := by
  intro X R T
  let r := range 11
  let U := ((r ×ˢ (r ×ˢ r)).filter (fun p =>
    p.1*(p.1+1)/2 + p.2.1*(p.2.1+1)/2 + p.2.2*(p.2.2+1)/2 = n)).card
  have sub : U ≤ T := by
    apply card_le_card
    intro p hp
    simp only [r, mem_filter, mem_product, mem_range] at hp ⊢
    exact ⟨⟨by omega, by omega, by omega⟩, hp.2⟩
  have chk := box_check ⟨n-22, by omega⟩
  dsimp only at chk
  rw [Nat.sub_add_cancel hn] at chk
  have hq := (Int.cast_le (R := ℚ)).mpr chk
  push_cast at hq
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sub) (by norm_num))
  exact hq


-- The state carries the current integer sum and checks all earlier prefixes.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma short_sign (q : ℕ) (hl : 7 ≤ q) (hu : q ≤ 1999) :
    (∑ k ∈ (Icc 1 q).filter Odd, ((ArithmeticFunction.moebius k : ℤ) : ℚ)) ≤ -2 := by
  let P := Nat.rec (motive := fun _ => ℤ × Bool) (0, true) (fun n s =>
    let t := s.1 + if Odd (n+1) then ArithmeticFunction.moebius (n+1) else 0
    (t, s.2 && decide (7 ≤ n+1 → t ≤ -2)))
  have checked : (P 1999).2 = true := by
    unfold P
    decide +kernel
  have aux (n : ℕ) :
      (P n).1 = ∑ k ∈ (Icc 1 n).filter Odd, ArithmeticFunction.moebius k ∧
      ((P n).2 = true → ∀ j ≤ n, 7 ≤ j →
        (∑ k ∈ (Icc 1 j).filter Odd, ArithmeticFunction.moebius k) ≤ -2) := by
    induction n with
    | zero =>
      refine ⟨by simp [P], ?_⟩
      intro _ j hj h5
      omega
    | succ n ih =>
      let t := (P n).1 + if Odd (n+1) then ArithmeticFunction.moebius (n+1) else 0
      have eqn : P (n+1) = (t, (P n).2 && decide (7 ≤ n+1 → t ≤ -2)) := rfl
      have step : (∑ k ∈ (Icc 1 (n+1)).filter Odd, ArithmeticFunction.moebius k) = t := by
        unfold t
        rw [ih.1]
        simp only [sum_filter, le_add_iff_nonneg_left, _root_.zero_le, sum_Icc_succ_top]
      rw [eqn]
      refine ⟨step.symm, ?_⟩
      intro he j hj h5
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      rcases eq_or_lt_of_le hj with rfl | hlt
      · rw [step]
        exact he.2 h5
      · exact ih.2 he.1 j (by omega) h5
  have hq := (Int.cast_le (R := ℚ)).mpr ((aux 1999).2 checked q hu hl)
  push_cast at hq
  exact hq


-- Exactly the positive odd indices through sqrt (4*n-1) occur.
lemma index_cut (n m : ℕ) (hn : 0 < n) :
    2*m+1 ≤ Nat.sqrt (4*n-1) ↔ m*(m+1) < n := by
  rw [Nat.le_sqrt, show (2*m+1)*(2*m+1) = 4*(m*(m+1))+1 by ring]
  omega

lemma reindex_odd (n : ℕ) (hn : 0 < n) (f : ℕ → ℚ) :
    (∑ m ∈ (range (n+1)).filter (fun m => m*(m+1) < n), f (2*m+1)) =
      ∑ d ∈ (Icc 1 (Nat.sqrt (4*n-1))).filter Odd, f d := by
  refine sum_bij (fun m _ => 2*m+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
      (index_cut n m hn).mpr (mem_filter.mp hm).2⟩, ⟨m, rfl⟩⟩
  · intro m _ j _ h
    omega
  · intro d hd
    obtain ⟨hs, m, rfl⟩ := mem_filter.mp hd
    have h := (index_cut n m hn).mp (mem_Icc.mp hs).2
    refine ⟨m, mem_filter.mpr ⟨mem_range.mpr ?_, h⟩, rfl⟩
    nlinarith

-- The break points of the first four odd Möbius coefficients are 1,3,5,7.
lemma first_weights (q : ℕ) (hq : 1 ≤ q) :
    let M := (fun q : ℕ => ∑ k ∈ (Icc 1 q).filter Odd, ((ArithmeticFunction.moebius k : ℤ) : ℚ))
    M q = 1 - (if 3 ≤ q then 1 else 0) - (if 5 ≤ q then 1 else 0) -
      (if 7 ≤ q then 1 else 0) + (if 7 ≤ q then M q + 2 else 0) := by
  intro M
  by_cases h : 7 ≤ q
  · simp only [if_pos h, if_pos (show 3 ≤ q by omega), if_pos (show 5 ≤ q by omega)]
    ring
  have htab : ∀ i : Fin 6,
      (∑ k ∈ (Icc 1 (i.val+1)).filter Odd, ArithmeticFunction.moebius k) =
        (1 : ℤ) - (if 3 ≤ i.val+1 then 1 else 0) -
          (if 5 ≤ i.val+1 then 1 else 0) := by decide +kernel
  have he := htab ⟨q-1, by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel hq] at he
  have hh := congrArg (fun z : ℤ => (z : ℚ)) he
  push_cast at hh
  simp only [if_neg h, sub_zero, add_zero]
  exact hh

lemma dilate_sum (X a : ℕ) (ha : 0 < a) (F : ℕ → ℚ) :
    (∑ d ∈ (Icc 1 X).filter Odd, if a*d ≤ X then F d else 0) =
      ∑ d ∈ (Icc 1 (X/a)).filter Odd, F d := by
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le ha, mul_comm d a]
  have hd : d ≤ a*d := Nat.le_mul_of_pos_left _ ha
  constructor
  · rintro ⟨⟨⟨hl, _⟩, ho⟩, hp⟩
    exact ⟨⟨hl, hp⟩, ho⟩
  · rintro ⟨⟨hl, hp⟩, ho⟩
    exact ⟨⟨⟨hl, hd.trans hp⟩, ho⟩, hp⟩

lemma four_scales (X : ℕ) (R : ℕ → ℚ) :
    let M := (fun q : ℕ => ∑ k ∈ (Icc 1 q).filter Odd, ((ArithmeticFunction.moebius k : ℤ) : ℚ))
    let P := (fun a : ℕ => ∑ d ∈ (Icc 1 (X/a)).filter Odd, R d)
    (∑ d ∈ (Icc 1 X).filter Odd, R d * M (X/d)) =
    P 1 - P 3 - P 5 - P 7 +
      ∑ d ∈ (Icc 1 (X/7)).filter Odd, R d * (M (X/d)+2) := by
  intro M P
  let S := (Icc 1 X).filter Odd
  have row (d : ℕ) (hd : d ∈ S) :
      R d * M (X/d) = R d - (if 3*d ≤ X then R d else 0) -
        (if 5*d ≤ X then R d else 0) - (if 7*d ≤ X then R d else 0) +
        (if 7*d ≤ X then R d * (M (X/d)+2) else 0) := by
    obtain ⟨hd1, hdX⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hq : 1 ≤ X/d := (Nat.le_div_iff_mul_le hd1).mpr (by simpa using hdX)
    have w := first_weights (X/d) hq
    dsimp only at w
    simp only [Nat.le_div_iff_mul_le hd1] at w
    unfold M
    conv_lhs => rw [w]
    simp only [mul_add, mul_sub, mul_ite, mul_one, mul_zero]
  rw [sum_congr (s₂ := S) rfl row, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    sum_sub_distrib]
  unfold S P
  rw [dilate_sum X 3 (by decide) R, dilate_sum X 5 (by decide) R,
    dilate_sum X 7 (by decide) R,
    dilate_sum X 7 (by decide) (fun d => R d * (M (X/d)+2)), Nat.div_one]

lemma unit_and_tail (X : ℕ) (hX : 7 ≤ X) (R : ℕ → ℚ) (hR : R 1 = 1) :
    let M := (fun q : ℕ => ∑ k ∈ (Icc 1 q).filter Odd, ((ArithmeticFunction.moebius k : ℤ) : ℚ))
    let P := (fun a : ℕ => ∑ d ∈ (Icc 1 (X/a)).filter Odd, R d)
    (∑ d ∈ (Icc 1 X).filter Odd, R d * M (X/d)) =
      P 1 - P 3 - P 5 - P 7 + M X + 2 +
        ∑ d ∈ (Icc 3 (X/7)).filter Odd, R d * (M (X/d)+2) := by
  intro M P
  let S := (Icc 1 (X/7)).filter Odd
  have h1 : 1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, by decide⟩
  have he : S.erase 1 = (Icc 3 (X/7)).filter Odd := by
    ext d
    simp only [S, mem_erase, mem_filter, mem_Icc, Nat.odd_iff]
    omega
  have hv := four_scales X R
  change _ = P 1 - P 3 - P 5 - P 7 + ∑ d ∈ S, R d * (M (X/d) + 2) at hv
  rw [← add_sum_erase _ _ h1, he, hR, one_mul, Nat.div_one] at hv
  rw [hv]
  ring

lemma initial_tail (n : ℕ) (hn : n ≤ 9000000) (R : ℕ → ℚ) (hR : ∀ d, 0 ≤ R d) :
    let X := Nat.sqrt (4*n-1)
    let M := (fun q : ℕ => ∑ k ∈ (Icc 1 q).filter Odd, ((ArithmeticFunction.moebius k : ℤ) : ℚ))
    (∑ d ∈ (Icc 3 (X/7)).filter Odd, R d * (M (X/d)+2)) ≤ 0 := by
  intro X M
  have hx : X < 6000 := by
    apply lt_of_not_ge
    intro h
    have ht := Nat.le_sqrt.mp (show 6000 ≤ Nat.sqrt (4*n-1) from h)
    omega
  apply sum_nonpos
  intro d hd
  obtain ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have hpos : 0 < d := by omega
  have h7 : 7 ≤ X/d := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  have hcap : X/d < 2000 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
  have hsign : M (X/d) ≤ -2 := short_sign _ h7 (by omega)
  exact mul_nonpos_of_nonneg_of_nonpos (hR d) (by linarith)

-- A comparison with four unweighted counts of quadratic congruences.
def H1 : Prop :=
  ∀ n : ℕ, 81 < n →
    let tr := fun j : ℕ => j*(j+1)/2
    let r := range (n+1)
    let T := ((r ×ˢ (r ×ˢ r)).filter
      (fun p => tr p.1 + tr p.2.1 + tr p.2.2 = n)).card
    let X := Nat.sqrt (4*n-1)
    let R := (fun d : ℕ => (((range d).filter (fun k => d ∣ 2*n+1+k*(k+1))).card : ℚ))
    let P := (fun a : ℕ => ∑ d ∈ (Icc 1 (X/a)).filter Odd, R d)
    let M := (fun q : ℕ => ∑ k ∈ (Icc 1 q).filter Odd, ((ArithmeticFunction.moebius k : ℤ) : ℚ))
    7 * (P 1 - P 3 - P 5 - P 7 + M X + 2) ≤ 2 * (T : ℚ)

-- A weighted mean estimate on just the small moduli greater than one.
def H2 : Prop :=
  ∀ n : ℕ, 9000000 < n →
    let X := Nat.sqrt (4*n-1)
    let R := (fun d : ℕ => (((range d).filter (fun k => d ∣ 2*n+1+k*(k+1))).card : ℚ))
    let M := (fun q : ℕ => ∑ k ∈ (Icc 1 q).filter Odd, ((ArithmeticFunction.moebius k : ℤ) : ℚ))
    (∑ d ∈ (Icc 3 (X/7)).filter Odd, R d * (M (X/d)+2)) ≤ 0

theorem main : H1 → H2 → OMA.R_oeis_a290740_R1_H2_R1.H1 := by
  intro h₁ h₂ n hn tr r T f hf
  let X := Nat.sqrt (4*n-1)
  let R := (fun d : ℕ => (((range d).filter (fun k => d ∣ 2*n+1+k*(k+1))).card : ℚ))
  let P := (fun a : ℕ => ∑ d ∈ (Icc 1 (X/a)).filter Odd, R d)
  let M := (fun q : ℕ => ∑ k ∈ (Icc 1 q).filter Odd, ((ArithmeticFunction.moebius k : ℤ) : ℚ))
  unfold r
  rw [reindex_odd n (by omega) f, sum_invert _ f R hf]
  by_cases hs : n ≤ 81
  · exact small_bound n hn hs
  have hX : 7 ≤ X := Nat.le_sqrt.mpr (by omega)
  have hR : R 1 = 1 := by simp [R]
  have houter : 7 * (P 1 - P 3 - P 5 - P 7 + M X + 2) ≤ 2 * (T : ℚ) :=
    h₁ n (by omega)
  have hinner : (∑ d ∈ (Icc 3 (X/7)).filter Odd, R d * (M (X/d)+2)) ≤ 0 := by
    rcases le_or_gt n 9000000 with h | h
    · exact initial_tail n h R (fun d => by unfold R; positivity)
    · exact h₂ n h
  change 7 * (∑ d ∈ (Icc 1 X).filter Odd, R d * M (X/d)) ≤ 2 * (T : ℚ)
  have he := unit_and_tail X hX R hR
  change (∑ d ∈ (Icc 1 X).filter Odd, R d * M (X/d)) =
    P 1 - P 3 - P 5 - P 7 + M X + 2 +
      ∑ d ∈ (Icc 3 (X/7)).filter Odd, R d * (M (X/d)+2) at he
  rw [he]
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right hinner)
    (by norm_num)) houter

end OMA.R_oeis_a290740_R1_H2_R1_H1_R1

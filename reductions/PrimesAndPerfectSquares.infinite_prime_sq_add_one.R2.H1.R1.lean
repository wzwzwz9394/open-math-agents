import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R2

-- Reduction PrimesAndPerfectSquares.infinite_prime_sq_add_one.R2.H1.R1 of step PrimesAndPerfectSquares.infinite_prime_sq_add_one.R2.H1
-- Credit: @MonMothma1ABY

/-!
The short quadratic divisor sum. Write a(d) for the Möbius function times
the number of roots in one complete period modulo d.

The first input asks for one-sided cancellation of the unweighted coefficients
inside each sufficiently large dyadic block. The second is a real Dirichlet
series estimate at 1 from the right. It uses finite sums with the cutoff
taken large *after* fixing t. No uniformity in t of this cutoff is required.

The proof recovers excursions below -5/8 at arbitrarily large cutoffs for the
log-weighted harmonic sums. Otherwise summation by parts bounds the slopes
of every sufficiently long Dirichlet polynomial near zero by 11/16.
Evaluating the second input at t and 2t contradicts this. Applying summation
by parts again, now with log(d)/d on a single block, moves the excursion to
a power of two at a cost of at most 1/16. Finally the complete-period
approximation on (X,2X] costs at most k * (2^k)^2, eventually at most X/16.
-/

namespace OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R2_H1_R1

open Finset ArithmeticFunction Filter
open scoped Topology

def H1 : Prop :=
  let a := fun d : ℕ => (moebius d : ℝ) * d.count (fun n => d ∣ n^2+1)
  ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 2^k ≤ j → j ≤ 2^(k+1) →
    -(2:ℝ)^k/(16*k) ≤ (∑ d ∈ Icc 1 j, a d) - ∑ d ∈ Icc 1 (2^k), a d

def H2 : Prop :=
  let a := fun d : ℕ => (moebius d : ℝ) * d.count (fun n => d ∣ n^2+1)
  ∃ c : ℝ, 3/4 ≤ c ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t : ℝ, 0 < t → t < δ → ∀ᶠ N : ℕ in atTop,
      |(∑ d ∈ Icc 1 N, a d / d * Real.exp (-t * Real.log d)) / t - c| < ε

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos867.erdos_867.variants.coppersmith_phillips_lower_bound.lean#L62-L72 (via LTS Wiki)
theorem periodic_card (a p r : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : Function.Periodic P p) :
    ((Ico a (a + p * r)).filter P).card = r * p.count P := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc,
      ← Ico_union_Ico_eq_Ico (Nat.le_add_right a (p * r)) (Nat.le_add_right _ p), filter_union,
      card_union_of_disjoint ((Ico_disjoint_Ico_consecutive a (a + p * r) (a + p * r + p)).mono
        (filter_subset _ _) (filter_subset _ _)),
      ih, Nat.filter_Ico_card_eq_of_periodic _ _ _ hP, Nat.succ_mul]

private theorem period_error (X d : ℕ) (hd : 0 < d) :
    let P := fun n : ℕ => d ∣ n^2+1
    |(((Ioc X (2*X)).filter P).card : ℝ) - (X:ℝ) / d * d.count P| ≤ (d:ℝ) := by
  intro P
  have per : Function.Periodic P d := by
    intro n
    apply propext
    change d ∣ (n+d)^2+1 ↔ d ∣ n^2+1
    rw [show (n+d)^2+1 = (n^2+1)+d*(2*n+d) by ring]
    simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [← Ico_add_one_add_one_eq_Ioc]
  let q := X/d
  have l : d*q ≤ X := Nat.mul_div_le X d
  have u : X ≤ d*(q+1) := by
    have ha : d*q+X%d = X := Nat.div_add_mod X d
    have hb := Nat.mod_lt X hd
    rw [Nat.mul_add, mul_one]
    omega
  let c := ((Ico (X+1) (2*X+1)).filter P).card
  have L : q * d.count P ≤ c := by
    rw [← periodic_card (X+1) d q P per]
    exact card_le_card (filter_subset_filter P (Ico_subset_Ico le_rfl (by omega)))
  have U : c ≤ (q+1) * d.count P := by
    rw [← periodic_card (X+1) d (q+1) P per]
    exact card_le_card (filter_subset_filter P (Ico_subset_Ico le_rfl (by omega)))
  have dl : (0:ℝ) < d := by exact_mod_cast hd
  have ql : (q:ℝ) ≤ (X:ℝ)/d := (le_div_iff₀ dl).mpr (by rw [mul_comm]; exact_mod_cast l)
  have qu : (X:ℝ)/d ≤ (q:ℝ)+1 := (div_le_iff₀ dl).mpr (by rw [mul_comm]; exact_mod_cast u)
  have h1 : (q:ℝ)*d.count P ≤ c := by exact_mod_cast L
  have h2 : (c:ℝ) ≤ ((q:ℝ)+1)*d.count P := by exact_mod_cast U
  have h3 : (d.count P:ℝ) ≤ d := by exact_mod_cast Nat.count_le P
  have v : 0 ≤ (d.count P:ℝ) := by positivity
  change |(c:ℝ) - (X:ℝ) / d * d.count P| ≤ (d:ℝ)
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right qu v],
    by linarith [mul_le_mul_of_nonneg_right ql v]⟩

private theorem count_transfer (k X : ℕ) :
    let D : ℕ := 2^k
    let R := fun d : ℕ => d.count (fun n => d ∣ n^2+1)
    let a := fun d : ℕ => (moebius d : ℝ) * R d
    (∑ d ∈ Icc 1 D, (moebius d : ℝ) * Real.log d *
      (((Ioc X (2*X)).filter fun n : ℕ => d ∣ n^2+1).card : ℝ)) ≤
      (X:ℝ) * (∑ d ∈ Icc 1 D, a d * (Real.log d / d)) + (k:ℝ)*D^2 := by
  intro D R a
  have hlog : Real.log D ≤ k := by
    simp only [D, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have h : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (by positivity) h
  have ht : (k:ℝ)*D^2 = ∑ _d ∈ Icc 1 D, (k:ℝ)*D := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    ring
  rw [mul_sum, ht, ← sum_add_distrib]
  apply sum_le_sum
  intro d h
  obtain ⟨hd,htd⟩ := mem_Icc.mp h
  let c := ((Ioc X (2*X)).filter fun n : ℕ => d ∣ n^2+1).card
  have hc : |(c:ℝ) - (X:ℝ)/d*R d| ≤ (D:ℝ) :=
    (period_error X d hd).trans (by exact_mod_cast htd)
  have hm : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hl : |Real.log d| ≤ k := by
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    exact (Real.log_le_log (by linarith) (by exact_mod_cast htd)).trans hlog
  have hmul : |(moebius d:ℝ) * Real.log d * (c - (X:ℝ)/d*R d)| ≤ (k:ℝ)*D := by
    rw [abs_mul, abs_mul]
    simpa only [one_mul] using mul_le_mul (mul_le_mul hm hl (abs_nonneg _) zero_le_one)
      hc (abs_nonneg _) (by positivity)
  apply sub_le_iff_le_add'.mp
  change (moebius d:ℝ) * Real.log d * c - (X:ℝ) * (a d * (Real.log d/d)) ≤ (k:ℝ)*D
  unfold a
  calc
    _ = (moebius d:ℝ) * Real.log d * (c - (X:ℝ)/d*R d) := by ring
    _ ≤ _ := (le_abs_self _).trans hmul

private theorem weighted_lower (f w : ℕ → ℝ) (C V : ℝ) {D N : ℕ}
    (hDN : D ≤ N)
    (wdec : ∀ j ≥ D, w (j+1) ≤ w j)
    (h : ∀ j, D ≤ j → j ≤ N → 0 ≤ (∑ d ∈ Icc 1 j, f d) + C)
    (base : w D * ((∑ d ∈ Icc 1 D, f d) + C) ≤
      (∑ d ∈ Icc 1 D, f d * w d) + V) :
    w N * ((∑ d ∈ Icc 1 N, f d) + C) ≤ (∑ d ∈ Icc 1 N, f d * w d) + V := by
  induction N, hDN using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    have hs := ih fun j hj hjn => h j hj (Nat.le_succ_of_le hjn)
    have hm := (mul_le_mul_of_nonneg_right (wdec n hn) (h n hn (Nat.le_succ n))).trans hs
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    linarith

private theorem block_lower (a : ℕ → ℝ) (k N : ℕ) (hk : 2 ≤ k)
    (hD : 2^k ≤ N) (hN : N ≤ 2^(k+1))
    (h : ∀ j : ℕ, 2^k ≤ j → j ≤ 2^(k+1) →
      -(2:ℝ)^k/(16*k) ≤ (∑ d ∈ Icc 1 j, a d) - ∑ d ∈ Icc 1 (2^k), a d) :
    (∑ d ∈ Icc 1 (2^k), a d * (Real.log d / d)) - 1/16 ≤
      ∑ d ∈ Icc 1 N, a d * (Real.log d / d) := by
  let D : ℕ := 2^k
  let w := fun d : ℕ => Real.log d / d
  let b := (2:ℝ)^k/(16*k)
  let C := b - ∑ d ∈ Icc 1 D, a d
  let V := 1/16 - ∑ d ∈ Icc 1 D, a d * w d
  have hD4 : 4 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have wd : ∀ j ≥ D, w (j+1) ≤ w j := by
    intro j hj
    have hm : Real.exp 1 ≤ (j:ℝ) := by
      have : (4:ℝ) ≤ j := by exact_mod_cast hD4.trans hj
      linarith [Real.exp_one_lt_d9]
    apply Real.log_div_self_antitoneOn hm
    · change Real.exp 1 ≤ ((j+1:ℕ):ℝ)
      push_cast
      linarith
    · exact_mod_cast Nat.le_succ j
  have hw : w D * b ≤ 1/16 := by
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    dsimp [D,w,b]
    push_cast
    rw [Real.log_pow]
    calc
      _ = Real.log 2 / 16 := by field_simp
      _ ≤ _ := by linarith
  have hh : ∀ j, D ≤ j → j ≤ N → 0 ≤ (∑ d ∈ Icc 1 j, a d) + C := by
    intro j hj hn
    dsimp [C,b,D]
    have ht := h j hj (hn.trans hN)
    rw [neg_div] at ht
    linarith
  have h0 : w D * ((∑ d ∈ Icc 1 D, a d) + C) ≤
      (∑ d ∈ Icc 1 D, a d * w d) + V := by
    dsimp [C,V]
    linarith
  have hs := weighted_lower a w C V (D := D) hD wd hh h0
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hwN : 0 ≤ w N := div_nonneg (Real.log_nonneg hn) (by positivity)
  have hv := (mul_nonneg hwN (hh N hD le_rfl)).trans hs
  change (∑ d ∈ Icc 1 D, a d * w d) - 1/16 ≤ ∑ d ∈ Icc 1 N, a d * w d
  unfold V at hv
  linarith

private theorem near_zero (g : ℕ → ℝ) {D : ℕ} (hD : 1 ≤ D)
    (hh : ∀ n ≥ D, -(5/8:ℝ) ≤ ∑ d ∈ Icc 1 n, g d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∀ N ≥ D,
      -(11/16:ℝ) ≤ ∑ d ∈ Icc 1 N, g d * Real.exp (-t * Real.log d) := by
  let w := fun (t : ℝ) (d : ℕ) => Real.exp (-t * Real.log d)
  let A := ∑ d ∈ Icc 1 D, g d
  let J := fun t : ℝ => ((∑ d ∈ Icc 1 D, g d * w t d) + 11/16) - w t D * (A + 5/8)
  have cont : Continuous J := by unfold J w; fun_prop
  have pos : 0 < J 0 := by
    simp only [J,w,A,neg_zero,zero_mul,Real.exp_zero,mul_one,one_mul]
    linarith
  obtain ⟨δ,hδ,hJ⟩ := Metric.eventually_nhds_iff.mp
    (cont.continuousAt.tendsto.eventually (eventually_gt_nhds pos))
  refine ⟨δ,hδ,fun t ht htδ N hN => ?_⟩
  have hv := hJ (y := t) (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht])
  have hd : ∀ j ≥ D, w t (j+1) ≤ w t j := by
    intro j hj
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht.le)
    exact Real.log_le_log (by exact_mod_cast (show 0 < j by omega))
      (by exact_mod_cast Nat.le_succ j)
  have hn : ∀ j, D ≤ j → j ≤ N → 0 ≤ (∑ d ∈ Icc 1 j, g d) + 5/8 := by
    intro j hj _
    linarith [hh j hj]
  have hb := weighted_lower g (w t) (5/8) (11/16) hN hd hn (sub_pos.mp hv).le
  have hw : 0 ≤ w t N := (Real.exp_pos _).le
  have he := (mul_nonneg hw (hn N hN le_rfl)).trans hb
  exact neg_le_iff_add_nonneg.mpr he

private theorem slope_bound (a : ℕ → ℝ) (N : ℕ) (u v : ℝ) (huv : u < v)
    (h : ∀ t ∈ Set.Ioo u v, -(11/16:ℝ) ≤
      ∑ d ∈ Icc 1 N, a d * (Real.log d / d) * Real.exp (-t * Real.log d)) :
    let F := fun t : ℝ => ∑ d ∈ Icc 1 N, a d / d * Real.exp (-t * Real.log d)
    F v - F u ≤ 11/16*(v-u) := by
  intro F
  let G := fun t : ℝ => -(∑ d ∈ Icc 1 N,
    a d * (Real.log d / d) * Real.exp (-t * Real.log d))
  have der : ∀ t : ℝ, HasDerivAt F (G t) t := by
    intro t
    unfold F G
    rw [← sum_neg_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    have hd := (((hasDerivAt_id' t).neg.mul_const (Real.log i)).exp).const_mul (a i / i)
    convert! hd using 1
    simp only [Pi.neg_apply]
    ring
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (der t).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F G huv hc.continuousOn (fun t _ => der t)
  have hg : G t ≤ 11/16 := neg_le.mp (h t ht)
  rw [he] at hg
  exact (div_le_iff₀ (sub_pos.mpr huv)).mp hg

private theorem abel_obstruction (a : ℕ → ℝ)
    (h : ∃ c : ℝ, 3/4 ≤ c ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ᶠ N : ℕ in atTop,
        |(∑ d ∈ Icc 1 N, a d / d * Real.exp (-t * Real.log d)) / t - c| < ε)
    (D : ℕ) (hD : 1 ≤ D) :
    ∃ N ≥ D, (∑ d ∈ Icc 1 N, a d * (Real.log d / d)) < -(5/8:ℝ) := by
  by_contra! hall
  obtain ⟨b,hb,small⟩ := near_zero (fun d => a d * (Real.log d / d)) hD hall
  obtain ⟨c,hc,lim⟩ := h
  obtain ⟨r,hr,close⟩ := lim (1/96) (by norm_num)
  let t := min b r / 4
  have ht : 0 < t := by unfold t; positivity
  have hb' : 2*t < b := by unfold t; linarith [min_le_left b r]
  have hr' : 2*t < r := by unfold t; linarith [min_le_right b r]
  obtain ⟨N,hN,h1,h2⟩ := ((eventually_ge_atTop D).and
    ((close t ht (by linarith)).and (close (2*t) (by positivity) hr'))).exists
  let F := fun s : ℝ => ∑ d ∈ Icc 1 N, a d / d * Real.exp (-s * Real.log d)
  have hu : F t / t - c < 1/96 := (abs_lt.mp h1).2
  have hv : -(1/96) < F (2*t) / (2*t) - c := (abs_lt.mp h2).1
  have hA : F t < (c+1/96)*t := (div_lt_iff₀ ht).mp (by linarith)
  have hB : (c-1/96)*(2*t) < F (2*t) := (lt_div_iff₀ (by positivity : 0 < 2*t)).mp (by linarith)
  have hC : F (2*t) - F t ≤ 11/16 * (2*t-t) :=
    slope_bound a N t (2*t) (by linarith)
      (fun s hs => small s (ht.trans hs.1) (hs.2.trans hb') N hN)
  linarith [mul_le_mul_of_nonneg_right hc ht.le]

private theorem dyadic_bound (a : ℕ → ℝ)
    (block : ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 2^k ≤ j → j ≤ 2^(k+1) →
      -(2:ℝ)^k/(16*k) ≤ (∑ d ∈ Icc 1 j, a d) - ∑ d ∈ Icc 1 (2^k), a d)
    (slope : ∃ c : ℝ, 3/4 ≤ c ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ᶠ N : ℕ in atTop,
        |(∑ d ∈ Icc 1 N, a d / d * Real.exp (-t * Real.log d)) / t - c| < ε)
    (B : ℕ) :
    ∃ k ≥ B, (∑ d ∈ Icc 1 (2^k), a d * (Real.log d / d)) < -(9/16:ℝ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (block.and ((eventually_ge_atTop 2).and (eventually_ge_atTop B)))
  have hk0 : 1 ≤ (2:ℕ)^K := Nat.succ_le_of_lt (by positivity)
  obtain ⟨N,hN,hn⟩ := abel_obstruction a slope (2^K) hk0
  obtain ⟨k,hl,hu⟩ := exists_nat_pow_near (hk0.trans hN)
    (by decide : 1 < (2:ℕ))
  have hle : K ≤ k := by
    by_contra! h
    exact (not_le.mpr hu) ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans hN)
  obtain ⟨hb,h2,hB⟩ := hK k hle
  refine ⟨k,hB,?_⟩
  linarith [block_lower a k N h2 hl hu.le hb]

private theorem negligible :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)*((2^k : ℕ):ℝ)^2 ≤ ((2^(3*k) : ℕ):ℝ)/16 := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with k hk
  simp only [pow_one] at hk
  have hk' := (div_lt_iff₀ (by positivity : (0:ℝ)<2^k)).mp hk
  push_cast
  rw [Nat.mul_comm 3 k,pow_mul]
  linarith [mul_le_mul_of_nonneg_right hk'.le (sq_nonneg ((2:ℝ)^k))]

theorem main : H1 → H2 → OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R2.H1 := by
  intro h1 h2 B
  let a := fun d : ℕ => (moebius d : ℝ) * d.count (fun n => d ∣ n^2+1)
  obtain ⟨K,hK⟩ := eventually_atTop.1 negligible
  obtain ⟨k,hk,h⟩ := dyadic_bound a h1 h2 (max B K)
  refine ⟨k,(le_max_left _ _).trans hk,?_⟩
  let X : ℕ := 2^(3*k)
  apply lt_of_le_of_lt (count_transfer k X)
  have hX : 0 < (X:ℝ) := by unfold X; positivity
  have he : (k:ℝ)*((2^k : ℕ):ℝ)^2 ≤ (X:ℝ)/16 := hK k ((le_max_right _ _).trans hk)
  have hu := mul_lt_mul_of_pos_left h hX
  change (X:ℝ) * (∑ d ∈ Icc 1 (2^k), a d * (Real.log d/d)) +
    (k:ℝ)*((2^k : ℕ):ℝ)^2 < -(X:ℝ)/2
  linarith

end OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R2_H1_R1

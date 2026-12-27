import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4
import Mathlib

-- Reduction TwinPrimes.twin_primes.R2.H1.R4.H2.R2 of step TwinPrimes.twin_primes.R2.H1.R4.H2
-- Credit: @MonMothma1ABY

/-!
# Removing the prime input from the two high levels

Maximal von Mangoldt distribution below one half gives the full ordinary
prime-counting conclusion and the unrestricted dyadic level. It also removes
all odd moduli up to x^0.499999 at either high level.

For the remaining moduli, first sum the congruence kernel over the moduli.
This makes the error from higher prime powers divisor-bounded. Apply the
three-term Heath-Brown identity, truncated at the cube root of 2x.
Complete each free variable longer than (2x)^(5/8), using the exact integer
cutoffs below. Its complementary product costs at most (2x)^(3/8) and the
largest modulus costs at most x^(8/13). Their exponents sum to 103/104.

Only the four- and six-factor convolutions remain. Their Möbius factors
are bounded by the cube-root cutoff and their other factors are truncated
copies of the constant function and the logarithm. The two estimates are
independent, with no prime test or Mangoldt weight in either sum.
-/
open Finset Real Filter
open scoped Classical
open InversePhase renaming rowCost → ρ

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H2.lean#L15-L62 (via LTS Wiki)
/-- The partial summation identity, kept as an inequality along the induction: the error of
replacing the weighted sum by `w t` times the plain partial sum is at most `M (w 1 - w t)`. -/
private theorem abel_aux (a w : ℕ → ℝ) (M : ℝ) (x : ℕ)
    (hw : ∀ n, 1 ≤ n → n < x → w (n + 1) ≤ w n)
    (hA : ∀ t ≤ x, |∑ n ∈ Icc 1 t, a n| ≤ M) :
    ∀ t, t + 1 ≤ x →
      |∑ n ∈ Icc 1 (t + 1), w n * a n - w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n|
        ≤ M * (w 1 - w (t + 1)) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have hm := hw (t + 1) (by omega) (by omega)
    have h2 := hA (t + 1) (by omega)
    rw [sum_Icc_succ_top (by omega : 1 ≤ t + 1 + 1),
      sum_Icc_succ_top (by omega : 1 ≤ t + 1 + 1)]
    have h3 : |(w (t + 1) - w (t + 1 + 1)) * ∑ n ∈ Icc 1 (t + 1), a n|
        ≤ (w (t + 1) - w (t + 1 + 1)) * M := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
    calc _ = |(∑ n ∈ Icc 1 (t + 1), w n * a n - w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n) +
          (w (t + 1) - w (t + 1 + 1)) * ∑ n ∈ Icc 1 (t + 1), a n| := by
          congr 1
          ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ M * (w 1 - w (t + 1)) + (w (t + 1) - w (t + 1 + 1)) * M := add_le_add h1 h3
      _ = M * (w 1 - w (t + 1 + 1)) := by ring

/-- Abel's inequality: nonnegative nonincreasing weights and partial sums bounded by `M`. -/
private theorem abel_bound (a w : ℕ → ℝ) (M : ℝ) (x : ℕ) (hx : 1 ≤ x)
    (hw : ∀ n, 1 ≤ n → n < x → w (n + 1) ≤ w n) (hwx : 0 ≤ w x)
    (hA : ∀ t ≤ x, |∑ n ∈ Icc 1 t, a n| ≤ M) :
    |∑ n ∈ Icc 1 x, w n * a n| ≤ M * w 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = t + 1 := ⟨x - 1, by omega⟩
  have h1 := abel_aux a w M (t + 1) hw hA t le_rfl
  have h3 : |w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n| ≤ w (t + 1) * M := by
    rw [abs_mul, abs_of_nonneg hwx]
    exact mul_le_mul_of_nonneg_left (hA (t + 1) le_rfl) hwx
  calc _ = |(∑ n ∈ Icc 1 (t + 1), w n * a n - w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n) +
          w (t + 1) * ∑ n ∈ Icc 1 (t + 1), a n| := by
        congr 1
        ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ M * (w 1 - w (t + 1)) + w (t + 1) * M := add_le_add h1 h3
    _ = M * w 1 := by ring


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.lean#L29-L54 (via LTS Wiki)
-- Adapt the power saving to real endpoints.
private lemma power_saving {θ A : ℝ} (ht : θ < 1/2) (ha : 0<A) :
    ∃ D > (0:ℝ), ∀ x : ℝ, 3≤x →
      (⌊(x:ℝ)^θ⌋₊:ℝ) * (Chebyshev.psi x - Chebyshev.theta x) ≤ D*x/(Real.log x)^A := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := max c 1
  have hk : 0<K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let e := (1/2-θ)/A
  have he : 0<e := div_pos (sub_pos.mpr ht) ha
  refine ⟨K/e^A,by positivity,?_⟩
  intro x hx
  have xp : 0 < x := by linarith
  have xl : 1 < x := by linarith
  have lg := log_pos xl
  have lw := rpow_le_rpow lg.le (log_le_rpow_div xp.le he) ha.le
  rw [div_rpow (by positivity) he.le, ← rpow_mul xp.le] at lw
  have expid : θ + 1/2 + e*A = 1 := by dsimp [e]; field_simp; ring
  apply (le_div_iff₀ (rpow_pos_of_pos lg A)).2
  calc
    _ ≤ ((x:ℝ)^θ * (K*sqrt x)) * (Real.log x)^A := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg lg.le A)
      refine (mul_le_mul_of_nonneg_left ((hc x).trans (mul_le_mul_of_nonneg_right
        (le_max_left c 1) (sqrt_nonneg _))) (Nat.cast_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (rpow_nonneg xp.le θ)) (mul_nonneg hk.le (sqrt_nonneg _))
    _ ≤ ((x:ℝ)^θ * (K*sqrt x)) * (x^(e*A)/e^A) := by gcongr
    _ = K/e^A*((x:ℝ)^θ*x^(1/2:ℝ)*x^(e*A)) := by rw [sqrt_eq_rpow]; ring
    _ = _ := by rw [← rpow_add xp,← rpow_add xp,expid,rpow_one]

-- A uniform version of the same Abel argument, with a single error at X.
private lemma unweight (X : ℝ) (N : ℕ) (hN : 1 ≤ N) (hX : N ≤ ⌊X⌋₊)
    (f : ℕ → ℝ) (B Y : ℝ) (hb : 0 ≤ B) (hy : 1 < Y)
    (hf : ∀ n ≤ N, |f n| ≤ B)
    (hc : ∀ p : ℕ, p.Prime → (p:ℝ) < Y → f p = 0) (M : ℝ)
    (hm : ∀ t ≤ N, |∑ n ∈ Icc 1 t, f n * ArithmeticFunction.vonMangoldt n| ≤ M) :
    |∑ p ∈ Nat.primesLE N, f p| ≤ (M + B * (Chebyshev.psi X - Chebyshev.theta X)) / log Y := by
  let L (n : ℕ) := log (max Y (n:ℝ))
  have h2 : 0 < log Y := log_pos hy
  have hy0 := zero_lt_one.trans hy
  have hL (n : ℕ) : log Y ≤ L n := log_le_log hy0 (le_max_left _ _)
  have hpos (n : ℕ) := h2.trans_le (hL n)
  have ha := abel_bound (fun n => f n * ArithmeticFunction.vonMangoldt n)
    (fun n => 1 / L n) M N hN (fun n _ _ => one_div_le_one_div_of_le (hpos n)
      (log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast Nat.le_succ n))))
      (by exact div_nonneg zero_le_one (hpos N).le) hm
  have hL1 : L 1 = log Y := by simp [L, max_eq_left hy.le]
  rw [hL1] at ha
  let g (n : ℕ) := (1 / L n) * (f n * ArithmeticFunction.vonMangoldt n)
  have hs := sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime g
  have hp : ∑ n ∈ (Icc 1 N).filter Nat.Prime, g n = ∑ p ∈ Nat.primesLE N, f p := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    refine sum_congr rfl fun p h => ?_
    have hpr := (mem_filter.mp h).2
    by_cases hpp : (p:ℝ) < Y
    · simp [g, hc p hpr hpp]
    have hl : L p = log p := congrArg log (max_eq_right (le_of_not_gt hpp))
    have hne := (hpos p).ne'
    unfold g
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, ← hl]
    field_simp
  have hn : |∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), g n| ≤
      B * (Chebyshev.psi X - Chebyshev.theta X) / log Y := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, mul_sum, sum_div]
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum (g := fun n => B * ArithmeticFunction.vonMangoldt n / log Y) ?_).trans ?_
    · intro n hn
      have hnn := (hpos n).le
      have hm0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      unfold g
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / L n), abs_of_nonneg hm0]
      calc
        _ ≤ (1 / log Y) * (B * ArithmeticFunction.vonMangoldt n) :=
          mul_le_mul (one_div_le_one_div_of_le h2 (hL n))
            (mul_le_mul_of_nonneg_right (hf n (mem_Icc.mp (mem_filter.mp hn).1).2) hm0) (by positivity) (by positivity)
        _ = _ := by ring
    · refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ?_) (fun n _ _ =>
        div_nonneg (mul_nonneg hb ArithmeticFunction.vonMangoldt_nonneg) h2.le)
      exact Icc_subset_Icc le_rfl hX
  rw [hp] at hs
  rw [eq_sub_of_add_eq hs, add_div]
  exact (abs_sub _ _).trans (add_le_add (by simpa only [mul_one_div] using ha) hn)

set_option maxHeartbeats 1000000 in
private lemma prime_majorant (h : (∀ t : ℝ, t < 1/2 → ∀ A : ℝ, 1 ≤ A → ∃ C > (0:ℝ), ∀ {X : ℝ}, 3 ≤ X →
    (∑ q ∈ Icc 1 ⌊X^t⌋₊, ⨆ a : (ZMod q)ˣ, ⨆ y : Fin (⌊X⌋₊+1),
      |(∑ n ∈ Icc 1 y.val, if (a:ZMod q)=(n:ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
        (∑ n ∈ Icc 1 y.val, ArithmeticFunction.vonMangoldt n)/(q.totient:ℝ)|) ≤
      C*(X/(log X)^A))) :
    (∀ t<(1/2:ℝ), ∀ A≥(1:ℝ), ∃ c>(0:ℝ), ∀ X≥(3:ℝ), ∃ M : ℕ → ℝ,
    (∀ q ∈ Icc 1 ⌊X^t⌋₊, ∀ a : (ZMod q)ˣ, ∀ N : ℕ, 1 ≤ N → N ≤ ⌊X⌋₊ →
      |∑ p ∈ Nat.primesLE N,
        ((if (a:ZMod q)=(p:ZMod q) then (1:ℝ) else 0) - 1/q.totient)| ≤ M q) ∧
    (∑ q ∈ Icc 1 ⌊X^t⌋₊, M q) ≤ c*X/(log X)^A) := by
  intro t ht A ha
  obtain ⟨C,hc,hC⟩ := h t ht A ha
  obtain ⟨D,hd,hD⟩ := power_saving ht (lt_of_lt_of_le zero_lt_one ha)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(C+D)/log 2,by positivity,?_⟩
  intro X hX
  let Q := ⌊X^t⌋₊
  let R := Chebyshev.psi X - Chebyshev.theta X
  let S (q : ℕ) := ⨆ a : (ZMod q)ˣ, ⨆ y : Fin (⌊X⌋₊+1),
      |(∑ n ∈ Icc 1 y.val, if (a:ZMod q)=(n:ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
        (∑ n ∈ Icc 1 y.val, ArithmeticFunction.vonMangoldt n)/(q.totient:ℝ)|
  refine ⟨fun q => (S q + R)/log 2,?_,?_⟩
  · intro q hq a N hN hx
    have hq0 := (mem_Icc.mp hq).1
    have : NeZero q := ⟨by omega⟩
    rw [← one_mul R]
    refine unweight X N hN hx _ 1 2 zero_le_one (by norm_num) ?_ ?_ (S q) ?_
    · intro n _
      have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
      have hi : (1:ℝ)/q.totient ≤ 1 := (div_le_one (by linarith)).mpr hφ
      have hn : 0 ≤ (1:ℝ)/q.totient := by positivity
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · intro p hp hp'
      exact (hp'.not_ge (by exact_mod_cast hp.two_le)).elim
    · intro k hk
      unfold S
      refine le_ciSup_of_le (Finite.bddAbove_range _) a ?_
      refine le_ciSup_of_le (Finite.bddAbove_range _) (⟨k,by omega⟩ : Fin (⌊X⌋₊+1)) ?_
      simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, ← mul_sum,
        div_eq_inv_mul, mul_one]
      exact le_rfl
  · have bound : ∑ q ∈ Icc 1 Q, S q ≤ C * (X / (log X)^A) := hC hX
    calc
      _ = ((∑ q ∈ Icc 1 Q, S q) + Q*R)/log 2 := by
        rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc]
        simp [Q]
      _ ≤ (C*(X/(log X)^A)+D*X/(log X)^A)/log 2 :=
        div_le_div_of_nonneg_right (add_le_add bound (hD X hX)) h2.le
      _ = _ := by ring

private lemma ordinary (h : (∀ t<(1/2:ℝ), ∀ A≥(1:ℝ), ∃ c>(0:ℝ), ∀ X≥(3:ℝ), ∃ M : ℕ → ℝ,
    (∀ q ∈ Icc 1 ⌊X^t⌋₊, ∀ a : (ZMod q)ˣ, ∀ N : ℕ, 1 ≤ N → N ≤ ⌊X⌋₊ →
      |∑ p ∈ Nat.primesLE N,
        ((if (a:ZMod q)=(p:ZMod q) then (1:ℝ) else 0) - 1/q.totient)| ≤ M q) ∧
    (∑ q ∈ Icc 1 ⌊X^t⌋₊, M q) ≤ c*X/(log X)^A)) :
    (∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ c>(0:ℝ),∀ x≥(3:ℝ),
   (∑ q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,
     |({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A) := by
  intro t ht A ha
  obtain ⟨C,hC,h⟩ := h t ht A ha
  refine ⟨C,hC,?_⟩
  intro X hx
  obtain ⟨M,hm,hs⟩ := h X hx
  apply le_trans _ hs
  apply sum_le_sum
  intro q hq
  apply ciSup_le
  intro a
  have eq : {p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤X} =
      ↑((Nat.primesLE ⌊X⌋₊).filter fun p : ℕ => (a:ZMod q)=(p:ZMod q)) := by
    ext p
    simp only [Set.mem_ofPred_eq,mem_coe,mem_filter,Nat.mem_primesLE,
      Nat.le_floor_iff (by linarith : 0 ≤ X)]
    grind
  have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hh := hm q hq a ⌊X⌋₊ h1 le_rfl
  rw [sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul,
    Nat.primesLE_card_eq_primeCounting, mul_one_div] at hh
  rw [eq, Set.ncard_coe_finset]
  exact hh

private lemma dyadic_error (x : ℝ) (hx : 3 ≤ x) (q : ℕ) (ho : q.Coprime 2)
    (M : ℝ)
    (hm : ∀ a : (ZMod q)ˣ, ∀ N : ℕ, 1 ≤ N → N ≤ ⌊2*x⌋₊ →
      |∑ p ∈ Nat.primesLE N,
        ((if (a:ZMod q)=(p:ZMod q) then (1:ℝ) else 0) - 1/q.totient)| ≤ M) :
    let P := (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
    |(∑ p ∈ P, if (p+2)%q=0 then (1:ℝ) else 0) - P.card/(q.totient:ℝ)| ≤ M + M := by
  intro P
  let a := -ZMod.unitOfCoprime 2 ho.symm
  have he (p : ℕ) : (a:ZMod q)=(p:ZMod q) ↔ (p+2)%q=0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    unfold a
    rw [Units.val_neg, ZMod.coe_unitOfCoprime, eq_comm, eq_neg_iff_add_eq_zero]
  have hl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hxy : ⌊x⌋₊ ≤ ⌊2*x⌋₊ := Nat.floor_mono (by linarith)
  have sub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊2*x⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hxy,
      (Nat.mem_primesLE.mp hp).2⟩
  have eq : P = Nat.primesLE ⌊2*x⌋₊ \ Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp only [P, mem_filter, mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    grind
  let f (p : ℕ) := (if (a:ZMod q)=(p:ZMod q) then (1:ℝ) else 0) - 1/q.totient
  have key : |∑ p ∈ P, f p| ≤ M + M := by
    rw [eq, eq_sub_of_add_eq (Finset.sum_sdiff (f := f) sub)]
    exact (abs_sub _ _).trans (add_le_add (hm a _ (hl.trans hxy) le_rfl) (hm a _ hl hxy))
  simp only [f, he, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one_div] at key
  exact key

set_option maxHeartbeats 800000 in
private lemma small_moduli (h : (∀ t<(1/2:ℝ), ∀ A≥(1:ℝ), ∃ c>(0:ℝ), ∀ X≥(3:ℝ), ∃ M : ℕ → ℝ,
    (∀ q ∈ Icc 1 ⌊X^t⌋₊, ∀ a : (ZMod q)ˣ, ∀ N : ℕ, 1 ≤ N → N ≤ ⌊X⌋₊ →
      |∑ p ∈ Nat.primesLE N,
        ((if (a:ZMod q)=(p:ZMod q) then (1:ℝ) else 0) - 1/q.totient)| ≤ M q) ∧
    (∑ q ∈ Icc 1 ⌊X^t⌋₊, M q) ≤ c*X/(log X)^A)) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, ∀ w : ArithmeticFunction ℝ, (∀ n, |w n| ≤ 1) →
    let P := (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
    |∑ d ∈ (Icc 1 ⌊x^(499999/1000000:ℝ)⌋₊).filter (fun d => d.Coprime 2),
      w d * ((∑ p ∈ P, if (p+2)%d=0 then (1:ℝ) else 0) - P.card/(d.totient:ℝ))| ≤
      r * (x/(log x)^2) := by
  let t : ℝ := 499999/1000000
  obtain ⟨C,hC,h⟩ := h t (by norm_num [t]) 3 (by norm_num)
  filter_upwards [eventually_ge_atTop (3:ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop (4*C/r))] with x hx hlog
  intro w hw P
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hl := log_pos hx1
  have hle : x ≤ 2*x := by linarith
  have hll := log_le_log hx0 hle
  obtain ⟨M,hm,hs⟩ := h (2*x) (hx.trans hle)
  have hN : 1 ≤ ⌊2*x⌋₊ := Nat.le_floor (by push_cast; linarith)
  let Q := Icc 1 ⌊(2*x)^t⌋₊
  let S := (Icc 1 ⌊x^t⌋₊).filter (fun d => d.Coprime 2)
  have sub : S ⊆ Q := (filter_subset _ _).trans (Icc_subset_Icc le_rfl
    (Nat.floor_mono (rpow_le_rpow hx0.le hle (by norm_num [t]))))
  have nn (d : ℕ) (hd : d ∈ Q) : 0 ≤ M d :=
    (abs_nonneg _).trans (hm d hd 1 _ hN le_rfl)
  have hs' : (∑ d ∈ Q, M d) ≤ C * (2*x) / (log x)^3 := by
    apply hs.trans
    norm_num
    gcongr
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ S, (M d + M d) := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw d)).trans
        (dyadic_error x hx d (mem_filter.mp hd).2 (M d) (hm d (sub hd)))
    _ ≤ ∑ d ∈ Q, (M d + M d) := sum_le_sum_of_subset_of_nonneg sub
      (fun d hd _ => add_nonneg (nn d hd) (nn d hd))
    _ ≤ C * (2*x) / (log x)^3 + C * (2*x) / (log x)^3 := by
      rw [sum_add_distrib]
      exact add_le_add hs' hs'
    _ = 4*C * x / (log x)^3 := by ring
    _ ≤ (log x * r) * x / (log x)^3 := by
      have hc := (div_le_iff₀ hr).mp hlog
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hx0.le) (by positivity)
    _ = _ := by field_simp

open scoped ArithmeticFunction.zeta

-- Truncating the Dirichlet inverse leaves a factor supported on n > y.
private lemma beyond (f g : ArithmeticFunction ℝ) (a b : ℕ)
    (hf : ∀ n < a, f n = 0) (hg : ∀ n < b, g n = 0) :
    ∀ n < a*b, (f*g) n = 0 := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun ⟨i,j⟩ h => ?_
  have hij : i*j = n := (Nat.mem_divisorsAntidiagonal.mp h).1
  by_cases hi : i < a
  · exact mul_eq_zero_of_left (hf i hi) _
  have hj : j < b := by
    by_contra! h'
    exact hn.not_ge (hij ▸ Nat.mul_le_mul (le_of_not_gt hi) h')
  exact mul_eq_zero_of_right _ (hg j hj)

private lemma high_power (f : ArithmeticFunction ℝ) (a : ℕ)
    (hf : ∀ n < a, f n = 0) (k : ℕ) :
    ∀ n < a^k, (f^k) n = 0 := by
  induction k with
  | zero =>
    intro n hn
    rw [pow_zero] at hn
    rw [show n = 0 by omega, ArithmeticFunction.map_zero]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact beyond _ _ _ _ ih hf

-- On n < (y+1)^k the finite series is exact, with no tail to estimate.
private lemma mangoldt_series (y k n : ℕ) (hn : n < (y+1)^k) :
    let M : ArithmeticFunction ℝ := ⟨fun d => if d ≤ y then
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d else 0, by simp⟩
    let R := 1 - M * (ζ : ArithmeticFunction ℝ)
    ArithmeticFunction.vonMangoldt n =
      ((∑ j ∈ range k, R^j) * M * ArithmeticFunction.log) n := by
  intro M R
  let μ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let L := ArithmeticFunction.vonMangoldt
  have hr : R = (μ - M) * (ζ : ArithmeticFunction ℝ) := by
    unfold R μ
    rw [sub_mul, ArithmeticFunction.coe_moebius_mul_coe_zeta]
  have hR : ∀ i < y+1, R i = 0 := by
    rw [hr, ← mul_one (y+1)]
    apply beyond
    · intro i hi
      change μ i - (if i ≤ y then μ i else 0) = 0
      rw [if_pos (by omega),sub_self]
    · intro i hi
      rw [show i = 0 by omega, ArithmeticFunction.map_zero]
  have hzero : (R^k * L) n = 0 := by
    apply beyond _ _ _ 1 (high_power R _ hR k) _ n (by simpa using hn)
    intro i hi
    rw [show i = 0 by omega, ArithmeticFunction.map_zero]
  have hid : (∑ j ∈ range k, R^j) * (1-R) = 1 - R^k := by
    have hh := geom_sum_mul R k
    rw [mul_sub, mul_one] at hh
    rw [mul_sub, mul_one]
    simpa only [neg_sub] using congrArg Neg.neg hh
  have H : (∑ j ∈ range k, R^j) * M * ArithmeticFunction.log = L - R^k * L := by
    have he : (ζ : ArithmeticFunction ℝ) * L = ArithmeticFunction.log :=
      ArithmeticFunction.zeta_mul_vonMangoldt
    rw [← he, ← mul_assoc, mul_assoc _ M, show M * (ζ : ArithmeticFunction ℝ) = 1-R
      by unfold R; abel, hid, sub_mul, one_mul]
  rw [H, sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, hzero]
  simp [L]

private lemma succ_le_two_rpow (ε : ℝ) (hε : 0 < ε) (a : ℕ) :
    (a : ℝ) + 1 ≤ max 1 (1 / (ε * log 2)) * (2 : ℝ) ^ ((a : ℝ) * ε) := by
  let M := max 1 (1 / (ε * log 2))
  have h1 : 1 ≤ M := le_max_left _ _
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have h : 1 ≤ M * (ε * log 2) := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  rw [rpow_def_of_pos (by norm_num)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (show 0 ≤ M by linarith))
  nlinarith only [h1, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg a : (0:ℝ) ≤ a)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.lean#L54-L109 (via LTS Wiki)
private theorem card_divisors_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (#n.divisors : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set M : ℝ := max 1 (1 / (ε * log 2)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set B : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ with hB
  refine ⟨M ^ B, one_le_pow₀ hM1, fun n hn => ?_⟩
  rw [Nat.card_divisors hn]
  push_cast
  -- n^ε as a product over prime factors
  have hnε : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ((n.factorization p : ℝ) * ε)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Nat.prod_factorization_eq_prod_primeFactors, Nat.cast_prod, ← Real.finsetProd_rpow]
    · refine Finset.prod_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    · intro p _; positivity
  set f : ℕ → ℝ := fun p => if p < B then M else 1 with hf
  have hpt : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      f p * (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    set a := n.factorization p
    by_cases hpB : p < B
    · simp only [hf, hpB, if_true]
      refine (succ_le_two_rpow ε hε a).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
    · simp only [hf, hpB, if_false, one_mul]
      have hBp : (2 : ℝ) ^ (1 / ε) ≤ p := by
        have := Nat.le_ceil ((2 : ℝ) ^ (1 / ε)); rw [← hB] at this
        have : (B : ℝ) ≤ p := by exact_mod_cast not_lt.mp hpB
        linarith
      have hpε : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hBp hε.le
      calc (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
            have := Nat.lt_two_pow_self (n := a)
            exact_mod_cast this
        _ ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (by norm_num) hpε a
        _ = (p : ℝ) ^ ((a : ℝ) * ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have hprod : ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      (∏ p ∈ n.primeFactors, f p) * (n : ℝ) ^ ε := by
    rw [hnε, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun p _ => by positivity) hpt
  have hfprod : ∏ p ∈ n.primeFactors, f p ≤ M ^ B := by
    have hsplit : ∏ p ∈ n.primeFactors, f p = ∏ p ∈ n.primeFactors.filter (· < B), M := by
      rw [Finset.prod_filter]
    rw [hsplit, Finset.prod_const]
    apply pow_le_pow_right₀ hM1
    calc #(n.primeFactors.filter (· < B)) ≤ #(Finset.range B) := by
          apply Finset.card_le_card
          intro p hp; simp only [Finset.mem_filter] at hp; exact Finset.mem_range.mpr hp.2
      _ = B := Finset.card_range B
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      (∏ p ∈ n.primeFactors, f p) * (n : ℝ) ^ ε := hprod
    _ ≤ M ^ B * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hfprod (by positivity)

private lemma reciprocal_phi (q : ℕ) (hq : 0 < q) :
    (1:ℝ) / q.totient ≤ (#q.divisors:ℝ) * (q:ℝ)⁻¹ := by
  have hφ := Nat.totient_pos.mpr hq
  have hle : q ≤ #q.divisors * q.totient := calc
    _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
      Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hle

private lemma average_phi (B : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ q ∈ Icc 1 B, (#q.divisors:ℝ) ≤ C) :
    ∑ q ∈ Icc 1 B, (1:ℝ)/q.totient ≤ C * (1 + log B) := by
  calc
    _ ≤ ∑ q ∈ Icc 1 B, C * (q:ℝ)⁻¹ := by
      refine sum_le_sum fun q hq => (reciprocal_phi q (mem_Icc.mp hq).1).trans ?_
      exact mul_le_mul_of_nonneg_right (h q hq) (by positivity)
    _ = C * (harmonic B : ℝ) := by
      rw [← mul_sum, harmonic_eq_sum_Icc]
      push_cast
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log B) hc

private lemma coefficient_bound (S : Finset ℕ) (n : ℕ)
    (w : ArithmeticFunction ℝ) (hw : ∀ d, |w d| ≤ 1) :
    |∑ d ∈ S, w d * ((if (n+2)%d=0 then (1:ℝ) else 0) - (if n.Coprime d then (1:ℝ) else 0)/d.totient)| ≤
      (#(n+2).divisors:ℝ) + ∑ d ∈ S, (1:ℝ)/d.totient := by
  have sub : S.filter (fun d => (n+2)%d = 0) ⊆ (n+2).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (mem_filter.mp hd).2, by omega⟩
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ S, ((if (n+2)%d=0 then (1:ℝ) else 0) + 1/d.totient) := by
      refine sum_le_sum fun d _ => ?_
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (hw d)).trans
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (by split <;> norm_num : 0 ≤ if (n+2)%d=0 then (1:ℝ) else 0),
        abs_of_nonneg (show 0 ≤ (if n.Coprime d then (1:ℝ) else 0)/d.totient by
          split <;> positivity)]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by split <;> norm_num) (by positivity))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_boole]
      exact add_le_add (by exact_mod_cast card_le_card sub) le_rfl

private lemma swap_moduli (S P : Finset ℕ) (w : ArithmeticFunction ℝ)
    (hp : ∀ p ∈ P, ∀ d ∈ S, p.Coprime d) :
    (∑ d ∈ S, w d * ((∑ p ∈ P, if (p+2)%d=0 then (1:ℝ) else 0) - P.card/(d.totient:ℝ))) =
    ∑ p ∈ P, ∑ d ∈ S, w d *
      ((if (p+2)%d=0 then (1:ℝ) else 0) - (if p.Coprime d then (1:ℝ) else 0)/d.totient) := by
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← mul_sum, sum_sub_distrib]
  have h : ∑ p ∈ P, (if p.Coprime d then (1:ℝ) else 0)/d.totient = P.card/(d.totient:ℝ) := by
    rw [← sum_div, sum_boole, filter_true_of_mem (fun p h => hp p h d hd)]
  rw [h]

/- Summing over the moduli first prevents the higher powers from costing one
Chebyshev error for each modulus. Their actual coefficient is divisor-bounded. -/
set_option maxHeartbeats 1200000 in
private lemma power_error (r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, ∃ B : ℝ, 0 ≤ B ∧
      B * (Chebyshev.psi (2*x) - Chebyshev.theta (2*x)) ≤ r*x/log x ∧
      ∀ S : Finset ℕ, S ⊆ Icc 1 ⌊3*x⌋₊ →
      ∀ w : ArithmeticFunction ℝ, (∀ q, |w q| ≤ 1) → ∀ n : ℕ, n ≤ ⌊2*x⌋₊ →
        |∑ d ∈ S, w d * ((if (n+2)%d=0 then (1:ℝ) else 0) - (if n.Coprime d then (1:ℝ) else 0)/d.totient)| ≤ B := by
  obtain ⟨C,hC,hτ⟩ := card_divisors_le_rpow (1/8) (by norm_num)
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := max c 1
  have hd : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  have hc0 : 0 < C := zero_lt_one.trans_le hC
  filter_upwards [eventually_ge_atTop (3:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually
      (eventually_ge_atTop (240*C*D/r))] with x hx hbig
  let L := (3*x)^(1/8:ℝ)
  have hx0 : 0 < x := by linarith
  have hx3 : x ≤ 3*x := by linarith
  have hL : 1 ≤ L := one_le_rpow (by linarith) (by norm_num)
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hl8 : L^8 = 3*x := by
    unfold L
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have lg3 : log (3*x) ≤ 8*L := by
    apply (log_le_rpow_div (show 0 ≤ 3*x by positivity) (by norm_num : (0:ℝ) < 1/8)).trans
    unfold L
    exact le_of_eq (by ring)
  refine ⟨10*C*L^2,by positivity,?_,?_⟩
  · have hs : sqrt (2*x) ≤ L^4 := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      rw [← pow_mul, show 4*2 = 8 by rfl, hl8]
      linarith
    have hp := (hc (2*x)).trans (mul_le_mul (show c ≤ D from le_max_left _ _) hs
      (sqrt_nonneg _) hd.le)
    have hg := (log_le_log hx0 hx3).trans lg3
    have hlg : 0 < log x := log_pos (by linarith)
    have hh : 240*C*D ≤ L*r := (div_le_iff₀ hr).mp
      (hbig.trans (rpow_le_rpow hx0.le hx3 (by norm_num)))
    apply (le_div_iff₀ hlg).mpr
    calc
      _ ≤ 10*C*L^2 * (D*L^4) * (8*L) := mul_le_mul
        (mul_le_mul_of_nonneg_left hp (by positivity)) hg hlg.le (by positivity)
      _ = 240*C*D * (L^7/3) := by ring
      _ ≤ L*r * (L^7/3) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = r * L^8/3 := by ring
      _ = _ := by rw [hl8]; ring
  · intro S hS w hw n hn
    have hdiv (m : ℕ) (hm : m ∈ Icc 1 ⌊3*x⌋₊) : (#m.divisors:ℝ) ≤ C*L := by
      obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
      apply (hτ m (by omega)).trans
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _)
        ((Nat.le_floor_iff (by positivity)).mp hm2) (by norm_num)) hc0.le
    have hnp : n+2 ∈ Icc 1 ⌊3*x⌋₊ := by
      have hn' := (Nat.le_floor_iff (by positivity)).mp hn
      exact mem_Icc.mpr ⟨by omega, Nat.le_floor (by push_cast; linarith)⟩
    have hlog : log (⌊3*x⌋₊ : ℝ) ≤ 8*L := by
      have pos : 0 < (⌊3*x⌋₊:ℝ) := by
        exact_mod_cast (show 0 < ⌊3*x⌋₊ from Nat.le_floor (by push_cast; linarith))
      exact (log_le_log pos (Nat.floor_le (by positivity))).trans lg3
    apply (coefficient_bound S n w hw).trans
    have hsum := average_phi _ (mul_nonneg hc0.le hl.le) hdiv
    calc
      _ ≤ C*L + C*L*(1+8*L) := add_le_add (hdiv _ hnp)
        ((sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
        (hsum.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))))
      _ = C*L * (2+8*L) := by ring
      _ ≤ C*L * (10*L) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 900000 in
private lemma remove_log (r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop,
    ∀ S : Finset ℕ, S ⊆ Icc 1 ⌊x⌋₊ →
    ∀ w : ArithmeticFunction ℝ, (∀ q, |w q| ≤ 1) →
    let F (n : ℕ) := ∑ d ∈ S, w d * ((if (n+2)%d=0 then (1:ℝ) else 0) - (if n.Coprime d then (1:ℝ) else 0)/d.totient)
    (∀ y ≤ ⌊2*x⌋₊, |∑ n ∈ Ioc ⌊x⌋₊ y, F n * ArithmeticFunction.vonMangoldt n| ≤
      (r/2)*x/log x) →
    let P := (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
    |∑ d ∈ S, w d * ((∑ p ∈ P, if (p+2)%d=0 then (1:ℝ) else 0) - P.card/(d.totient:ℝ))| ≤
      r * (x / (log x)^2) := by
  filter_upwards [power_error (r/2) (by positivity), eventually_ge_atTop (3:ℝ)] with x hh hx
  obtain ⟨B,hb,herr,hB⟩ := hh
  intro S hS w hw F hm P
  let G (n : ℕ) := if ⌊x⌋₊ < n then F n else 0
  have hx' : 1 < x := by linarith
  have hl := log_pos hx'
  have hN : 1 ≤ ⌊2*x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hb' (n : ℕ) (hn : n ≤ ⌊2*x⌋₊) : |G n| ≤ B := by
    unfold G
    split
    · exact hB S (hS.trans (Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith)))) w hw n hn
    · simpa only [abs_zero] using hb
  have hc (p : ℕ) (_ : p.Prime) (hp : (p:ℝ) < x) : G p = 0 :=
    if_neg (not_lt.mpr (Nat.le_floor hp.le))
  have hg (y : ℕ) (hy : y ≤ ⌊2*x⌋₊) :
      |∑ n ∈ Icc 1 y, G n * ArithmeticFunction.vonMangoldt n| ≤ (r/2)*x/log x := by
    have hs : (Icc 1 y).filter (fun n => ⌊x⌋₊ < n) = Ioc ⌊x⌋₊ y := by
      ext n
      simp only [mem_filter,mem_Icc,mem_Ioc]
      omega
    simp only [G, ite_mul, zero_mul, ← sum_filter, hs]
    exact hm y hy
  have hmain := unweight (2*x) ⌊2*x⌋₊ hN le_rfl G B x hb hx' hb' hc _ hg
  have heq : (Nat.primesLE ⌊2*x⌋₊).filter (fun n => ⌊x⌋₊ < n) = P := by
    ext n
    simp only [P,mem_filter,Nat.mem_primesLE,mem_Ioc]
    tauto
  have he : ∑ p ∈ Nat.primesLE ⌊2*x⌋₊, G p = ∑ p ∈ P, F p := by
    unfold G
    rw [← sum_filter, heq]
  rw [he] at hmain
  have cop (p : ℕ) (hp : p ∈ P) (d : ℕ) (hd : d ∈ S) : p.Coprime d := by
    obtain ⟨hmem,hpr⟩ := mem_filter.mp hp
    have hlt := (mem_Ioc.mp hmem).1
    have hbds := mem_Icc.mp (hS hd)
    exact hpr.coprime_iff_not_dvd.mpr fun h => (hbds.2.trans_lt hlt).not_ge
      (Nat.le_of_dvd hbds.1 h)
  rw [swap_moduli _ _ _ cop]
  exact hmain.trans ((div_le_div_of_nonneg_right (add_le_add le_rfl herr) hl.le).trans
    (le_of_eq (by ring)))

/-- Periodic difference of nonnegative functions with unit mass at most.
Only the final incomplete period can contribute. -/
private lemma one_block (q : ℕ) (hq : 0 < q) (A B : ℕ → ℝ)
    (ha : ∀ n, A (n+q) = A n) (hb : ∀ n, B (n+q) = B n)
    (na : ∀ n, 0 ≤ A n) (nb : ∀ n, 0 ≤ B n)
    (he : (∑ n ∈ range q, A n) = ∑ n ∈ range q, B n)
    (hs : ∑ n ∈ range q, A n ≤ 1) (N : ℕ) :
    |∑ n ∈ range N, (A n - B n)| ≤ 1 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : q ≤ N
    · have h0 : ∑ n ∈ range q, (A n - B n) = 0 := by rw [sum_sub_distrib, he, sub_self]
      rw [← Nat.add_sub_of_le h, sum_range_add, h0, zero_add]
      simp only [add_comm q, ha, hb]
      exact ih (N-q) (by omega)
    · have sub : range N ⊆ range q := range_mono (by omega)
      have hA := (sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => na n)).trans hs
      have hB := (sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => nb n)).trans (he.ge.trans hs)
      rw [sum_sub_distrib, abs_sub_le_iff]
      exact ⟨(sub_le_self _ (sum_nonneg fun n _ => nb n)).trans hA,
        (sub_le_self _ (sum_nonneg fun n _ => na n)).trans hB⟩

private lemma residue_solution {q : ℕ} (hq : 0 < q) (ho : q.Coprime 2) (m : ℕ) :
    (∑ n ∈ range q, if (m*n+2)%q=0 then (1:ℝ) else 0) =
      if m.Coprime q then 1 else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hmod (n : ℕ) : (m*n+2)%q=0 ↔ (m:ZMod q)*(n:ZMod q) = -((2:ℕ):ZMod q) := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,
      Nat.cast_mul, eq_neg_iff_add_eq_zero]
  split_ifs with hm
  · let u := ZMod.unitOfCoprime m hm
    let a : ZMod q := (↑u⁻¹:ZMod q) * -((2:ℕ):ZMod q)
    have ha : (m:ZMod q) * a = -((2:ℕ):ZMod q) := by
      change (u:ZMod q) * ((↑u⁻¹:ZMod q) * _) = _
      rw [← mul_assoc, Units.mul_inv, one_mul]
    have he (n : ℕ) (hn : n ∈ range q) : (m*n+2)%q=0 ↔ n = a.val := by
      rw [hmod, ← ha, ((ZMod.isUnit_iff_coprime m q).mpr hm).mul_right_inj]
      exact ⟨fun h => by rw [← h, ZMod.val_natCast_of_lt (mem_range.mp hn)],
        fun h => by rw [h, ZMod.natCast_zmod_val]⟩
    calc
      _ = ∑ n ∈ range q, if n = a.val then (1:ℝ) else 0 := by
        exact sum_congr rfl fun n hn => if_congr (he n hn) rfl rfl
      _ = 1 := by simp [a.val_lt]
  · apply sum_eq_zero
    intro n _
    apply if_neg
    intro h
    have hu : IsUnit (((m*n:ℕ):ZMod q)) := by
      rw [Nat.cast_mul, (hmod n).mp h]
      exact ((ZMod.isUnit_iff_coprime 2 q).mpr ho.symm).neg
    exact hm (Nat.coprime_mul_iff_left.mp ((ZMod.isUnit_iff_coprime _ _).mp hu)).1

private lemma linear_prefix {q : ℕ} (hq : 0 < q) (ho : q.Coprime 2) (m N : ℕ) :
    |∑ n ∈ range N, ((if (m*n+2)%q=0 then (1:ℝ) else 0) -
      (if (m*n).Coprime q then (1:ℝ) else 0)/q.totient)| ≤ 1 := by
  apply one_block q hq
    (fun n => if (m*n+2)%q=0 then (1:ℝ) else 0)
    (fun n => (if (m*n).Coprime q then (1:ℝ) else 0)/q.totient)
  · intro n
    rw [mul_add, add_right_comm, Nat.add_mul_mod_self_right]
  · intro n
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_add_self_left]
  · intro n
    split <;> norm_num
  · intro n
    split <;> positivity
  · rw [residue_solution hq ho, ← sum_div]
    by_cases hm : m.Coprime q
    · have hp : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
      have iff' (n : ℕ) : (m*n).Coprime q ↔ q.Coprime n := by
        rw [Nat.coprime_mul_iff_left, and_iff_right hm, Nat.coprime_comm]
      rw [if_pos hm]
      simp only [iff', sum_boole]
      exact (div_self hp).symm
    · simp [Nat.coprime_mul_iff_left, hm]
  · rw [residue_solution hq ho]
    split <;> norm_num

private lemma linear_interval {q : ℕ} (hq : 0 < q) (ho : q.Coprime 2) (m a b : ℕ) :
    |∑ n ∈ Ioc a b, ((if (m*n+2)%q=0 then (1:ℝ) else 0) -
      (if (m*n).Coprime q then (1:ℝ) else 0)/q.totient)| ≤ 2 := by
  by_cases h : a ≤ b
  · have hI : Ioc a b = Ico (a+1) (b+1) := by
      ext n
      simp only [mem_Ioc,mem_Ico]
      omega
    rw [hI, sum_Ico_eq_sub _ (by omega)]
    exact (abs_sub _ _).trans ((add_le_add (linear_prefix hq ho m (b+1))
      (linear_prefix hq ho m (a+1))).trans (by norm_num))
  · rw [Ioc_eq_empty (not_lt_of_ge (lt_of_not_ge h).le), sum_empty, abs_zero]
    norm_num

-- Partial summation for a free logarithmic factor, using complementary weights.
private lemma linear_log {q : ℕ} (hq : 0 < q) (ho : q.Coprime 2) (m a b : ℕ) :
    |∑ n ∈ Ioc a b, log n * ((if (m*n+2)%q=0 then (1:ℝ) else 0) -
      (if (m*n).Coprime q then (1:ℝ) else 0)/q.totient)| ≤ 4 * log b := by
  by_cases h : a < b
  · let F (n : ℕ) := ((if (m*n+2)%q=0 then (1:ℝ) else 0) -
      (if (m*n).Coprime q then (1:ℝ) else 0)/q.totient)
    let G (n : ℕ) := if a < n then F n else 0
    have sub (t : ℕ) : (Icc 1 t).filter (fun n => a < n) = Ioc a t := by
      ext n
      simp only [mem_filter, mem_Icc, mem_Ioc]
      omega
    have ht (t : ℕ) (_ : t ≤ b) : |∑ n ∈ Icc 1 t, G n| ≤ 2 := by
      unfold G
      rw [← sum_filter, sub]
      exact linear_interval hq ho m a t
    have ha := abel_bound G (fun n => log b - log n) 2 b (by omega)
      (fun n hn _ => sub_le_sub_left (log_le_log (by positivity) (by push_cast; linarith)) _)
      (by simp) ht
    rw [Nat.cast_one, log_one, sub_zero] at ha
    have hx : |log b * ∑ n ∈ Icc 1 b, G n| ≤ log b * 2 := by
      rw [abs_mul, abs_of_nonneg (log_natCast_nonneg b)]
      exact mul_le_mul_of_nonneg_left (ht b le_rfl) (log_natCast_nonneg b)
    have he : ∑ n ∈ Ioc a b, log n * F n =
        log b * ∑ n ∈ Icc 1 b, G n - ∑ n ∈ Icc 1 b, (log b - log n) * G n := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, sub_sub_cancel]
      simp only [G, mul_ite, mul_zero, ← sum_filter, sub]
    change |∑ n ∈ Ioc a b, log n * F n| ≤ _
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add hx ha).trans (le_of_eq (by ring)))
  · rw [Ioc_eq_empty h, sum_empty, abs_zero]
    exact mul_nonneg (by norm_num) (log_natCast_nonneg b)

-- Rearrange a Dirichlet convolution on an interval with an external coefficient F.
private lemma interval_convolution (f g : ArithmeticFunction ℝ) (F : ℕ → ℝ)
    (a b : ℕ) :
    (∑ k ∈ Ioc a b, F k * (f*g) k) =
      ∑ m ∈ Ioc 0 b, f m * ∑ n ∈ Ioc (a/m) (b/m), g n * F (m*n) := by
  let S := Ioc 0 b ×ˢ Ioc 0 b
  calc
    _ = ∑ k ∈ Ioc a b, ∑ p ∈ S,
        if p.1*p.2=k then f p.1 * (g p.2 * F (p.1*p.2)) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁,hk₂⟩ := mem_Ioc.mp hk
      rw [ArithmeticFunction.mul_apply,
        Nat.divisorsAntidiagonal_eq_prod_filter_of_le (by omega : k ≠ 0) hk₂,
        ← sum_filter, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
      ring
    _ = ∑ p ∈ S, if p.1*p.2 ∈ Ioc a b then f p.1 * (g p.2 * F (p.1*p.2)) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun p _ => by simp
    _ = _ := by
      unfold S
      rw [sum_product]
      refine sum_congr rfl fun m hm => ?_
      have hm0 := (mem_Ioc.mp hm).1
      have eq : (Ioc 0 b).filter (fun n => m*n ∈ Ioc a b) = Ioc (a/m) (b/m) := by
        ext n
        simp only [mem_filter,mem_Ioc]
        have h₁ : a < m*n ↔ a/m < n := by
          rw [← not_le, ← not_le (a := n), Nat.le_div_iff_mul_le hm0, mul_comm n]
        have h₂ : m*n ≤ b ↔ n ≤ b/m := by rw [Nat.le_div_iff_mul_le hm0, mul_comm]
        rw [h₁,h₂]
        exact ⟨And.right, fun h => ⟨⟨(Nat.zero_le _).trans_lt h.1,
          h.2.trans (Nat.div_le_self b m)⟩, h⟩⟩
      rw [← sum_filter, eq, mul_sum]

private lemma harmonic_bound {N B : ℕ} (h : N ≤ B) :
    (∑ m ∈ Ioc 0 N, (m:ℝ)⁻¹) ≤ 1 + log B := by
  apply (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl h)
      (fun _ _ _ => by positivity)).trans
  apply le_trans _ (harmonic_le_one_add_log B)
  rw [harmonic_eq_sum_Icc]
  push_cast
  exact le_rfl

-- A convolution by one more short factor costs at most two powers of the log.
private lemma factor_mass (B : ℕ) (g : ArithmeticFunction ℝ)
    (hg : ∀ n ≤ B, |g n| ≤ 1 + log B) :
    ∀ N ≤ B, ∑ n ∈ Ioc 0 N, |g n| ≤ (N:ℝ) * (1+log B)^1 := by
  intro N hN
  refine (sum_le_sum (fun n hn => hg n ((mem_Ioc.mp hn).2.trans hN))).trans_eq ?_
  simp [mul_add]

private lemma grow_mass (B k : ℕ) (g f : ArithmeticFunction ℝ)
    (hg : ∀ n ≤ B, |g n| ≤ 1 + log B)
    (hf : ∀ N ≤ B, ∑ n ∈ Ioc 0 N, |f n| ≤ (N:ℝ) * (1+log B)^k) :
    ∀ N ≤ B, ∑ n ∈ Ioc 0 N, |(g*f) n| ≤ (N:ℝ) * (1+log B)^(k+2) := by
  intro N hN
  let a : ArithmeticFunction ℝ := ⟨fun n => |g n|, by simp⟩
  let b : ArithmeticFunction ℝ := ⟨fun n => |f n|, by simp⟩
  let L := 1+log B
  have hl : 0 ≤ L := add_nonneg zero_le_one (log_natCast_nonneg _)
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, (a*b) n := by
      refine sum_le_sum fun n _ => ?_
      rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
      apply (abs_sum_le_sum_abs _ _).trans_eq
      exact sum_congr rfl fun t _ => abs_mul _ _
    _ ≤ ∑ n ∈ Ioc 0 N, (n:ℝ)⁻¹ * (N*L^k*L) := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      refine sum_le_sum fun n hn => ?_
      have hn0 := (mem_Ioc.mp hn).1
      have hs : (↑(N/n:ℕ):ℝ) ≤ (n:ℝ)⁻¹*N := by
        rw [← div_eq_inv_mul]
        exact (le_div_iff₀ (by positivity : (0:ℝ)<n)).mpr
          (by exact_mod_cast Nat.div_mul_le_self N n)
      apply (mul_le_mul (show a n ≤ L from hg n ((mem_Ioc.mp hn).2.trans hN))
        (hf _ ((Nat.div_le_self _ _).trans hN))
        (sum_nonneg (fun _ _ => abs_nonneg _)) hl).trans
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs
        (pow_nonneg hl k)) hl)
      unfold L
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← sum_mul]
      apply (mul_le_mul_of_nonneg_right (harmonic_bound hN)
        (show 0 ≤ N*L^k*L by positivity)).trans_eq
      unfold L
      ring

private lemma pack_mass {B k N : ℕ} {f : ArithmeticFunction ℝ}
    (hf : ∀ M ≤ B, ∑ n ∈ Ioc 0 M, |f n| ≤ (M:ℝ) * (1+log B)^k)
    (hk : k ≤ 9) (hn : N ≤ B) :
    ∑ n ∈ Ioc 0 N, |f n| ≤ (N:ℝ) * (1+log B)^9 :=
  (hf _ hn).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (log_natCast_nonneg _)) hk) (Nat.cast_nonneg _))

-- Bound a smooth variable by period completion. When that variable is
-- long, the complementary product is at most N.
private lemma complete_factor (f g : ArithmeticFunction ℝ) (a b B N c : ℕ)
    (hb : b ≤ B) (hf : ∑ m ∈ Ioc 0 N, |f m| ≤ (N:ℝ) * (1+log B)^9)
    (hcut : ∀ m, N < m → f m = 0 ∨ b/m ≤ c)
    (hk : (∀ n, g n = if c < n then log n else 0) ∨
      (∀ n, 0 < n → g n = if c < n then 1 else 0))
    (q : ℕ) (hq : 0 < q) (ho : q.Coprime 2) :
    let K (n : ℕ) := (if (n+2)%q=0 then (1:ℝ) else 0) -
      (if n.Coprime q then (1:ℝ) else 0)/q.totient
    |∑ k ∈ Ioc a b, K k * (f*g) k| ≤ 4 * N * (1+log B)^10 := by
  intro K
  let J (m : ℕ) := Ioc (a/m) (b/m)
  let T (m : ℕ) := Ioc (max (a/m) c) (b/m)
  have ht (m : ℕ) : (J m).filter (fun n => c < n) = T m := by
    ext
    simp only [J,T,mem_filter,mem_Ioc,max_lt_iff]
    tauto
  have hcut' (m : ℕ) (hm : N < m) : f m * ∑ n ∈ J m, g n * K (m*n) = 0 := by
    rcases hcut m hm with h | h
    · rw [h,zero_mul]
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun n hn => ?_
    obtain ⟨hn1,hn2⟩ := mem_Ioc.mp hn
    have hz : ¬ c < n := not_lt.mpr (hn2.trans h)
    rcases hk with hl | hl
    · rw [hl,if_neg hz,zero_mul]
    · rw [hl n ((Nat.zero_le _).trans_lt hn1),if_neg hz,zero_mul]
  have hl0 := log_natCast_nonneg B
  have he (m : ℕ) : |∑ n ∈ J m, g n * K (m*n)| ≤ 4*(1+log B) := by
    rcases hk with hl | hl
    · simp only [hl,ite_mul,zero_mul,← sum_filter,ht]
      apply (linear_log hq ho m _ _).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      by_cases hz : b/m = 0
      · rw [hz,Nat.cast_zero,log_zero]
        positivity
      exact (log_le_log (by positivity) (by exact_mod_cast (Nat.div_le_self b m).trans hb)).trans
        (le_add_of_nonneg_left zero_le_one)
    · have hz : ∀ n ∈ J m, g n * K (m*n) = if c < n then K (m*n) else 0 := by
        intro n hn
        rw [hl n ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1)]
        simp only [ite_mul,one_mul,zero_mul]
      rw [sum_congr rfl hz,← sum_filter,ht]
      exact (linear_interval hq ho m _ _).trans (by linarith)
  have hs : Ioc 0 (min N b) ⊆ Ioc 0 b := Ioc_subset_Ioc le_rfl (min_le_right _ _)
  rw [interval_convolution, ← sum_subset hs (fun m hm h => hcut' m (by
    simp only [mem_Ioc,le_min_iff] at hm h;omega))]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ m ∈ Ioc 0 (min N b), |f m| * (4*(1+log B)))
  · refine sum_le_sum fun m _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he m) (abs_nonneg _)
  rw [← sum_mul]
  have hmass := (sum_le_sum_of_subset_of_nonneg
    (Ioc_subset_Ioc le_rfl (min_le_left N b)) (fun _ _ _ => abs_nonneg _)).trans hf
  exact (mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ 4*(1+log B))).trans_eq (by ring)

-- The geometric series with three terms contributes coefficients 3, -3, 1.
-- Telescope just the ordinary and logarithmic factors at the cutoff c.
set_option maxHeartbeats 1300000 in
private lemma six_tail (B N y c a b : ℕ) (hb : b ≤ B) (hy : y ≤ N) (hN : N ≤ B)
    (hc : c = B/(N+1)) (hk : B < (y+1)^3)
    (q : ℕ) (hq : 0 < q) (ho : q.Coprime 2) :
    let M : ArithmeticFunction ℝ := ⟨fun n => if n ≤ y then
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) n else 0, by simp⟩
    let U : ArithmeticFunction ℝ := ⟨fun n => if n ≤ c then
      (ζ : ArithmeticFunction ℝ) n else 0, by simp⟩
    let L : ArithmeticFunction ℝ := ⟨fun n => if n ≤ c then
      ArithmeticFunction.log n else 0, by simp⟩
    let K (n : ℕ) := (if (n+2)%q=0 then (1:ℝ) else 0) -
      (if n.Coprime q then (1:ℝ) else 0)/q.totient
    |∑ k ∈ Ioc a b, K k * (ArithmeticFunction.vonMangoldt k +
      3 * (M^2 * U * L) k - (M^3 * U^2 * L) k)| ≤ 48 * N * (1+log B)^10 := by
  intro M U L K
  let Z := (ζ : ArithmeticFunction ℝ)
  let T (f : ArithmeticFunction ℝ) := ∑ k ∈ Ioc a b, K k * f k
  let C := 4 * (N:ℝ) * (1+log B)^10
  have hl := log_natCast_nonneg B
  have hM (n : ℕ) (_ : n ≤ B) : |M n| ≤ 1+log B := by
    apply le_trans _ (le_add_of_nonneg_right hl)
    change |if n ≤ y then (ArithmeticFunction.moebius : ArithmeticFunction ℝ) n else 0| ≤ 1
    split
    · rw [ArithmeticFunction.intCoe_apply]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    · norm_num
  have hZ (n : ℕ) (_ : n ≤ B) : |Z n| ≤ 1+log B := by
    apply le_trans _ (le_add_of_nonneg_right hl)
    by_cases hz : n = 0
    · simp [hz]
    · simp [Z,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hz]
  have hU (n : ℕ) (hn : n ≤ B) : |U n| ≤ 1+log B := by
    change |if n ≤ c then Z n else 0| ≤ _
    split
    · exact hZ n hn
    · rw [abs_zero]; positivity
  have hL (n : ℕ) (hn : n ≤ B) : |L n| ≤ 1+log B := by
    change |if n ≤ c then ArithmeticFunction.log n else 0| ≤ _
    split
    · rw [ArithmeticFunction.log_apply,abs_of_nonneg (log_natCast_nonneg _)]
      by_cases hz : n = 0
      · rw [hz,Nat.cast_zero,log_zero]; positivity
      · exact (log_le_log (by positivity) (Nat.cast_le.mpr hn : (n:ℝ) ≤ B)).trans (by linarith)
    · rw [abs_zero]; positivity
  have hlong (m : ℕ) (h : N < m) : b/m ≤ c := by
    rw [hc]
    exact (Nat.div_le_div_right hb).trans (Nat.div_le_div_left h (by omega))
  have hlog (n : ℕ) : (ArithmeticFunction.log - L) n = if c < n then log n else 0 := by
    change ArithmeticFunction.log n - (if n ≤ c then ArithmeticFunction.log n else 0) = _
    simp only [ArithmeticFunction.log_apply]
    split_ifs <;> first | omega | simp
  have hone (n : ℕ) (hn : 0 < n) : (Z - U) n = if c < n then 1 else 0 := by
    change Z n - (if n ≤ c then Z n else 0) = _
    have hz : Z n = 1 := by
      rw [show Z = (ζ : ArithmeticFunction ℝ) by rfl,ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply_ne hn.ne',Nat.cast_one]
    rw [hz]
    split_ifs <;> first | omega | simp
  have m1 := factor_mass B M hM
  have m2 := grow_mass B _ M _ hM m1
  have m3 := grow_mass B _ M _ hM m2
  have t1 : |T (M * ArithmeticFunction.log)| ≤ C := by
    apply complete_factor _ _ _ _ B N 0 hb
      (pack_mass m1 (by decide) hN)
      (fun m hm => Or.inl (if_neg (not_le.mpr (hy.trans_lt hm)))) _ q hq ho
    left
    intro n
    by_cases h : n = 0
    · simp [h]
    · rw [if_pos (Nat.pos_of_ne_zero h),ArithmeticFunction.log_apply]
  have t2 : |T ((Z * (M*M)) * (ArithmeticFunction.log - L))| ≤ C := by
    apply complete_factor _ _ _ _ B N c hb
      (pack_mass (grow_mass B _ Z _ hZ m2) (by decide) hN)
      (fun m hm => Or.inr (hlong m hm)) (Or.inl hlog) q hq ho
  have t3 : |T ((L * (M*M)) * (Z - U))| ≤ C := by
    apply complete_factor _ _ _ _ B N c hb
      (pack_mass (grow_mass B _ L _ hL m2) (by decide) hN)
      (fun m hm => Or.inr (hlong m hm)) (Or.inr hone) q hq ho
  have t4 : |T ((Z * (Z * (M*(M*M)))) * (ArithmeticFunction.log - L))| ≤ C := by
    apply complete_factor _ _ _ _ B N c hb
      (pack_mass (grow_mass B _ Z _ hZ (grow_mass B _ Z _ hZ m3)) (by decide) hN)
      (fun m hm => Or.inr (hlong m hm)) (Or.inl hlog) q hq ho
  have t5 : |T ((L * (Z * (M*(M*M)))) * (Z - U))| ≤ C := by
    apply complete_factor _ _ _ _ B N c hb
      (pack_mass (grow_mass B _ L _ hL (grow_mass B _ Z _ hZ m3)) (by decide) hN)
      (fun m hm => Or.inr (hlong m hm)) (Or.inr hone) q hq ho
  have t6 : |T ((L * (U * (M*(M*M)))) * (Z - U))| ≤ C := by
    apply complete_factor _ _ _ _ B N c hb
      (pack_mass (grow_mass B _ L _ hL (grow_mass B _ U _ hU m3)) (by decide) hN)
      (fun m hm => Or.inr (hlong m hm)) (Or.inr hone) q hq ho
  have he (k : ℕ) (h : k ∈ Ioc a b) :
      ArithmeticFunction.vonMangoldt k + 3 * (M^2 * U * L) k - (M^3 * U^2 * L) k =
      3 * (M * ArithmeticFunction.log) k -
      3 * ((Z * (M*M)) * (ArithmeticFunction.log - L)) k -
      3 * ((L * (M*M)) * (Z - U)) k +
      ((Z * (Z * (M*(M*M)))) * (ArithmeticFunction.log - L)) k +
      ((L * (Z * (M*(M*M)))) * (Z - U)) k +
      ((L * (U * (M*(M*M)))) * (Z - U)) k := by
    let R := 1-M*Z
    have hm : ArithmeticFunction.vonMangoldt k =
        ((∑ j ∈ range 3, R^j) * M * ArithmeticFunction.log) k :=
      mangoldt_series y 3 k (((mem_Ioc.mp h).2.trans hb).trans_lt hk)
    let A := M * ArithmeticFunction.log
    let D := M^2 * U * L
    have hi : (∑ j ∈ range 3, R^j) * M * ArithmeticFunction.log =
        (A + A + A) - (D+D+D) + M^3 * U^2 * L
        - (((Z * (M*M)) * (ArithmeticFunction.log - L)) + ((L * (M*M)) * (Z - U)) +
          ((Z * (M*M)) * (ArithmeticFunction.log - L)) + ((L * (M*M)) * (Z - U)) +
          ((Z * (M*M)) * (ArithmeticFunction.log - L)) + ((L * (M*M)) * (Z - U)))
        + ((Z * (Z * (M*(M*M)))) * (ArithmeticFunction.log - L)) + ((L * (Z * (M*(M*M)))) * (Z - U)) + ((L * (U * (M*(M*M)))) * (Z - U)) := by
      unfold A D R
      rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
      ring
    rw [hm,hi]
    have sub (f g : ArithmeticFunction ℝ) : (f-g) k = f k - g k := rfl
    simp only [A,D,ArithmeticFunction.add_apply,sub]
    ring
  rw [sum_congr rfl (fun k h => congrArg (K k * ·) (he k h))]
  simp only [mul_add (K _),mul_sub (K _),mul_left_comm (K _) (3:ℝ),sum_add_distrib,sum_sub_distrib,
    ← mul_sum]
  unfold T C at t1 t2 t3 t4 t5 t6
  rw [abs_le] at t1 t2 t3 t4 t5 t6 ⊢
  constructor <;> linarith only [t1.1,t1.2,t2.1,t2.2,t3.1,t3.2,t4.1,t4.2,t5.1,t5.2,t6.1,t6.2]

private lemma log_shift_small (x : ℝ) (hx : 3 ≤ x) (hl : 1 ≤ log x)
    (b : ℕ) (hb : (b:ℝ) ≤ 2*x) : 1 + log b ≤ 3 * log x := by
  by_cases h : b = 0
  · rw [h,Nat.cast_zero,log_zero]
    linarith
  have hg := log_le_log (show 0 < (b:ℝ) by positivity) hb
  rw [log_mul (by norm_num) (by linarith)] at hg
  linarith [log_le_log (show (0:ℝ)<2 by norm_num) (show 2 ≤ x by linarith)]

-- There is an exponent gap 1 - 8/13 - 3/8 = 1/104.
private lemma tail_scale (r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, t ≤ 8/13 →
    let B := ⌊2*x⌋₊
    let N := ⌊(2*x)^(3/8:ℝ)⌋₊
    let y := ⌊(2*x)^(1/3:ℝ)⌋₊
    y ≤ N ∧ N ≤ B ∧ B < (y+1)^3 ∧
    (⌊x^t⌋₊:ℝ) * (48 * N * (1+log B)^10) ≤ r*x/log x := by
  have h := (isLittleO_log_rpow_rpow_atTop 11 (by norm_num : (0:ℝ) < 1/104)).bound
    (show 0 < r/(96*3^10) by positivity)
  filter_upwards [h,eventually_ge_atTop (3:ℝ),tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with x hx hx3 hl
  intro t ht B N y
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 1 ≤ 2*x := by linarith
  have hlg : 0 < log x := zero_lt_one.trans_le hl
  have hB : (B:ℝ) ≤ 2*x := Nat.floor_le (by positivity)
  refine ⟨Nat.floor_mono (rpow_le_rpow_of_exponent_le hx2 (by norm_num : (1/3:ℝ) ≤ 3/8)),
    Nat.floor_mono ((rpow_le_rpow_of_exponent_le hx2
      (by norm_num : (3/8:ℝ) ≤ 1)).trans_eq (rpow_one _)),?_,?_⟩
  · have hy : (2*x)^(1/3:ℝ) < (y:ℝ)+1 := Nat.lt_floor_add_one _
    have hp := pow_lt_pow_left₀ hy (by positivity) (by decide : (3:ℕ) ≠ 0)
    rw [← rpow_natCast,← rpow_mul (by positivity : 0 ≤ 2*x),
      show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num, rpow_one] at hp
    exact_mod_cast hB.trans_lt hp
  have hlog : log x ^ 11 ≤ r/(96*3^10) * x^(1/104:ℝ) := by
    change ‖log x ^ (11:ℝ)‖ ≤ r/(96*3^10) * ‖x^(1/104:ℝ)‖ at hx
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
    rw [← Real.rpow_natCast]
    rw [Nat.cast_ofNat]
    exact hx
  have hq : (⌊x^t⌋₊:ℝ) ≤ x^(8/13:ℝ) :=
    (Nat.floor_le (rpow_nonneg hx0.le t)).trans (rpow_le_rpow_of_exponent_le hx1 ht)
  have hn : (N:ℝ) ≤ 2*x^(3/8:ℝ) := by
    apply (Nat.floor_le (by positivity : 0 ≤ (2*x)^(3/8:ℝ))).trans
    rw [mul_rpow (by norm_num) hx0.le]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (3/8:ℝ) ≤ 1)).trans_eq (rpow_one _))
      (by positivity)
  have hL := log_shift_small x hx3 hl B hB
  have hb0 := log_natCast_nonneg B
  apply (le_div_iff₀ hlg).mpr
  calc
    _ ≤ x^(8/13:ℝ) * (48 * (2*x^(3/8:ℝ)) * (3*log x)^10) * log x := by gcongr
    _ = (96*3^10) * (x^(8/13:ℝ) * x^(3/8:ℝ)) * log x ^ 11 := by ring
    _ ≤ (96*3^10) * (x^(8/13:ℝ) * x^(3/8:ℝ)) * (r/(96*3^10) * x^(1/104:ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = r * (x^(8/13:ℝ) * x^(3/8:ℝ) * x^(1/104:ℝ)) := by ring
    _ = _ := by rw [← rpow_add hx0, ← rpow_add hx0]; norm_num

private lemma aggregate_tail (B N y c a b : ℕ) (hb : b ≤ B) (hy : y ≤ N) (hN : N ≤ B)
    (hc : c = B/(N+1)) (hk : B < (y+1)^3)
    (Q : ℕ) (S : Finset ℕ) (hs : S ⊆ (Icc 1 Q).filter (fun d => d.Coprime 2))
    (w : ArithmeticFunction ℝ) (hw : ∀ q, |w q| ≤ 1) :
    let M : ArithmeticFunction ℝ := ⟨fun n => if n ≤ y then
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) n else 0, by simp⟩
    let U : ArithmeticFunction ℝ := ⟨fun n => if n ≤ c then
      (ζ : ArithmeticFunction ℝ) n else 0, by simp⟩
    let L : ArithmeticFunction ℝ := ⟨fun n => if n ≤ c then
      ArithmeticFunction.log n else 0, by simp⟩
    let F (n : ℕ) := ∑ d ∈ S, w d * ((if (n+2)%d=0 then (1:ℝ) else 0) -
      (if n.Coprime d then (1:ℝ) else 0)/d.totient)
    |∑ k ∈ Ioc a b, F k * (ArithmeticFunction.vonMangoldt k +
      3 * (M^2 * U * L) k - (M^3 * U^2 * L) k)| ≤
      Q * (48 * N * (1+log B)^10) := by
  intro M U L F
  let C := 48 * (N:ℝ) * (1+log B)^10
  have hl := log_natCast_nonneg B
  have hc0 : 0 ≤ C := by unfold C; positivity
  have hcard : #S ≤ Q := by
    simpa using card_le_card (hs.trans (filter_subset _ _))
  unfold F
  simp only [sum_mul]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ _ ∈ S, C) (sum_le_sum ?_) ?_
  · intro q hq
    obtain ⟨hq',ho⟩ := mem_filter.mp (hs hq)
    simp only [mul_assoc (w q), ← mul_sum]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw q)).trans
      (six_tail B N y c a b hb hy hN hc hk q (mem_Icc.mp hq').1 ho)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc0

-- Recover the high-modulus prime sum from just the four- and six-factor sums.
set_option maxHeartbeats 1300000 in
private lemma from_truncated (r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop,
    ∀ t : ℝ, t ≤ 8/13 →
    ∀ S : Finset ℕ, S ⊆ (Icc 1 ⌊x^t⌋₊).filter (fun d => d.Coprime 2) →
    ∀ w : ArithmeticFunction ℝ, (∀ q, |w q| ≤ 1) →
    let y := ⌊(2*x)^(1/3:ℝ)⌋₊
    let c := ⌊2*x⌋₊ / (⌊(2*x)^(3/8:ℝ)⌋₊ + 1)
    let M : ArithmeticFunction ℝ := ⟨fun n => if n ≤ y then
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) n else 0, by simp⟩
    let U : ArithmeticFunction ℝ := ⟨fun n => if n ≤ c then
      (ζ : ArithmeticFunction ℝ) n else 0, by simp⟩
    let L : ArithmeticFunction ℝ := ⟨fun n => if n ≤ c then
      ArithmeticFunction.log n else 0, by simp⟩
    let F (n : ℕ) := ∑ d ∈ S, w d * ((if (n+2)%d=0 then (1:ℝ) else 0) -
      (if n.Coprime d then (1:ℝ) else 0)/d.totient)
    (∀ b ≤ ⌊2*x⌋₊, |∑ k ∈ Ioc ⌊x⌋₊ b, F k * (M^2 * U * L) k| ≤ (r/16)*x/log x) →
    (∀ b ≤ ⌊2*x⌋₊, |∑ k ∈ Ioc ⌊x⌋₊ b, F k * (M^3 * U^2 * L) k| ≤ (r/16)*x/log x) →
    let P := (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
    |∑ d ∈ S, w d * ((∑ p ∈ P, if (p+2)%d=0 then (1:ℝ) else 0) - P.card/(d.totient:ℝ))| ≤
      r * (x / (log x)^2) := by
  filter_upwards [remove_log r hr,tail_scale (r/4) (by positivity),
    eventually_ge_atTop (3:ℝ)] with x hremove hsave hx
  intro t ht S hs w hw y c M U L F h4 h6 P
  have hx1 : 1 ≤ x := by linarith
  have hle : ⌊x^t⌋₊ ≤ ⌊x⌋₊ :=
    Nat.floor_mono ((rpow_le_rpow_of_exponent_le hx1 (show t ≤ 1 by linarith)).trans_eq (rpow_one _))
  have sub := (hs.trans (filter_subset _ _)).trans (Icc_subset_Icc le_rfl hle)
  apply hremove S sub w hw
  intro b hb
  obtain ⟨hy,hN,hk,hbound⟩ := hsave t ht
  have herr : |∑ k ∈ Ioc ⌊x⌋₊ b, F k * (ArithmeticFunction.vonMangoldt k +
      3 * (M^2 * U * L) k - (M^3 * U^2 * L) k)| ≤ (r/4)*x/log x :=
    (aggregate_tail _ _ _ _ _ _ hb hy hN rfl hk _ S hs w hw).trans hbound
  simp only [mul_sub (F _),mul_add (F _),mul_left_comm (F _) (3:ℝ),
    sum_sub_distrib,sum_add_distrib,← mul_sum] at herr
  change |∑ k ∈ Ioc ⌊x⌋₊ b, F k * ArithmeticFunction.vonMangoldt k| ≤ _
  have h₁ := abs_le.mp (h4 b hb)
  have h₂ := abs_le.mp (h6 b hb)
  rw [abs_le] at herr ⊢
  rw [show r/2*x/log x = (r/4*x/log x)+4*(r/16*x/log x) by ring]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,herr.1,herr.2]

/-- The four-factor estimate on the remaining odd moduli. -/
def H1 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∀ t : ℝ, t < 1/2 → ∀ A : ℝ, 1 ≤ A → ∃ C > (0:ℝ), ∀ {X : ℝ}, 3 ≤ X →
    (∑ q ∈ Icc 1 ⌊X^t⌋₊, ⨆ a : (ZMod q)ˣ, ⨆ y : Fin (⌊X⌋₊+1),
      |(∑ n ∈ Icc 1 y.val, if (a:ZMod q)=(n:ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
        (∑ n ∈ Icc 1 y.val, ArithmeticFunction.vonMangoldt n)/(q.totient:ℝ)|) ≤
      C*(X/(log X)^A)) →
  (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n) →
    ∀ t:ℝ, t ≤ 8/13 → ∀ η>(0:ℝ), ∀ r>(0:ℝ), ∀ᶠ x:ℝ in atTop,
    let A:=ArithmeticFunction ℝ
    let B(w:A):=∀ n,|w n|≤1
    let e:ℝ:=1/1000000
    let V(f:A)(a:ℝ):=B f∧∀ n,f n≠0→(n:ℝ)≤x^a
    ∀ w:A, B w → ((t=4/7-1/50000∧V w t∧∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→
  ∃ f g,V f (a-d)∧V g (t-a+d+1/2000000000)∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)∨
  (1/2≤t∧∀ a d:ℝ,0<d→d≤e→d≤a→a≤1/3+e→∃ m:ℝ,
  let l:=a-d
  let v:=t-m-l
  let u:=t+d
  1/9≤ m∧m≤2/7∧0≤v∧t-m≤4/9∧2*u-m≤1-1/30000∧2*u+3*m≤2-1/30000∧
  23*u+8*m≤16-1/2500∧23*u+16*m≤18-1/2500∧∃ f g h,V f l∧V g m∧V h v∧w=f*g*h)) →
    let S := (Ioc ⌊x^(499999/1000000:ℝ)⌋₊ ⌊x^t⌋₊).filter (fun d => d.Coprime 2)
    let y := ⌊(2*x)^(1/3:ℝ)⌋₊
    let c := ⌊2*x⌋₊ / (⌊(2*x)^(3/8:ℝ)⌋₊ + 1)
    let M : ArithmeticFunction ℝ := ⟨fun n => if n ≤ y then
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) n else 0, by simp⟩
    let U : ArithmeticFunction ℝ := ⟨fun n => if n ≤ c then
      (ζ : ArithmeticFunction ℝ) n else 0, by simp⟩
    let L : ArithmeticFunction ℝ := ⟨fun n => if n ≤ c then
      ArithmeticFunction.log n else 0, by simp⟩
    let F (n : ℕ) := ∑ d ∈ S, w d * ((if (n+2)%d=0 then (1:ℝ) else 0) -
      (if n.Coprime d then (1:ℝ) else 0)/d.totient)
    ∀ b ≤ ⌊2*x⌋₊, |∑ k ∈ Ioc ⌊x⌋₊ b, F k * (M^2 * U * L) k| ≤ r*x/log x

/-- The six-factor estimate on the remaining odd moduli. -/
def H2 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∀ t : ℝ, t < 1/2 → ∀ A : ℝ, 1 ≤ A → ∃ C > (0:ℝ), ∀ {X : ℝ}, 3 ≤ X →
    (∑ q ∈ Icc 1 ⌊X^t⌋₊, ⨆ a : (ZMod q)ˣ, ⨆ y : Fin (⌊X⌋₊+1),
      |(∑ n ∈ Icc 1 y.val, if (a:ZMod q)=(n:ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
        (∑ n ∈ Icc 1 y.val, ArithmeticFunction.vonMangoldt n)/(q.totient:ℝ)|) ≤
      C*(X/(log X)^A)) →
  (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n) →
    ∀ t:ℝ, t ≤ 8/13 → ∀ η>(0:ℝ), ∀ r>(0:ℝ), ∀ᶠ x:ℝ in atTop,
    let A:=ArithmeticFunction ℝ
    let B(w:A):=∀ n,|w n|≤1
    let e:ℝ:=1/1000000
    let V(f:A)(a:ℝ):=B f∧∀ n,f n≠0→(n:ℝ)≤x^a
    ∀ w:A, B w → ((t=4/7-1/50000∧V w t∧∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→
  ∃ f g,V f (a-d)∧V g (t-a+d+1/2000000000)∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)∨
  (1/2≤t∧∀ a d:ℝ,0<d→d≤e→d≤a→a≤1/3+e→∃ m:ℝ,
  let l:=a-d
  let v:=t-m-l
  let u:=t+d
  1/9≤ m∧m≤2/7∧0≤v∧t-m≤4/9∧2*u-m≤1-1/30000∧2*u+3*m≤2-1/30000∧
  23*u+8*m≤16-1/2500∧23*u+16*m≤18-1/2500∧∃ f g h,V f l∧V g m∧V h v∧w=f*g*h)) →
    let S := (Ioc ⌊x^(499999/1000000:ℝ)⌋₊ ⌊x^t⌋₊).filter (fun d => d.Coprime 2)
    let y := ⌊(2*x)^(1/3:ℝ)⌋₊
    let c := ⌊2*x⌋₊ / (⌊(2*x)^(3/8:ℝ)⌋₊ + 1)
    let M : ArithmeticFunction ℝ := ⟨fun n => if n ≤ y then
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) n else 0, by simp⟩
    let U : ArithmeticFunction ℝ := ⟨fun n => if n ≤ c then
      (ζ : ArithmeticFunction ℝ) n else 0, by simp⟩
    let L : ArithmeticFunction ℝ := ⟨fun n => if n ≤ c then
      ArithmeticFunction.log n else 0, by simp⟩
    let F (n : ℕ) := ∑ d ∈ S, w d * ((if (n+2)%d=0 then (1:ℝ) else 0) -
      (if n.Coprime d then (1:ℝ) else 0)/d.totient)
    ∀ b ≤ ⌊2*x⌋₊, |∑ k ∈ Ioc ⌊x⌋₊ b, F k * (M^3 * U^2 * L) k| ≤ r*x/log x

section
set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4.H2 := by
  intro h4 h6 hρ hBV hM
  have major := prime_majorant hBV
  refine ⟨ordinary major,?_⟩
  intro A B e t ht η hη r hr
  have hs : 0 < r/2 := by positivity
  have hc : 0 < r/2/16 := by positivity
  filter_upwards [small_moduli major (r/2) hs, from_truncated (r/2) hs,
    h4 hρ hBV hM t ht η hη _ hc,h6 hρ hBV hM t ht η hη _ hc,
    eventually_ge_atTop (3:ℝ)] with x hsmall hlarge hfour hsix hx
  intro V w hw hadm P
  let D := ⌊x^(499999/1000000:ℝ)⌋₊
  let Q := ⌊x^t⌋₊
  let S := (Icc 1 D).filter (fun q => q.Coprime 2)
  let T := (Ioc D Q).filter (fun q => q.Coprime 2)
  let F (q : ℕ) := w q * ((∑ p ∈ P, if (p+2)%q=0 then (1:ℝ) else 0) -
    P.card/(q.totient:ℝ))
  have hlow : |∑ q ∈ S, F q| ≤ (r/2)*(x/(log x)^2) := hsmall w hw
  rcases hadm with he | hf
  · subst t
    exact hlow.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have ht0 : 499999/1000000 ≤ t := by
    rcases hf with hf | hf <;> linarith only [hf.1]
  have hd : D ≤ Q := Nat.floor_mono
    (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) ht0)
  have hdis : Disjoint S T := by
    refine disjoint_left.mpr fun q hq hq' => ?_
    exact (mem_Ioc.mp (mem_filter.mp hq').1).1.not_ge (mem_Icc.mp (mem_filter.mp hq).1).2
  have hu : (Icc 1 Q).filter (fun q => q.Coprime 2) = S ∪ T := by
    ext q
    simp only [S,T,mem_filter,mem_Icc,mem_Ioc,mem_union]
    constructor
    · rintro ⟨⟨hq,hq'⟩,ho⟩
      rcases le_or_gt q D with h | h
      · exact Or.inl ⟨⟨hq,h⟩,ho⟩
      · exact Or.inr ⟨⟨h,hq'⟩,ho⟩
    · rintro (⟨⟨hq,hq'⟩,ho⟩ | ⟨⟨hq,hq'⟩,ho⟩)
      · exact ⟨⟨hq,hq'.trans hd⟩,ho⟩
      · exact ⟨⟨(Nat.zero_le D).trans_lt hq,hq'⟩,ho⟩
  have hsub : T ⊆ (Icc 1 Q).filter (fun q => q.Coprime 2) := by
    rw [hu]; exact subset_union_right
  have hhigh : |∑ q ∈ T, F q| ≤ (r/2)*(x/(log x)^2) :=
    hlarge t ht T hsub w hw (hfour w hw hf) (hsix w hw hf)
  change |∑ q ∈ (Icc 1 Q).filter (fun q => q.Coprime 2), F q| ≤ _
  rw [hu,sum_union hdis]
  exact (abs_add_le _ _).trans ((add_le_add hlow hhigh).trans_eq (by ring))

end

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R2

import OMAReductions.R_Erdos368_erdos_368_upper_bound_R1
import Mathlib

-- Reduction Erdos368.erdos_368.upper_bound.R1.H2.R2 of step Erdos368.erdos_368.upper_bound.R1.H2
-- Credit: @MonMothma1ABY

/-!
# A signed Fourier criterion for smooth neighbours

Use the interval [X, 2X) and the common strict cutoff at its left endpoint.
Take the unnormalised finite Fourier transform modulo X+1. The empty
prime set indexes the zero frequency, which contributes |A|². For a
squarefree order d, group all the characters of order d together.
The real part of the first character value gives each frequency its sign.

The two estimates below are hypotheses. Here is the motivation for the
constant in H1. Put a = k/(2k+1). A local model with probability p^(a-1)
at zero modulo p and the remaining mass spread evenly among nonzero
classes has nontrivial Fourier coefficient (p^a-1)/(p-1). Summing the
first character values over the nontrivial characters gives -1. This
predicts the negative square in the prime factor of the model. H1 asks
only for the resulting lower bound at each fixed squarefree order.

H2 concerns the signed sum over all the remaining orders. The cutoff
may depend on the tolerance, but has to stay fixed as X grows. In
particular, it cannot be chosen by inspecting the prime factors of each
successive X+1. This cancellation estimate is the main open obstacle.

The proof bounds the finite products uniformly away from zero, then
chooses the cutoff, then the error at each of its finitely many orders.
Orthogonality and the vacant residue give actual neighbours, without
any estimate for the size of A or an assumption about wraparound.
-/

open Finset Filter
open scoped BigOperators Nat
noncomputable section

namespace OMA.R_Erdos368_erdos_368_upper_bound_R1_H2_R2

/-- A fixed squarefree order estimate. The scale X tends to infinity
through X ≡ -1 modulo the fixed product. Only the finitely many additive
characters of this one order enter the estimate. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop, (∏ p ∈ S, p) ∣ X+1 →
    let A := (Ico X (2*X)).filter (fun n =>
      ∀ p : ℕ, p ∈ n.primeFactors → (p:ℝ)^k < Real.log (X:ℝ) ^ (2*k+1))
    let w := fun r : ZMod (X+1) => (ZMod.stdAddChar r).re *
      ‖∑ n ∈ A, ZMod.stdAddChar (r * (n : ZMod (X+1)))‖ ^ 2
    let a : ℝ := (k:ℝ) / (2*k+1)
    ((∏ p ∈ S, -((((p:ℝ)^a - 1)/(p-1:ℝ))^2)) - ε) * (A.card:ℝ)^2 ≤
      ∑ r : ZMod (X+1) with addOrderOf r = ∏ p ∈ S, p, w r

/-- One-sided control of the complementary frequencies. For each tolerance
the finite cutoff P is fixed before the unbounded sequence of scales.
There is no requirement of absolute cancellation or of a rate. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ δ : ℝ, 0 < δ →
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧
    ∀ Y : ℕ, ∃ X : ℕ, Y ≤ X ∧ (∏ p ∈ P, p) ∣ X+1 ∧
    let A := (Ico X (2*X)).filter (fun n =>
      ∀ p : ℕ, p ∈ n.primeFactors → (p:ℝ)^k < Real.log (X:ℝ) ^ (2*k+1))
    let w := fun r : ZMod (X+1) => (ZMod.stdAddChar r).re *
      ‖∑ n ∈ A, ZMod.stdAddChar (r * (n : ZMod (X+1)))‖ ^ 2
    let major := P.powerset.biUnion (fun S =>
      (univ : Finset (ZMod (X+1))).filter (fun r => addOrderOf r = ∏ p ∈ S, p))
    (-(δ * (A.card:ℝ)^2) < ∑ r ∈ majorᶜ, w r)

/-- The signed spectral weight is the real part of a character times a
squared modulus. Summing it over the whole group detects displacement one. -/
theorem weight_expand {X : ℕ} (A : Finset ℕ) (r : ZMod (X+1)) :
    (ZMod.stdAddChar r).re *
      ‖∑ a ∈ A, ZMod.stdAddChar (r * (a : ZMod (X+1)))‖ ^ 2 =
    ∑ a ∈ A, ∑ b ∈ A, (ZMod.stdAddChar (r * ((a : ZMod (X+1)) + 1 - (b : ZMod (X+1))))).re := by
  let c := ZMod.stdAddChar (N := X+1)
  let z := ∑ a ∈ A, c (r * (a : ZMod (X+1)))
  have h : (c r).re * ‖z‖ ^ 2 = (c r * (z * starRingEnd ℂ z)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [show (ZMod.stdAddChar r).re * ‖∑ a ∈ A, ZMod.stdAddChar (r * (a : ZMod (X+1)))‖ ^ 2 =
      (c r * (z * starRingEnd ℂ z)).re from h]
  dsimp only [z]
  rw [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only [c]
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- Reducing modulo X+1 leaves a vacant residue between the two ends
of [X,2X), so a cyclic successor within this interval is a real successor. -/
theorem unwrap {a b X : ℕ} (ha : a ∈ Ico X (2*X)) (hb : b ∈ Ico X (2*X))
    (h : (a : ZMod (X+1)) + 1 - b = 0) : a + 1 = b := by
  rw [mem_Ico] at ha hb
  have e : ((↑(a-X+1) : ZMod (X+1))) = ↑(b-X) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub ha.1, Nat.cast_sub hb.1]
    rw [show (a : ZMod (X+1)) - X + 1 = (a : ZMod (X+1)) + 1 - X by ring,
      sub_eq_zero.mp h]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : a-X+1 < X+1),
    Nat.mod_eq_of_lt (by omega : b-X < X+1)] at e
  omega

theorem adjacent_of_pos {X : ℕ} {A : Finset ℕ} (hA : A ⊆ Ico X (2*X))
    (h : 0 < ∑ r : ZMod (X+1), (ZMod.stdAddChar r).re *
      ‖∑ a ∈ A, ZMod.stdAddChar (r * (a : ZMod (X+1)))‖ ^ 2) :
    ∃ a ∈ A, a+1 ∈ A := by
  by_contra! hn
  have hz (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) :
      (∑ r : ZMod (X+1), (ZMod.stdAddChar (r * ((a : ZMod (X+1)) + 1 - (b : ZMod (X+1))))).re) = 0 := by
    have hne : (a : ZMod (X+1)) + 1 - b ≠ 0 := fun h0 =>
      hn a ha ((unwrap (hA ha) (hA hb) h0).symm ▸ hb)
    rw [← Complex.re_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),
      if_neg hne, Nat.cast_zero, Complex.zero_re]
  simp_rw [weight_expand] at h
  rw [sum_comm] at h
  refine h.ne' (sum_eq_zero fun a ha => ?_)
  rw [sum_comm]
  exact sum_eq_zero (hz a ha)

/-- The square of the proposed local Fourier bias is dominated by a
summable p-series whenever the smoothness exponent is strictly above 2. -/
theorem local_bound {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (ha' : a+a < 1) :
    (((p:ℝ) ^ a - 1) / (p - 1 : ℝ)) ^ 2 ≤ 1 / (p:ℝ) ^ ((1-a)+(1-a)) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : (0:ℝ) < p := by linarith
  have h1 : (1:ℝ) ≤ p := by linarith
  have hj := Real.one_le_rpow h1 ha
  have hi := Real.one_le_rpow h1 (show 0 ≤ 1-a by linarith)
  have eq : (p:ℝ)^a * (p:ℝ)^(1-a) = p := by
    rw [← Real.rpow_add hp', show a+(1-a) = 1 by ring, Real.rpow_one]
  have le : ((p:ℝ)^a - 1) / (p-1:ℝ) ≤ 1 / (p:ℝ)^(1-a) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity), sub_mul, eq]
    linarith
  have hh := pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) le 2
  rw [div_pow (1:ℝ), one_pow, sq ((p:ℝ)^(1-a)), ← Real.rpow_add hp'] at hh
  exact hh

theorem exp_lower {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1/2) :
    Real.exp (- (2*u)) ≤ 1-u := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*u))
    (show 0 ≤ 1-u by linarith)
  nlinarith [show 0 ≤ u * (1-2*u) by nlinarith]

/-- A positive bound independent of the finite set of local factors. -/
theorem product_lower {a : ℝ} (ha : 0 ≤ a) (ha' : a+a < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
      c ≤ ∏ p ∈ P, (1 + -((((p:ℝ)^a - 1)/(p-1:ℝ))^2)) := by
  let s := (1-a)+(1-a)
  let u := fun p : ℕ => 1 / (p:ℝ)^s
  have hs : 1 < s := by dsimp [s]; linarith
  have hu : Summable u := Real.summable_one_div_nat_rpow.mpr hs
  refine ⟨Real.exp (-(2 * ∑' p, u p)), Real.exp_pos _, ?_⟩
  intro P hP
  have ht := hu.sum_le_tsum P (fun p _ => by unfold u; positivity)
  calc
    _ ≤ Real.exp (-(2 * ∑ p ∈ P, u p)) := Real.exp_le_exp.mpr (by linarith)
    _ = ∏ p ∈ P, Real.exp (-(2 * u p)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le) (fun p hp => ?_)
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
      have h3 : (2:ℝ) ≤ (p:ℝ)^s := by
        apply h2.trans
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (show 1 ≤ (p:ℝ) by linarith) hs.le
      have hl : u p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h3
      exact (exp_lower (by unfold u; positivity) hl).trans (by
        rw [← sub_eq_add_neg]
        exact sub_le_sub_left (local_bound (hP p hp) ha ha') 1)

/-- Distinct subsets of a finite prime set index disjoint sets of frequencies. -/
theorem disjoint_orders (X : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    (↑P.powerset : Set (Finset ℕ)).PairwiseDisjoint
      (fun S => (univ : Finset (ZMod (X+1))).filter
        (fun r => addOrderOf r = ∏ p ∈ S, p)) := by
  intro S hS T hT hne
  apply Finset.disjoint_left.mpr
  intro r h1 h2
  have he : (∏ p ∈ S, p) = ∏ p ∈ T, p :=
    (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
  apply hne
  have hs : ∀ p ∈ S, Nat.Prime p :=
    fun p hp => hP p (mem_powerset.mp hS hp)
  have ht : ∀ p ∈ T, Nat.Prime p :=
    fun p hp => hP p (mem_powerset.mp hT hp)
  exact (Nat.primeFactors_prod hs).symm.trans
    ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod ht))

/-- Aggregate the errors on the finite set of orders. The admissible error
for each fixed order can be chosen after the finite set P is known. -/
theorem sum_packets {X : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (w : ZMod (X+1) → ℝ) (b : ℕ → ℝ) (m c : ℝ) (hm : 0 ≤ m)
    (hc : c ≤ ∏ p ∈ P, (1 + -b p))
    (h : ∀ S ∈ P.powerset, ((∏ p ∈ S, -b p) - c / 2 / P.powerset.card) * m ≤
      ∑ r : ZMod (X+1) with addOrderOf r = ∏ p ∈ S, p, w r) :
    c / 2 * m ≤ ∑ r ∈ P.powerset.biUnion (fun S =>
      (univ : Finset (ZMod (X+1))).filter (fun r => addOrderOf r = ∏ p ∈ S, p)), w r := by
  rw [sum_biUnion (disjoint_orders X hP)]
  refine le_trans ?_ (sum_le_sum h)
  rw [← Finset.sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [Finset.prod_one_add (f := fun p => -b p)] at hc
  have hn : (P.powerset.card : ℝ) ≠ 0 := by simp
  rw [mul_div_cancel₀ _ hn]
  exact mul_le_mul_of_nonneg_right (by linarith) hm

theorem arithmetic_transfer {X k n : ℕ} (hX : 1 ≤ X) (hn : X ≤ n)
    (ha : ∀ p ∈ n.primeFactors, (p : ℝ)^k < Real.log (X:ℝ) ^ (2*k+1))
    (hb : ∀ p ∈ (n+1).primeFactors, (p : ℝ)^k < Real.log (X:ℝ) ^ (2*k+1)) :
    ∀ p : ℕ, p.Prime → p ∣ n * (n+1) → (p : ℝ)^k < Real.log (n:ℝ) ^ (2*k+1) := by
  intro p hp hd
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have he := Real.log_le_log (show (0:ℝ) < X by linarith) (show (X:ℝ) ≤ n by exact_mod_cast hn)
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (Real.log_nonneg hx) he _)
  rcases hp.dvd_mul.mp hd with h | h
  · exact ha p (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩)
  · exact hb p (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩)

theorem main : H1 → H2 → OMA.R_Erdos368_erdos_368_upper_bound_R1.H2 := by
  intro hlocal htail k hk N
  let a : ℝ := (k:ℝ) / (2*k+1)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a+a < 1 := by
    unfold a
    rw [← add_div, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨c, hc, hprod⟩ := product_lower ha ha'
  obtain ⟨P, hP, hseq⟩ := htail k hk (c/2) (by positivity)
  let b := fun p : ℕ => (((p:ℝ)^a - 1)/(p-1:ℝ))^2
  let ε := c / 2 / P.powerset.card
  have hε : 0 < ε := by
    have hn : 0 < P.powerset.card := by simp
    unfold ε
    positivity
  have hall : ∀ᶠ X : ℕ in Filter.atTop, ∀ S ∈ P.powerset, (∏ p ∈ S, p) ∣ X+1 →
      let A := (Ico X (2*X)).filter (fun n =>
      ∀ p : ℕ, p ∈ n.primeFactors → (p:ℝ)^k < Real.log (X:ℝ) ^ (2*k+1))
      let w := fun r : ZMod (X+1) => (ZMod.stdAddChar r).re *
      ‖∑ n ∈ A, ZMod.stdAddChar (r * (n : ZMod (X+1)))‖ ^ 2
      ((∏ p ∈ S, -b p) - ε) * (A.card:ℝ)^2 ≤
        ∑ r : ZMod (X+1) with addOrderOf r = ∏ p ∈ S, p, w r := by
    apply (Finset.eventually_all _).mpr
    intro S hS
    exact hlocal k hk S (fun p hp => hP p (mem_powerset.mp hS hp)) ε hε
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hall
  obtain ⟨X, hX, hd, hrest⟩ := hseq (max Y (max N 1))
  let A := (Ico X (2*X)).filter (fun n =>
      ∀ p : ℕ, p ∈ n.primeFactors → (p:ℝ)^k < Real.log (X:ℝ) ^ (2*k+1))
  let w := fun r : ZMod (X+1) => (ZMod.stdAddChar r).re *
      ‖∑ n ∈ A, ZMod.stdAddChar (r * (n : ZMod (X+1)))‖ ^ 2
  let major := P.powerset.biUnion (fun S =>
      (univ : Finset (ZMod (X+1))).filter (fun r => addOrderOf r = ∏ p ∈ S, p))
  have hfirst : c / 2 * (A.card:ℝ)^2 ≤ ∑ r ∈ major, w r := by
    refine sum_packets hP w b _ c (sq_nonneg _) (hprod P hP) ?_
    intro S hS
    exact hY X (by omega) S hS (dvd_trans
      (Finset.prod_dvd_prod_of_subset S P (fun p => p) (mem_powerset.mp hS)) hd)
  change -(c / 2 * (A.card:ℝ)^2) < ∑ r ∈ majorᶜ, w r at hrest
  have hpos : 0 < ∑ r, w r := by
    rw [← sum_add_sum_compl major w]
    linarith
  have hsub : A ⊆ Ico X (2*X) := filter_subset _ _
  obtain ⟨n, hn, hn'⟩ := adjacent_of_pos hsub hpos
  have hlow := (mem_Ico.mp (hsub hn)).1
  exact ⟨n, by omega, arithmetic_transfer (by omega : 1 ≤ X) hlow
    (mem_filter.mp hn).2 (mem_filter.mp hn').2⟩

end OMA.R_Erdos368_erdos_368_upper_bound_R1_H2_R2

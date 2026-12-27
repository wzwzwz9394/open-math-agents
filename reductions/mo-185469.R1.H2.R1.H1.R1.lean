import OMAReductions.R_mo_185469_R1_H2_R1
import Mathlib

/-! # Exact 3-adic lifting and a two-estimate sieve for Jagy's cubic -/

-- Reduction mo-185469.R1.H2.R1.H1.R1 of step mo-185469.R1.H2.R1.H1
-- Credit: @kumagi

-- Source: https://mathoverflow.net/questions/185469
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/334467
-- Source: https://github.com/kumagi/open-math-agents/blob/3b256eb40746ee1c242c9e915f680773ff9228c0/reductions/mo-185469.R1.H2.R1.H2.R1.lean
-- Credit: @kumagi for the factor packaging and cubic change of variable from PR #380457.

namespace OMA.R_mo_185469_R1_H2_R1_H1_R1

open Filter

/-
The classes 1,2,4,8 form the splitting subgroup modulo 15. On the
interval [X²,2X²), sieve out primes outside this subgroup up to X.
V is the product of the exact local survival densities. H1 asks for
a lower estimate on the survivors. H2 controls a first moment only,
counting the remaining unwanted prime factors with multiplicity.
Both estimates are hypotheses. Their constants leave a margin because
exactly one such factor is impossible for a product in the subgroup.

The local construction uses m modulo 27 to force exactly two factors
of 3 in the residual. This removes the auxiliary prime needed in the
other branch. The form reduction and pairing arguments below are
reused from the companion submission credited above.
-/

/-- Small-prime sieve lower bound on all sufficiently large intervals. -/
def H1 : Prop :=
  ∀ A B C D : ℤ, 0 < A → B^2 < 3*A*C → IsCoprime (6*A) D →
    30 ∣ A → 30 ∣ B → 30 ∣ C → (D%15=1 ∨ D%15=4) →
    (∀ x y : ℤ, y ≠ 0 → A*x^3 + B*x^2*y + C*x*y^2 + D*y^3 ≠ 0) →
    ∀ᶠ X : ℕ in atTop,
    let F (x : ℕ) : ℤ := A*x^3+B*x^2+C*x+D
    let P := (Finset.Icc 2 X).filter fun p : ℕ => p.Prime ∧ ¬ (p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8)
    let S := (Finset.Ico (X^2) (2*X^2)).filter fun x =>
      0 < F x ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ F x
    let V := ∏ p ∈ P,
      (1 - (((Finset.range p).filter fun a => (p : ℤ) ∣ F a).card : ℝ) / p)
    3 * (X : ℝ)^2 * V ≤ 4 * (S.card : ℝ)

/-- First moment bound along an unbounded sequence of intervals. -/
def H2 : Prop :=
  ∀ A B C D : ℤ, 0 < A → B^2 < 3*A*C → IsCoprime (6*A) D →
    30 ∣ A → 30 ∣ B → 30 ∣ C → (D%15=1 ∨ D%15=4) →
    (∀ x y : ℤ, y ≠ 0 → A*x^3 + B*x^2*y + C*x*y^2 + D*y^3 ≠ 0) →
    ∃ᶠ X : ℕ in atTop,
    let F (x : ℕ) : ℤ := A*x^3+B*x^2+C*x+D
    let P := (Finset.Icc 2 X).filter fun p : ℕ => p.Prime ∧ ¬ (p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8)
    let S := (Finset.Ico (X^2) (2*X^2)).filter fun x =>
      0 < F x ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ F x
    let V := ∏ p ∈ P,
      (1 - (((Finset.range p).filter fun a => (p : ℤ) ∣ F a).card : ℝ) / p)
    let bad (p : ℕ) : ℕ := if p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8 then 0 else 1
    3 * (∑ x ∈ S, (((F x).toNat.primeFactorsList.map bad).sum : ℝ)) ≤
      4 * (X : ℝ)^2 * V

theorem mul_classes {a b : ℕ} (h : a%15=1 ∨ a%15=2 ∨ a%15=4 ∨ a%15=8) :
    ((a*b)%15=1 ∨ (a*b)%15=2 ∨ (a*b)%15=4 ∨ (a*b)%15=8) ↔
      (b%15=1 ∨ b%15=2 ∨ b%15=4 ∨ b%15=8) := by
  rw [Nat.mul_mod]
  rcases h with h|h|h|h <;> rw [h] <;> omega

theorem single_excluded (L : List ℕ) :
    let bad (p : ℕ) : ℕ := if p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8 then 0 else 1
    ((L.map bad).sum=0 → (L.prod%15=1 ∨ L.prod%15=2 ∨ L.prod%15=4 ∨ L.prod%15=8)) ∧
    ((L.map bad).sum=1 → ¬ (L.prod%15=1 ∨ L.prod%15=2 ∨ L.prod%15=4 ∨ L.prod%15=8)) := by
  let bad (p : ℕ) : ℕ := if p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8 then 0 else 1
  induction L with
  | nil => simp
  | cons p L ih =>
    dsimp only at ih ⊢
    rw [List.map_cons, List.sum_cons, List.prod_cons]
    by_cases h : p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8
    · rw [if_pos h, zero_add, mul_classes h]
      exact ih
    · rw [if_neg h]
      constructor
      · intro e; omega
      · intro e prod
        have g := ih.1 (by omega)
        rw [mul_comm] at prod
        exact h ((mul_classes g).mp prod)

theorem good_factors {N : ℕ} (cls : N%15=1 ∨ N%15=4)
    (lt : (N.primeFactorsList.map (fun p => if p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8 then 0 else 1)).sum < 2) :
    ∀ p : ℕ, p.Prime → p ∣ N → p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8 := by
  have nz : N ≠ 0 := by omega
  have h := (single_excluded N.primeFactorsList).2
  rw [Nat.prod_primeFactorsList nz] at h
  have zero : (N.primeFactorsList.map (fun p => if p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8 then 0 else 1)).sum=0 := by
    by_contra ne
    exact h (by omega) (by omega)
  intro p prime dv
  have mem := (Nat.mem_primeFactorsList nz).mpr ⟨prime,dv⟩
  by_contra fail
  have one : 1 ∈ N.primeFactorsList.map (fun p => if p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8 then 0 else 1) :=
    List.mem_map.mpr ⟨p,mem,if_neg fail⟩
  exact (by decide : (1 : ℕ) ≠ 0) (List.sum_eq_zero_iff.mp zero _ one)

-- Positivity of every local density is unconditional. If the whole
-- residue system were forbidden, the third difference would force
-- the modulus to divide both D and 6A.
theorem local_positive (A B C D : ℤ) (cop : IsCoprime (6*A) D)
    (p : ℕ) (big : 2 ≤ p) :
    let F (x : ℕ) : ℤ := A*x^3+B*x^2+C*x+D
    0 < 1 - (((Finset.range p).filter fun a => (p : ℤ) ∣ F a).card : ℝ) / p := by
  let F (x : ℕ) : ℤ := A*x^3+B*x^2+C*x+D
  have proper : (Finset.range p).filter (fun a => (p : ℤ) ∣ F a) ⊂ Finset.range p := by
    refine ⟨Finset.filter_subset _ _,?_⟩
    intro bad
    have all (x : ℕ) (hx : x < p) : (p : ℤ) ∣ F x :=
      (Finset.mem_filter.mp (bad (Finset.mem_range.mpr hx))).2
    have dD : (p : ℤ) ∣ D := by simpa [F] using all 0 (by omega)
    have dA : (p : ℤ) ∣ 6*A := by
      by_cases small : p ≤ 3
      · apply dvd_mul_of_dvd_left
        interval_cases p <;> decide
      have diff := dvd_sub (dvd_add (dvd_sub (all 3 (by omega))
        (dvd_mul_of_dvd_right (all 2 (by omega)) 3))
        (dvd_mul_of_dvd_right (all 1 (by omega)) 3)) dD
      rw [show 6*A = F 3 - 3*F 2 + 3*F 1 - D by unfold F; push_cast; ring]
      exact diff
    have unit := Int.isUnit_iff.mp (cop.isUnit_of_dvd' dA dD)
    omega
  have bound := Finset.card_lt_card proper
  rw [Finset.card_range] at bound
  apply sub_pos.mpr
  apply (div_lt_one (by exact_mod_cast (show 0 < p by omega) : (0 : ℝ) < p)).mpr
  exact_mod_cast bound

-- If the average is below two, many entries have defect at most one.
theorem short_list (S : Finset ℕ) (f : ℕ → ℕ) (M : ℝ)
    (positive : 0 < M) (low : 3*M ≤ 4*(S.card : ℝ))
    (high : 3*(∑ x ∈ S, (f x : ℝ)) ≤ 4*M) :
    M ≤ 12*(((S.filter fun x => f x < 2).card) : ℝ) ∧ ∃ x ∈ S, f x < 2 := by
  have lower : 2*(S.card : ℝ) ≤ (∑ x ∈ S, (f x : ℝ)) +
      2*(((S.filter fun x => f x < 2).card) : ℝ) := by
    rw [← Finset.sum_boole, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, (2 : ℝ) := by simp [mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with h
        · linarith [Nat.cast_nonneg (α:=ℝ) (f i)]
        · exact_mod_cast (show 2 ≤ f i + 2*0 by omega)
  have h : M ≤ 12*(((S.filter fun x => f x < 2).card) : ℝ) := by linarith
  have pos : (0 : ℝ) < ((S.filter fun x => f x < 2).card : ℝ) := by linarith
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp pos)
  exact ⟨h,x,Finset.mem_filter.mp hx⟩

theorem cubic_sieve (small : H1) (tail : H2) (T : ℕ) :
  ∀ A B C D : ℤ, 0 < A → B^2 < 3*A*C → IsCoprime (6*A) D →
    30 ∣ A → 30 ∣ B → 30 ∣ C → (D%15=1 ∨ D%15=4) →
    (∀ x y : ℤ, y ≠ 0 → A*x^3 + B*x^2*y + C*x*y^2 + D*y^3 ≠ 0) →
    ∃ (x : ℤ) (N : ℕ), (T : ℤ) ≤ x ∧ A*x^3+B*x^2+C*x+D = (N : ℤ) ∧
      ∀ p : ℕ, p.Prime → p ∣ N → p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8 := by
  intro A B C D pos inc cop ha hb hc hd irreducible
  have lower := small A B C D pos inc cop ha hb hc hd irreducible
  have upper := tail A B C D pos inc cop ha hb hc hd irreducible
  obtain ⟨X,hi,lo,large⟩ :=
    (upper.and_eventually (lower.and (eventually_ge_atTop (T+1)))).exists
  let F (x : ℕ) : ℤ := A*x^3+B*x^2+C*x+D
  let P := (Finset.Icc 2 X).filter fun p : ℕ => p.Prime ∧ ¬ (p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8)
  let S := (Finset.Ico (X^2) (2*X^2)).filter fun x =>
    0 < F x ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ F x
  let V := ∏ p ∈ P,
    (1 - (((Finset.range p).filter fun a => (p : ℤ) ∣ F a).card : ℝ) / p)
  let bad (p : ℕ) : ℕ := if p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8 then 0 else 1
  let defect (x : ℕ) := ((F x).toNat.primeFactorsList.map bad).sum
  have vp : 0 < V := by
    apply Finset.prod_pos
    intro p hp
    exact local_positive A B C D cop p (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have xp : 0 < X := by omega
  obtain ⟨x,mem,lt⟩ := (short_list S defect ((X : ℝ)^2*V) (by positivity)
    (by rw [← mul_assoc]; exact lo) (by rw [← mul_assoc]; exact hi)).2
  have hx := (Finset.mem_Ico.mp (Finset.mem_filter.mp mem).1).1
  have positive : 0 < F x := (Finset.mem_filter.mp mem).2.1
  have eq : F x = ((F x).toNat : ℤ) := (Int.toNat_of_nonneg positive.le).symm
  have r : D ≡ F x [ZMOD 15] := by
    apply Int.ModEq.of_dvd (by decide : (15 : ℤ) ∣ 30)
    unfold F
    rw [Int.modEq_iff_dvd,add_sub_cancel_right]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _))
      (dvd_mul_of_dvd_left hc _)
  have tx : T ≤ x := by nlinarith
  refine ⟨x,(F x).toNat,by exact_mod_cast tx,eq,good_factors ?_ lt⟩
  unfold Int.ModEq at r
  omega

theorem shift_mod {a b d : ℤ} (h : a ≡ b [ZMOD d]) (m : ℤ) :
    m-a^3-3*a ≡ m-b^3-3*b [ZMOD d] :=
  ((h.pow 3).sub_left m).sub (h.mul_left 3)

-- Adding 3u to t changes the cubic by 9(t²+1)u modulo 27.
theorem lift_nine (m : ℤ) (cls : m%9=0 ∨ m%9=4 ∨ m%9=5) :
    ∃ r : ℤ, m-r^3-3*r ≡ 9 [ZMOD 27] := by
  obtain ⟨t,ht,root⟩ : ∃ t : ℤ, (t=0 ∨ t=1 ∨ t= -1) ∧ 9 ∣ m-t^3-3*t := by
    rcases cls with h|h|h
    · exact ⟨0,.inl rfl,by norm_num; omega⟩
    · exact ⟨1,.inr (.inl rfl),by norm_num; omega⟩
    · exact ⟨-1,.inr (.inr rfl),by norm_num; omega⟩
  obtain ⟨k,hk⟩ := root
  let u := (t^2+1)*(k-1)
  have step : (t^2+1)*u ≡ k-1 [ZMOD 3] := by
    unfold u Int.ModEq
    rcases ht with h|h|h <;> rw [h] <;> norm_num <;> omega
  obtain ⟨b,hb⟩ := step.dvd
  refine ⟨t+3*u,Int.modEq_iff_dvd.mpr ⟨t*u^2+u^3-b,?_⟩⟩
  linear_combination -hk - 9*hb

theorem divide36 (N : ℤ) (h₂₇ : N%27=9) (h₈ : N%8=4)
    (h₅ : N%5=1 ∨ N%5=4) :
    ∃ h : ℤ, N=36*h ∧ h%2=1 ∧ h%3=1 ∧ (h%5=1 ∨ h%5=4) := by
  have nine : 9 ∣ N := by omega
  have four : 4 ∣ N := by omega
  have co : IsCoprime (9 : ℤ) 4 := ⟨1,-2,by norm_num⟩
  obtain ⟨t,e⟩ := co.mul_dvd nine four
  change N=36*t at e
  subst N
  exact ⟨t,rfl,by omega,by omega,by omega⟩

theorem divide9 (N : ℤ) (h₂₇ : N%27=9) (h₂ : N%2=1)
    (h₅ : N%5=1 ∨ N%5=4) :
    ∃ h : ℤ, N=9*h ∧ h%2=1 ∧ h%3=1 ∧ (h%5=1 ∨ h%5=4) := by
  obtain ⟨t,e⟩ : 9 ∣ N := by omega
  subst N
  exact ⟨t,rfl,by omega,by omega,by omega⟩

theorem parity_odd (m z : ℤ) (even : m%2≠0) : (m-z^3-3*z)%2=1 := by
  have b : z ≡ z%2 [ZMOD 2] := by simp [Int.ModEq]
  have e := shift_mod b m
  unfold Int.ModEq at e
  rcases (show z%2=0 ∨ z%2=1 by omega) with h|h <;> rw [h] at e <;> norm_num at e <;> omega

theorem exact_factor (m : ℤ) (cls : m%9=0 ∨ m%9=4 ∨ m%9=5) :
    ∃ w q h : ℤ, (q=9 ∨ q=36) ∧ m-w^3-3*w=q*h ∧
      h%2=1 ∧ h%3=1 ∧ (h%5=1 ∨ h%5=4) := by
  obtain ⟨r,hr⟩ := lift_nine m cls
  have five : ∃ w : ℤ, (m-w^3-3*w) % 5 = 1 ∨ (m-w^3-3*w) % 5 = 4 := by
    by_cases h : m%5 = 1 ∨ m%5 = 4
    · exact ⟨0, by simpa using h⟩
    by_cases k : m%5 = 2
    · exact ⟨-1,by norm_num; omega⟩
    exact ⟨1, by norm_num; omega⟩
  obtain ⟨w,hw⟩ := five
  let z := 216*w+945*(3*(m-4))-80*r
  have z₂₇ : z ≡ r [ZMOD 27] := by unfold Int.ModEq z; omega
  have z₅ : z ≡ w [ZMOD 5] := by unfold Int.ModEq z; omega
  have z₈ : z ≡ 3*(m-4) [ZMOD 8] := by unfold Int.ModEq z; omega
  have h₂₇ := (shift_mod z₂₇ m).trans hr
  have h₅ := shift_mod z₅ m
  unfold Int.ModEq at h₂₇ h₅ z₈
  by_cases even : m%2=0
  · have h : 2 ∣ z := by omega
    have h' : 8 ∣ z^3 := pow_dvd_pow_of_dvd h 3
    have h₈ : (m-z^3-3*z)%8=4 := by omega
    obtain ⟨t,ht⟩ := divide36 _ h₂₇ h₈ (by rw [h₅]; exact hw)
    exact ⟨z,36,t,.inr rfl,ht⟩
  · have parity := parity_odd m z even
    obtain ⟨t,ht⟩ := divide9 _ h₂₇ parity (by rw [h₅]; exact hw)
    exact ⟨z,9,t,.inl rfl,ht⟩

theorem split_disc {p : ℕ} (hp : p.Prime) (odd : p % 2 = 1)
    (res : p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8) :
    ∃ u : ℤ, (p : ℤ) ∣ u^2 + u + 4 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ne : p ≠ 2 := by omega
  have signs : legendreSym 3 p * legendreSym 5 p = 1 := by
    rw [legendreSym.mod 3, legendreSym.mod 5]
    by_cases three : p%3=1
    · rw [show (p : ℤ) % (3 : ℕ) = 1 by omega, legendreSym.at_one 3, one_mul]
      rcases (show p%5=1 ∨ p%5=4 by omega) with h|h
      · rw [show (p : ℤ) % (5 : ℕ) = 1 by omega]
        exact legendreSym.at_one 5
      · rw [show (p : ℤ) % (5 : ℕ) = (2 : ℤ)^2 by omega]
        apply legendreSym.sq_one'
        decide
    · have ns : legendreSym 3 2 = -1 := by
        apply (legendreSym.eq_neg_one_iff 3).mpr
        unfold IsSquare
        decide
      rw [show (p : ℤ) % (3 : ℕ) = 2 by omega, ns]
      suffices h : legendreSym 5 ((p : ℤ) % (5 : ℕ)) = -1 by rw [h]; norm_num
      apply (legendreSym.eq_neg_one_iff 5).mpr
      unfold IsSquare
      rcases (show (p : ℤ) % (5 : ℕ) = 2 ∨ (p : ℤ) % (5 : ℕ) = 3 by omega) with h|h <;>
        rw [h] <;> decide
  have val : legendreSym p (-15) = 1 := by
    rw [show (-15 : ℤ) = (-1)*(↑(3 : ℕ))*(↑(5 : ℕ)) by norm_num,
      legendreSym.mul, legendreSym.mul,
      legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (by decide) ne,
      legendreSym.quadratic_reciprocity' (p:=3) (by decide) ne,
      legendreSym.at_neg_one ne, ZMod.χ₄_eq_neg_one_pow odd]
    rw [show 3/2 = (1 : ℕ) by decide, one_mul, ← mul_assoc,
      mul_assoc _ (legendreSym 3 p), signs, mul_one, ← sq, ← pow_mul, mul_comm, pow_mul]
    simp
  have hs : IsSquare ((-15 : ℤ) : ZMod p) := by
    by_contra h
    have := (legendreSym.eq_neg_one_iff p).mpr h
    omega
  obtain ⟨t,ht⟩ := hs
  have two : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun hd => ne ((Nat.prime_two.eq_one_or_self_of_dvd _ hd).resolve_left hp.ne_one)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  let v := (t-1)/2
  have eq : v^2+v+4=0 := by
    unfold v
    push_cast at ht
    field_simp
    linear_combination -ht
  refine ⟨v.val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  push_cast
  simpa using eq

-- Gauss reduction for discriminant -15. The second reduced shape
-- cannot represent an integer congruent to 1 modulo 3.
theorem reduce_form {p : ℤ} (three : p % 3 = 1)
    (a b c x y : ℤ) (ha : 0 < a) (disc : 4*a*c = b^2+15)
    (rep : p = a*x^2+b*x*y+c*y^2) :
    ∃ u v : ℤ, p = u^2+u*v+4*v^2 := by
  let k := (b+a)/(2*a)
  let B := b-2*a*k
  let C := c-b*k+a*k^2
  let X := x+k*y
  have hb : -a ≤ B ∧ B < a := by
    have e := Int.emod_add_mul_ediv (b+a) (2*a)
    have l := Int.emod_nonneg (b+a) (by omega : 2*a ≠ 0)
    have h := Int.emod_lt_of_pos (b+a) (by omega : 0 < 2*a)
    unfold B k
    omega
  have eq : 4*a*C = B^2+15 := by unfold C B; linear_combination disc
  have hc : 0 < C := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h, sq_nonneg B]
  have e : p = a*X^2+B*X*y+C*y^2 := by unfold X B C; rw [rep]; ring
  by_cases lt : C < a
  · exact reduce_form three C B a y X hc (by linarith) (by rw [e]; ring)
  have small : a ≤ 2 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ a+B by omega) (show 0 ≤ a-B by omega),
      mul_nonneg ha.le (show 0 ≤ C-a by omega)]
  obtain ⟨blo,bhi⟩ := hb
  interval_cases a
  · have bb : B = -1 := by
      interval_cases B <;> norm_num at eq <;> omega
    have cc : C = 4 := by rw [bb] at eq; linarith
    exact ⟨X,-y,by rw [e,bb,cc]; ring⟩
  · have bb : B = -1 ∨ B = 1 := by
      interval_cases B <;> norm_num at eq <;> omega
    have bad : ∀ u v : ZMod 3, 2*u^2+u*v+2*v^2 ≠ 1 := by decide
    have hp : (p : ZMod 3) = 1 := by
      rw [← ZMod.intCast_mod p 3]
      norm_num [three]
    rcases bb with h|h <;> rw [h] at eq e <;>
      have cc : C = 2 := by linarith
    · rw [e,cc] at hp
      push_cast at hp
      exact (bad X (-y) (by linear_combination hp)).elim
    · rw [e,cc] at hp
      push_cast at hp
      exact (bad X y (by linear_combination hp)).elim
termination_by a.toNat
decreasing_by exact (Int.toNat_lt_toNat ha).mpr lt

theorem norm_prime {p : ℕ} (hp : p.Prime) (odd : p % 2 = 1)
    (three : p % 3 = 1) (five : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ a b : ℤ, (p : ℤ) = a^2+a*b+4*b^2 := by
  obtain ⟨u,c,eq⟩ := split_disc hp odd (by omega)
  have h : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  exact reduce_form (by omega) p (2*u+1) c 1 0 h
    (by linear_combination -4*eq) (by ring)

theorem norm_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (p₂ : p%2=1) (q₂ : q%2=1) (p₃ : p%3=2) (q₃ : q%3=2)
    (rp : p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8)
    (rq : q%15=1 ∨ q%15=2 ∨ q%15=4 ∨ q%15=8) :
    ∃ a b : ℤ, ((p*q : ℕ) : ℤ) = a^2+a*b+4*b^2 := by
  by_cases eq : p=q
  · subst q
    exact ⟨p,0,by push_cast; ring⟩
  have cop : IsCoprime (p : ℤ) (q : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast,
      hp.coprime_iff_not_dvd]
    exact fun h => eq ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
  obtain ⟨u,hu⟩ := split_disc hp p₂ rp
  obtain ⟨v,hv⟩ := split_disc hq q₂ rq
  obtain ⟨r,s,rs⟩ := cop
  let w : ℤ := u+(v-u)*r*p
  have um : u ≡ w [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨(v-u)*r,by unfold w; ring⟩
  have vm : v ≡ w [ZMOD (q : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨(u-v)*s,by unfold w; linear_combination (v-u)*rs⟩
  have d : (p : ℤ)*q ∣ w^2+w+4 := by
    apply IsCoprime.mul_dvd
    · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast,
        hp.coprime_iff_not_dvd]
      exact fun h => eq ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
    · exact (((um.pow 2).add um).add_right 4).dvd_iff.mp hu
    · exact (((vm.pow 2).add vm).add_right 4).dvd_iff.mp hv
  obtain ⟨c,hc⟩ := d
  have three : (p*q)%3=1 := by rw [Nat.mul_mod, p₃, q₃]
  have pos : 0 < (p : ℤ)*q := by have := hp.pos; have := hq.pos; positivity
  rw [Nat.cast_mul]
  exact reduce_form (p:=(p : ℤ)*q) (by exact_mod_cast three) _ (2*w+1) c 1 0 pos
    (by linear_combination -4*hc) (by ring)

theorem second_prime {n : ℕ} (two : n%3=2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p%3=2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have pos : 0 < k := Nat.pos_of_ne_zero (by intro e; simp [e] at two)
    by_cases e : p%3=2
    · exact ⟨p,hp,dvd_mul_right _ _,e⟩
    have k2 : k%3=2 := by
      rw [Nat.mul_mod] at two
      rcases (show p%3=0 ∨ p%3=1 by omega) with h|h <;> simp [h] at two
      exact two
    have lt : k < p*k := by nlinarith [hp.two_le]
    obtain ⟨q,hq,h,qq⟩ := ih k lt k2
    exact ⟨q,hq,h.trans (dvd_mul_left _ _),qq⟩

-- Pair the primes of the nonprincipal genus. Square factors require no
-- splitting assumption.
theorem package {N : ℕ} (odd : N%2=1) (three : N%3=1)
    (fac : ∃ d b : ℕ, N=d^2*b ∧ ∀ p : ℕ, p.Prime → p ∣ b →
      p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8) :
    ∃ L : List ℕ, L.prod = N ∧ ∀ n ∈ L,
      (n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p*q) ∧
      ∃ a b : ℤ, (n : ℤ) = a^2+a*b+4*b^2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases one : N=1
    · exact ⟨[],by simp [one],by simp⟩
    have step (a b : ℕ) (eq : N=a*b) (big : 1<a) (a3 : a%3=1)
        (t : a.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a=p*q)
        (norm : ∃ u v : ℤ, (a : ℤ) = u^2+u*v+4*v^2)
        (rest : ∃ d s : ℕ, b=d^2*s ∧ ∀ p : ℕ, p.Prime → p ∣ s →
          p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8) :
        ∃ L : List ℕ, L.prod = N ∧ ∀ n ∈ L,
          (n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p*q) ∧
          ∃ x y : ℤ, (n : ℤ) = x^2+x*y+4*y^2 := by
      have pos : 0 < b := by by_contra! h; simp [eq, Nat.eq_zero_of_le_zero h] at odd
      have lt : b < N := by rw [eq]; nlinarith
      have b2 : b%2=1 := by
        rw [eq,Nat.mul_mod] at odd
        by_contra! h
        simp [show b%2=0 by omega] at odd
      have b3 : b%3=1 := by simpa [eq, Nat.mul_mod a b 3, a3] using three
      obtain ⟨L,prod,good⟩ := ih b lt b2 b3 rest
      refine ⟨a::L,by simp [prod,eq],?_⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl|h
      · exact ⟨t,norm⟩
      · exact good _ h
    obtain ⟨d,b,db,split⟩ := fac
    by_cases sq : d=1
    · simp [sq] at db
      subst b
      obtain ⟨p,hp,k,eq⟩ := Nat.exists_prime_and_dvd one
      have rp := split p hp ⟨k,eq⟩
      have p₂ := hp.odd_of_ne_two (by intro e; rw [eq,e] at odd; omega)
      rw [Nat.odd_iff] at p₂
      have sk (q : ℕ) (hq : q.Prime) (dv : q ∣ k) :=
        split q hq (dv.trans (by rw [eq]; exact dvd_mul_left _ _))
      by_cases main : p%3=1
      · exact step p k eq hp.one_lt main (.inl hp) (norm_prime hp p₂ main (by omega))
          ⟨1,k,by simp,sk⟩
      have p₃ : p%3=2 := by omega
      have k₃ : k%3=2 := by rw [eq,Nat.mul_mod,p₃] at three; omega
      obtain ⟨q,hq,div,q₃⟩ := second_prime k₃
      have rq := sk q hq div
      obtain ⟨s,ks⟩ := div
      have e : N=p*q*s := by rw [eq,ks,mul_assoc]
      have q₂ := hq.odd_of_ne_two (by intro h; rw [eq,ks,h,mul_left_comm] at odd; omega)
      rw [Nat.odd_iff] at q₂
      exact step (p*q) s e (by nlinarith [hp.two_le,hq.two_le])
        (by rw [Nat.mul_mod,p₃,q₃]) (.inr ⟨p,q,hp,hq,rfl⟩)
        (norm_pair hp hq p₂ q₂ p₃ q₃ rp rq)
        ⟨1,s,by simp,fun r hr dv => sk r hr (dv.trans (by rw [ks]; exact dvd_mul_left _ _))⟩
    · obtain ⟨p,hp,d',hd⟩ := Nat.exists_prime_and_dvd sq
      have e : N = (p*p)*(d'^2*b) := by rw [db,hd]; ring
      have p3 : p%3≠0 := by
        intro h
        rw [e,Nat.mul_mod, Nat.mul_mod p p 3,h] at three
        simp at three
      refine step (p*p) (d'^2*b) e (by nlinarith [hp.two_le]) ?_ (.inr ⟨p,p,hp,hp,rfl⟩)
        ⟨p,0,by push_cast; ring⟩ ⟨d',b,rfl,split⟩
      rcases (show p%3=1 ∨ p%3=2 by omega) with h|h <;> rw [Nat.mul_mod,h]

theorem co_prime {p : ℕ} (hp : p.Prime) {h : ℤ} (d : ¬ (p : ℤ) ∣ h) :
    IsCoprime (p : ℤ) h := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hp.coprime_iff_not_dvd]
  exact mt Int.natCast_dvd.mpr d

-- Rational root test for the original monic cubic, before substitution.
theorem no_fraction {m : ℤ} (irr : ∀ t : ℤ, t^3+3*t ≠ m)
    (x y : ℤ) (hy : y ≠ 0) (e : x^3+3*x*y^2=m*y^3) : False := by
  have hg := Int.gcd_pos_of_ne_zero_right x hy
  obtain ⟨u,v,co,hx,hv⟩ := Int.exists_gcd_one hg
  have eq : u^3+3*u*v^2=m*v^3 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 (show (↑(x.gcd y) : ℤ) ≠ 0 by omega))
    calc
      _ = (u*↑(x.gcd y))^3+3*(u*↑(x.gcd y))*(v*↑(x.gcd y))^2 := by ring
      _ = m*(v*↑(x.gcd y))^3 := by rw [← hx, ← hv, e]
      _ = _ := by ring
  have dvd : v ∣ u^3 := ⟨m*v^2-3*u*v,by linear_combination eq⟩
  have cop : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr co
  rcases Int.isUnit_iff.mp (cop.pow_left.symm.isUnit_of_dvd dvd) with h|h
  · rw [h] at eq
    exact irr u (by simpa using eq)
  · rw [h] at eq
    exact irr (-u) (by linear_combination -eq)

theorem sieved_cofactor (small : H1) (tail : H2) (T : ℤ) {m w q h : ℤ} (pos : 0 < q)
    (irr : ∀ t : ℤ, t^3+3*t ≠ m)
    (eq : m-w^3-3*w=q*h) (cop : IsCoprime q h)
    (odd : h%2=1) (three : h%3=1) (five : h%5=1 ∨ h%5=4) :
    ∃ (z : ℤ) (L : List ℕ), z < T ∧
      (∀ n ∈ L, (n.Prime ∨ ∃ p s : ℕ, p.Prime ∧ s.Prime ∧ n=p*s) ∧
        ∃ a b : ℤ, (n : ℤ) = a^2+a*b+4*b^2) ∧ m-z^3-3*z=q*(L.prod : ℤ) := by
  let A := 30^3*q^2
  let B := -3*w*30^2*q
  let C := 90*(w^2+1)
  have h2 : IsCoprime 2 h := co_prime Nat.prime_two (by omega)
  have h3 : IsCoprime 3 h := co_prime Nat.prime_three (by omega)
  have h5 : IsCoprime 5 h := co_prime (by decide : Nat.Prime 5) (by omega)
  have h6 : IsCoprime 6 h := by
    rw [show (6 : ℤ) = 2*3 by decide]
    exact h2.mul_left h3
  have h30 : IsCoprime 30 h := by
    rw [show (30 : ℤ) = 6*5 by decide]
    exact h6.mul_left h5
  have good : IsCoprime (6*A) h := h6.mul_left (h30.pow_left.mul_left cop.pow_left)
  have iden (x y : ℤ) :
      m*y^3 - (w*y-30*q*x)^3 - 3*(w*y-30*q*x)*y^2 =
        q*(A*x^3+B*x^2*y+C*x*y^2+h*y^3) := by
    unfold A B C
    linear_combination y^3*eq
  have no (x y : ℤ) (hy : y ≠ 0) :
      A*x^3+B*x^2*y+C*x*y^2+h*y^3 ≠ 0 := by
    intro zero
    have e := iden x y
    rw [zero,mul_zero] at e
    exact no_fraction irr (w*y-30*q*x) y hy (by linarith)
  have inc : B^2 < 3*A*C := by
    have diff : 3*A*C-B^2=7290000*q^2 := by unfold A B C; ring
    exact sub_pos.mp (by rw [diff]; positivity)
  obtain ⟨x,p,hx,value,fac⟩ := cubic_sieve small tail ((w-T).toNat+1) A B C h
    (by unfold A; positivity) inc good
    ⟨30^2*q^2,by unfold A; ring⟩ ⟨-3*w*30*q,by unfold B; ring⟩
    ⟨3*(w^2+1),by unfold C; ring⟩ (by omega) no
  have congr : h ≡ (p : ℤ) [ZMOD 30] := by
    rw [Int.modEq_iff_dvd, ← value]
    refine ⟨30^2*q^2*x^3-3*w*30*q*x^2+3*(w^2+1)*x,?_⟩
    unfold A B C
    ring
  unfold Int.ModEq at congr
  obtain ⟨L,prod,pack⟩ := package (N:=p) (by omega) (by omega) ⟨1,p,by simp,fac⟩
  refine ⟨w-30*q*x,L,?_,pack,?_⟩
  · have xp : 0 ≤ x := by omega
    have lt : w-T < x := by omega
    nlinarith [mul_nonneg (show 0 ≤ q-1 by omega) xp]
  · simpa only [one_pow,mul_one,value,prod] using iden x 1

/-- In fact the first branch suffices, with z arbitrarily negative.
No size or discriminant exclusion is used here. -/
theorem unbounded (small : H1) (tail : H2) (m T : ℤ)
    (cls : m%9=0 ∨ m%9=4 ∨ m%9=5) (irr : ∀ t : ℤ, t^3+3*t ≠ m) :
    ∃ (z : ℤ) (L : List ℕ), z < T ∧
      (∀ n ∈ L, (n.Prime ∨ ∃ p s : ℕ, p.Prime ∧ s.Prime ∧ n=p*s) ∧
        ∃ a b : ℤ, (n : ℤ) = a^2+a*b+4*b^2) ∧ m-z^3-3*z=9*(L.prod : ℤ) := by
  obtain ⟨w,q,h,hq,eq,odd,three,five⟩ := exact_factor m cls
  have c2 : IsCoprime 2 h := co_prime Nat.prime_two (by omega)
  have c3 : IsCoprime 3 h := co_prime Nat.prime_three (by omega)
  have cop : IsCoprime q h := by
    rcases hq with rfl|rfl
    · exact c3.pow_left (m:=2)
    · exact (c2.mul_left c3).pow_left (m:=2)
  obtain ⟨z,L,lt,pack,prod⟩ :=
    sieved_cofactor small tail T (by omega) irr eq cop odd three five
  rcases hq with rfl|rfl
  · exact ⟨z,L,lt,pack,prod⟩
  · refine ⟨z,4::L,lt,?_,?_⟩
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | mem
      · exact ⟨.inr ⟨2,2,Nat.prime_two,Nat.prime_two,rfl⟩,0,1,by norm_num⟩
      · exact pack n mem
    · rw [prod,List.prod_cons,Nat.cast_mul]
      norm_num
      ring

theorem main : H1 → H2 → OMA.R_mo_185469_R1_H2_R1.H1 := by
  intro small tail m _ cls _ irr
  obtain ⟨z,L,_,good,eq⟩ := unbounded small tail m 0 cls irr
  exact ⟨z,L,good,.inl eq⟩

end OMA.R_mo_185469_R1_H2_R1_H1_R1

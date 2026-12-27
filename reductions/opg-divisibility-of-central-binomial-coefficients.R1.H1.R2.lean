import OMAReductions.R_opg_divisibility_of_central_binomial_coefficients_R1
import Mathlib

/-!
# Bounded multiplicative gaps via finite digit words and power ratios

This adapts the radial projection approach of Han Yu, *Fractal projections
with an application in number theory*, arXiv:2004.05924, to the digit
form of Erdős 376 (Graham's first question). We use approximate directions
of finite words rather than infinite expansions. A compact cover of the
normalized scale rectangle gives a bound on the overshoot, uniform in
the requested lower endpoint of the integer interval.

Both the geometric condition and the power-ratio density remain hypotheses.
The intermediate theorem bounded_gaps_of_hit requires only a single
power-ratio pair in the open set furnished by the geometric condition.
-/

-- Source: https://arxiv.org/abs/2004.05924
-- Credit: Han Yu (radial projection approach).

namespace OMA.R_opg_divisibility_of_central_binomial_coefficients_R1_H1_R2

/-- Somewhere in the positive quadrant, every direction (1,r,s) can be
approximated using three independently restricted finite words. The
ternary coordinate is kept away from zero. -/
def H1 : Prop :=
  ∃ (A : ℕ) (U : Set (ℝ × ℝ)), 0 < A ∧ IsOpen U ∧ U.Nonempty ∧
    ∀ v ∈ U, 0 < v.1 ∧ 0 < v.2 ∧ ∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
      ∃ j x y z : ℕ, M ≤ j ∧ 3^j ≤ A*x ∧ x ≤ 3^j ∧ y ≤ 5^j ∧ z ≤ 7^j ∧
        (∀ d ∈ Nat.digits 3 x, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 y, d ≤ 2) ∧
        (∀ d ∈ Nat.digits 7 z, d ≤ 3) ∧
        |v.1 * ((x:ℝ)/3^j) - (y:ℝ)/5^j| < ε ∧
        |v.2 * ((x:ℝ)/3^j) - (z:ℝ)/7^j| < ε

/-- A qualitative density question involving just the three bases.
A single hit is requested in each open set meeting the positive quadrant. -/
def H2 : Prop :=
  ∀ U : Set (ℝ × ℝ), IsOpen U → (∃ v ∈ U, 0 < v.1 ∧ 0 < v.2) →
    ∃ a b c : ℕ, ((3:ℝ)^a/5^b, (3:ℝ)^a/7^c) ∈ U

lemma truncate {p h : ℕ} (hp : 1 < p) (half : 2*h < p) (j x : ℕ)
    (ok : ∀ d ∈ Nat.digits p x, d ≤ h) :
    ∃ m : ℕ, (∀ d ∈ Nat.digits p m, d ≤ h) ∧
      p^j*m ≤ x ∧ 2*x < p^j*(2*m+1) := by
  induction j generalizing x with
  | zero => exact ⟨x,ok,by simp,by simp⟩
  | succ j ih =>
    by_cases hx : x = 0
    · subst x
      exact ⟨0,ok,by simp,by simp; positivity⟩
    rw [Nat.digits_eq_cons_digits_div hp hx] at ok
    have small := ok (x%p) (by simp)
    obtain ⟨m,hm,lo,hi⟩ := ih (x/p) (fun d hd => ok d (List.mem_cons_of_mem _ hd))
    have eq := Nat.mod_add_div x p
    refine ⟨m,hm,?_,?_⟩
    · rw [pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left _ lo).trans (by omega)
    · rw [pow_succ',mul_assoc]
      nlinarith only [Nat.mul_le_mul_left p (show 2*(x/p)+1 ≤ p^j*(2*m+1) by omega),
        eq,small,half]

lemma round_word {p h j a x : ℕ} (hp : 1 < p) (half : 2*h < p) (le : a ≤ j)
    (ok : ∀ d ∈ Nat.digits p x, d ≤ h) :
    ∃ m : ℕ, (∀ d ∈ Nat.digits p m, d ≤ h) ∧
      (m:ℝ) ≤ (p:ℝ)^a * ((x:ℝ)/p^j) ∧
      (p:ℝ)^a * ((x:ℝ)/p^j) < (m:ℝ) + 1/2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨m,hm,lo,hi⟩ := truncate hp half k x ok
  have pos : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have eq : (p:ℝ)^a * ((x:ℝ)/p^(a+k)) = (x:ℝ)/p^k := by rw [pow_add]; field_simp
  rw [eq]
  refine ⟨m,hm,(le_div_iff₀ (by positivity)).mpr ?_,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  · rw [mul_comm]
    exact_mod_cast lo
  · have t : 2*(x:ℝ) < (p:ℝ)^k*(2*m+1) := by exact_mod_cast hi
    linarith

lemma unique_round {m n : ℕ} {x y : ℝ}
    (mx : (m:ℝ) ≤ x) (xm : x < (m:ℝ)+1/2)
    (ny : (n:ℝ) ≤ y) (yn : y < (n:ℝ)+1/2)
    (close : |x-y| < 1/2) : m = n := by
  obtain ⟨l,r⟩ := abs_lt.mp close
  rcases lt_trichotomy m n with h|h|h
  · have : (m:ℝ)+1 ≤ n := by exact_mod_cast h
    linarith
  · exact h
  · have : (n:ℝ)+1 ≤ m := by exact_mod_cast h
    linarith

lemma normalized {p : ℕ} (hp : 1 < p) (k : ℕ) :
    (3:ℝ)^k / (p:ℝ)^(Nat.log p (3^k)) ∈ Set.Icc 1 (p:ℝ) := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  constructor
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.pow_log_le_self p (show (3:ℕ)^k ≠ 0 by positivity)
  · rw [div_le_iff₀ (by positivity), ← pow_succ']
    exact_mod_cast (Nat.lt_pow_succ_log_self hp (3^k)).le

lemma return_ratio (p a b m i : ℕ) (hi : i ≤ m) (hp : 0 < p) :
    ((3:ℝ)^a/(p:ℝ)^b) * (3^m/(p:ℝ)^Nat.log p (3^m)) /
      (3^i/(p:ℝ)^Nat.log p (3^i)) =
      3^(a+(m-i))/(p:ℝ)^(b+(Nat.log p (3^m)-Nat.log p (3^i))) := by
  have hl : Nat.log p (3^i) ≤ Nat.log p (3^m) :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by decide) hi)
  rw [pow_add,pow_add,pow_sub₀ (3:ℝ) (by norm_num) hi,pow_sub₀ (p:ℝ) (by positivity) hl]
  field_simp

/-- One hit in an open target suffices for bounded waiting time.
No logarithmic independence is required for the recurrence. -/
theorem return_time (U : Set (ℝ × ℝ)) (op : IsOpen U)
    (hit : ∃ a b c : ℕ, ((3:ℝ)^a/5^b,(3:ℝ)^a/7^c) ∈ U) :
    ∃ B : ℕ, ∀ k : ℕ, ∃ a b c : ℕ, k ≤ a ∧ a ≤ k+B ∧
      ((3:ℝ)^a/5^b, (3:ℝ)^a/7^c) ∈ U := by
  obtain ⟨a,b,c,h⟩ := hit
  let X := (3:ℝ)^a/5^b
  let Y := (3:ℝ)^a/7^c
  let v (m : ℕ) : ℝ × ℝ :=
    ((3:ℝ)^m/5^Nat.log 5 (3^m), (3:ℝ)^m/7^Nat.log 7 (3^m))
  let K := Set.Icc (1:ℝ) 5 ×ˢ Set.Icc (1:ℝ) 7
  have inside (m : ℕ) : v m ∈ K :=
    ⟨normalized (by decide : 1 < 5) m,normalized (by decide : 1 < 7) m⟩
  have sub : closure (Set.range v) ⊆ K := by
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    rintro _ ⟨m,rfl⟩
    exact inside m
  have compact : IsCompact (closure (Set.range v)) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure sub
  let W := fun i : ℕ =>
    (fun t : ℝ × ℝ => (X*t.1/(v i).1,Y*t.2/(v i).2)) ⁻¹' U
  have opened : ∀ i, IsOpen (W i) := fun i => op.preimage (by fun_prop)
  have cover : closure (Set.range v) ⊆ ⋃ i, W i := by
    intro t ht
    have t1 : 1 ≤ t.1 := (sub ht).1.1
    have t2 : 1 ≤ t.2 := (sub ht).2.1
    let f := fun r : ℝ × ℝ => (X*t.1/max r.1 1,Y*t.2/max r.2 1)
    have cont : Continuous f := by
      unfold f
      exact (continuous_const.div (continuous_fst.max continuous_const)
        (fun r => by dsimp; positivity)).prodMk
        (continuous_const.div (continuous_snd.max continuous_const) (fun r => by dsimp; positivity))
    have mem : t ∈ f ⁻¹' U := by
      change (X*t.1/max t.1 1,Y*t.2/max t.2 1) ∈ U
      rw [max_eq_left t1,max_eq_left t2,mul_div_cancel_right₀ _ (by linarith : t.1 ≠ 0),
        mul_div_cancel_right₀ _ (by linarith : t.2 ≠ 0)]
      exact h
    obtain ⟨_,hm,⟨i,rfl⟩⟩ := mem_closure_iff.mp ht _ (op.preimage cont) mem
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    change (X*t.1/max (v i).1 1,Y*t.2/max (v i).2 1) ∈ U at hm
    rw [max_eq_left (inside i).1.1,max_eq_left (inside i).2.1] at hm
    exact hm
  obtain ⟨F,hF⟩ := compact.elim_finite_subcover W opened cover
  let L := F.sup id
  refine ⟨a+L,fun k => ?_⟩
  let m := k+L
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hF (subset_closure (Set.mem_range_self m)))
  obtain ⟨fi,wi⟩ := Set.mem_iUnion.mp hi
  have il : i ≤ L := Finset.le_sup (f := id) fi
  have im : i ≤ m := by unfold m; omega
  refine ⟨a+(m-i),b+(Nat.log 5 (3^m)-Nat.log 5 (3^i)),c+(Nat.log 7 (3^m)-Nat.log 7 (3^i)),
    by unfold m; omega,by unfold m; omega,?_⟩
  have r5 := return_ratio 5 a b m i im (by decide)
  have r7 := return_ratio 7 a c m i im (by decide)
  simp only [Nat.cast_ofNat] at r5 r7
  rw [← r5,← r7]
  exact wi

lemma rescale {X Y P Q ε : ℝ} (pos : 0 < Q) (small : ε ≤ (1/2)/Q)
    (close : |P/Q*X-Y| < ε) : |P*X-Q*Y| < 1/2 := by
  have h := (lt_div_iff₀ pos).mp (close.trans_le small)
  rw [show P*X-Q*Y = (P/Q*X-Y)*Q by field_simp,
    abs_mul, abs_of_pos pos]
  exact h

/-- A solution in (N,C·N] for every positive N, with C independent of N. -/
theorem bounded_gaps_of_hit {A : ℕ} (hA : 0 < A) {U : Set (ℝ × ℝ)} (op : IsOpen U)
    (compatible : ∃ a b c : ℕ, ((3:ℝ)^a/5^b,(3:ℝ)^a/7^c) ∈ U)
    (word : ∀ v ∈ U, 0 < v.1 ∧ 0 < v.2 ∧ ∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
      ∃ j x y z : ℕ, M ≤ j ∧ 3^j ≤ A*x ∧ x ≤ 3^j ∧ y ≤ 5^j ∧ z ≤ 7^j ∧
        (∀ d ∈ Nat.digits 3 x, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 y, d ≤ 2) ∧
        (∀ d ∈ Nat.digits 7 z, d ≤ 3) ∧
        |v.1 * ((x:ℝ)/3^j) - (y:ℝ)/5^j| < ε ∧
        |v.2 * ((x:ℝ)/3^j) - (z:ℝ)/7^j| < ε) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∃ m : ℕ, N < m ∧ m ≤ C*N ∧
      (∀ d ∈ Nat.digits 3 m, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 m, d ≤ 2) ∧
      (∀ d ∈ Nat.digits 7 m, d ≤ 3) := by
  obtain ⟨B,hB⟩ := return_time U op compatible
  refine ⟨6*A*3^B,fun N hN => ?_⟩
  let k := Nat.log 3 (2*A*N) + 1
  have kl : 2*A*N < 3^k := Nat.lt_pow_succ_log_self (by decide) _
  have ku : 3^k ≤ 6*A*N := by
    have h := Nat.pow_log_le_self 3 (show 2*A*N ≠ 0 by positivity)
    unfold k
    rw [pow_succ]
    nlinarith
  obtain ⟨a,b,c,ka,ab,hit⟩ := hB k
  let ε := min ((1/2:ℝ)/5^b) ((1/2:ℝ)/7^c)
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨j,x,y,z,hj,xl,xu,_,_,hx,hy,hz,h5,h7⟩ :=
    (word _ hit).2.2 ε ep (a+b+c)
  obtain ⟨m,hm,lm,um⟩ := round_word (a := a) (by decide) (by decide) (by omega : a ≤ j) hx
  obtain ⟨r,hr,lr,ur⟩ := round_word (a := b) (by decide) (by decide) (by omega : b ≤ j) hy
  obtain ⟨s,hs,ls,us⟩ := round_word (a := c) (by decide) (by decide) (by omega : c ≤ j) hz
  have mr : m = r := unique_round lm um lr ur (rescale (by positivity) (min_le_left _ _) h5)
  have ms : m = s := unique_round lm um ls us (rescale (by positivity) (min_le_right _ _) h7)
  refine ⟨m,?_,?_,hm,mr.symm ▸ hr,ms.symm ▸ hs⟩
  · have low : 2*A*N < 3^a := kl.trans_le (Nat.pow_le_pow_right (by decide) ka)
    have v1 : (2:ℝ)*A*N < (3:ℝ)^a := by exact_mod_cast low
    have v2 : (3:ℝ)^j ≤ (A:ℝ)*x := by exact_mod_cast xl
    have p : 0 < (A:ℝ) := by exact_mod_cast hA
    have t : (1:ℝ) ≤ (A:ℝ)*((x:ℝ)/3^j) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity),one_mul]
      exact v2
    have gt : (2:ℝ)*N < (3:ℝ)^a*((x:ℝ)/3^j) := by
      apply lt_of_mul_lt_mul_left _ p.le
      nlinarith only [v1, mul_le_mul_of_nonneg_left t (show 0 ≤ (3:ℝ)^a by positivity)]
    have n1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    exact_mod_cast (show (N:ℝ) < m by linarith)
  · have h : (x:ℝ)/3^j ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast xu)
    have le : m ≤ 3^a := by
      exact_mod_cast lm.trans (mul_le_of_le_one_right (by positivity) h)
    calc
      m ≤ 3^(k+B) := le.trans (Nat.pow_le_pow_right (by decide) ab)
      _ = 3^k * 3^B := pow_add _ _ _
      _ ≤ 6*A*N*3^B := Nat.mul_le_mul_right _ ku
      _ = _ := by ring

theorem bounded_gaps (geom : H1) (dense : H2) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∃ m : ℕ, N < m ∧ m ≤ C*N ∧
      (∀ d ∈ Nat.digits 3 m, d ≤ 1) ∧ (∀ d ∈ Nat.digits 5 m, d ≤ 2) ∧
      (∀ d ∈ Nat.digits 7 m, d ≤ 3) := by
  obtain ⟨A,U,hA,op,⟨v,hv⟩,word⟩ := geom
  exact bounded_gaps_of_hit hA op (dense U op ⟨v,hv,(word v hv).1,(word v hv).2.1⟩) word

theorem main : H1 → H2 → OMA.R_opg_divisibility_of_central_binomial_coefficients_R1.H1 := by
  intro h₁ h₂
  obtain ⟨C,gaps⟩ := bounded_gaps h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨m,hm,_,digits⟩ := gaps (N+1) (by omega)
  exact ⟨m,⟨by omega,digits⟩,by omega⟩

end OMA.R_opg_divisibility_of_central_binomial_coefficients_R1_H1_R2

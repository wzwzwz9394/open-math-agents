import OMAReductions.R_oeis_a131971_R1_H2_R1

/-!
# A geometric shadow for OEIS A131971

Source: https://oeis.org/A131971 (the no-reduction conjecture, lengths above 20).

For x(n) = a(n+3)/(n+3), lift away each integer quotient by solving an
inhomogeneous tribonacci recurrence over the naturals. The lifted x then
satisfies the tribonacci recurrence with an additive error of size O(1/n).
Choose c to cancel the growing component of this error by discounting all
future errors at the real tribonacci root β. The remaining two modes contract
after eliminating the middle term. This proves H1 unconditionally in shadow.

H2 asks for three consecutive fractional parts of c β^n simultaneously
in (10000/(n+3), 1/K), with the lower endpoint shifted at each index.
The lower cutoff keeps the actual residues on the correct side of zero.
Theorem equivalence proves necessity as well as sufficiency for long runs.
The return property itself remains open.
-/
namespace OMA.R_oeis_a131971_R1_H2_R1_H2_R1
open OMA.S_oeis_a131971

def H1 : Prop := ∃ β c : ℝ, 1.83 ≤ β ∧ β ≤ 1.84 ∧ β^3 = β^2+β+1 ∧
  ∀ n : ℕ, ∃ z : ℤ, |(a (n+3) : ℝ) - (c * β^n - z)*(n+3)| ≤ 10000

def H2 : Prop := ∀ β c : ℝ, 1.83 ≤ β → β ≤ 1.84 → β^3 = β^2+β+1 →
  (∀ n : ℕ, ∃ z : ℤ, |(a (n+3) : ℝ) - (c * β^n - z)*(n+3)| ≤ 10000) →
  ∀ K : ℕ, 1 ≤ K → ∃ n : ℕ, ∀ i : ℕ, i ≤ 2 → ∃ z : ℤ,
    10000 < (c * β^(n+i) - z)*((n+i:ℕ)+3:ℝ) ∧
    K*(c * β^(n+i) - z) < 1

lemma root : ∃ b : ℝ, 1.83 ≤ b ∧ b ≤ 1.84 ∧ b^3 = b^2+b+1 := by
  let f := fun x : ℝ => x^3 - (x^2+x+1)
  obtain ⟨b,hb,h⟩ := intermediate_value_Icc (f := f) (by norm_num : (1.83:ℝ) ≤ 1.84)
    (by unfold f; fun_prop) (show 0 ∈ Set.Icc (f 1.83) (f 1.84) by norm_num [f])
  exact ⟨b,hb.1,hb.2,sub_eq_zero.mp h⟩

lemma tail_solution (b : ℝ) (hb : 1.83 ≤ b) (e : ℕ → ℝ)
    (he : ∀ n, 0 ≤ e n ∧ e n * (n+20:ℝ) ≤ 20) :
    ∃ u : ℕ → ℝ, (∀ n, 0 ≤ u n ∧ u n * (n+20:ℝ) ≤ 30) ∧
      ∀ n, b*u n = e n + u (n+1) := by
  have bp : 0 < b := by linarith
  let T := Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 0)
    (fun _ t n => (e n + t (n+1))/b)
  have bounds (k n : ℕ) : 0 ≤ T k n ∧ T k n * (n+20:ℝ) ≤ 30 := by
    induction k generalizing n with
    | zero => change (0:ℝ) ≤ 0 ∧ 0 * _ ≤ 30; simp
    | succ k ih =>
      obtain ⟨lo,hi⟩ := ih (n+1)
      push_cast at hi
      change 0 ≤ (e n + T k (n+1))/b ∧ (e n + T k (n+1))/b * _ ≤ 30
      refine ⟨div_nonneg (add_nonneg (he n).1 lo) bp.le, ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ bp]
      linarith only [lo,hi,(he n).2,hb]
  let u := fun n => sSup (Set.range fun k => T k n)
  have bounded (n : ℕ) : BddAbove (Set.range fun k => T k n) := by
    refine ⟨30 / (n+20:ℝ), ?_⟩
    rintro _ ⟨k,rfl⟩
    exact (le_div_iff₀ (by positivity)).mpr (bounds k n).2
  have le (n k : ℕ) : T k n ≤ u n := le_csSup (bounded n) (Set.mem_range_self k)
  have pos (n : ℕ) : 0 ≤ u n := le n 0
  refine ⟨u, fun n => ⟨pos n, ?_⟩, fun n => le_antisymm ?_ ?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+20)).mp
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k,rfl⟩
    exact (le_div_iff₀ (by positivity)).mpr (bounds k n).2
  · rw [mul_comm, ← le_div_iff₀ bp]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k,rfl⟩
    cases k with
    | zero => exact div_nonneg (add_nonneg (he n).1 (pos _)) bp.le
    | succ k => exact div_le_div_of_nonneg_right (add_le_add le_rfl (le _ k)) bp.le
  · rw [add_comm, ← le_sub_iff_add_le]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k,rfl⟩
    have h : (e n + T k (n+1))/b ≤ u n := le n (k+1)
    linarith only [(div_le_iff₀ bp).mp h]

lemma stable (b : ℝ) (lo : 1.83 ≤ b) (hi : b ≤ 1.84)
    (u y : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n ∧ u n * (n+20:ℝ) ≤ 30)
    (h0 : |y 0| ≤ 10) (h1 : |y 1| ≤ 10)
    (proj : ∀ n, y (n+2) + (b-1)*y (n+1) + (b^2-b-1)*y n = u n) :
    ∀ n, |y n| * (n+20:ℝ) ≤ 10000 := by
  let d := b^2-b-1
  have hd : 0.51 ≤ d ∧ d ≤ 0.55 := by
    unfold d
    constructor <;> nlinarith
  have h₂ : |y 2| ≤ 30 := by
    have h := proj 0
    change y 2 + (b-1)*y 1 + d*y 0 = u 0 at h
    have ub := (hu 0).2
    norm_num at ub
    have m : |(b-1)*y 1| ≤ 1*10 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr (by constructor <;> linarith)) h1 (abs_nonneg _) (by norm_num)
    have l : |d*y 0| ≤ 1*10 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr (by constructor <;> linarith)) h0 (abs_nonneg _) (by norm_num)
    rw [abs_le] at m l ⊢
    constructor <;> linarith only [m,l,h,ub,(hu 0).1]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num; linarith only [h0]
    | 1 => norm_num; linarith only [h1]
    | 2 => norm_num; linarith only [h₂]
    | n+3 =>
      have eq : y (n+3) = u (n+1) - (b-1)*u n + (2-b)*y (n+1) + (b-1)*d*y n := by
        unfold d
        linear_combination proj (n+1) - (b-1)*proj n
      have bound : |y (n+3)| ≤ u (n+1) + u n + 0.2*|y (n+1)| + 0.5*|y n| := by
        rw [eq,sub_eq_add_neg]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
        · exact le_of_eq (abs_of_nonneg (hu _).1)
        · rw [abs_neg,abs_mul,abs_of_nonneg (hu _).1]
          exact mul_le_of_le_one_left (hu _).1 (abs_le.mpr (by constructor <;> linarith))
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) (abs_nonneg _)
        · rw [abs_mul]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
          exact (mul_le_mul (show b-1 ≤ 0.84 by linarith) hd.2 (by linarith) (by norm_num)).trans
            (by norm_num)
      have h := mul_le_mul_of_nonneg_right bound (show 0 ≤ (n:ℝ)+20 by positivity)
      have m := ih (n+1) (by omega)
      have h' := (hu (n+1)).2
      push_cast at m h' ⊢
      have small : |y (n+3)| * (n+20:ℝ) ≤ 7060 := by
        linarith only [h,m,h',(hu n).2,(hu (n+1)).1,abs_nonneg (y (n+1)),ih n (by omega)]
      linarith only [small,mul_nonneg (abs_nonneg (y (n+3))) (Nat.cast_nonneg (α := ℝ) n)]

lemma term_bound (n : ℕ) : a (n+3) < n+3 := by
  rw [a]
  exact Nat.mod_lt _ (by omega)

lemma integrate (q : ℕ → ℕ) :
    ∃ z : ℕ → ℕ, z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧
      ∀ n, z (n+3) = z (n+2) + z (n+1) + z n + q n := by
  let p := Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (0,0,0)
    (fun n t => (t.2.1,t.2.2,t.2.2+t.2.1+t.1+q n))
  exact ⟨fun i => (p i).1,rfl,rfl,rfl,fun _ => rfl⟩

set_option maxHeartbeats 900000 in
theorem shadow : H1 := by
  obtain ⟨b,lo,hi,rootEq⟩ := root
  let x := fun n : ℕ => (a (n+3) : ℝ) / (n+3:ℝ)
  have xb (n : ℕ) : 0 ≤ x n ∧ x n ≤ 1 := by
    unfold x
    refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (term_bound n).le
  have xd (n : ℕ) : x n * (n+3:ℝ) = a (n+3) := div_mul_cancel₀ _ (by positivity)
  let q := fun n : ℕ => (a (n+5)+a (n+4)+a (n+3)) / (n+6)
  let e := fun n : ℕ => (x (n+2) + 2*x (n+1) + 3*x n) / (n+6:ℝ)
  have he (n : ℕ) : 0 ≤ e n ∧ e n * (n+20:ℝ) ≤ 20 := by
    have h := xb n
    have i := xb (n+1)
    have j := xb (n+2)
    unfold e
    refine ⟨div_nonneg (by linarith) (by positivity),?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have le : x (n+2)+2*x (n+1)+3*x n ≤ 6 := by linarith
    linarith only [mul_le_mul_of_nonneg_right le (show 0 ≤ (n:ℝ)+20 by positivity),
      Nat.cast_nonneg (α := ℝ) n]
  have recX (n : ℕ) : x (n+3) = x (n+2)+x (n+1)+x n - q n - e n := by
    have hn : a (n+6)+(n+6)*q n = a (n+5)+a (n+4)+a (n+3) := by
      conv_lhs => lhs; rw [a]
      exact Nat.mod_add_div _ _
    have cast : (a (n+6) : ℝ)+((n:ℝ)+6)*q n = (a (n+5) : ℝ)+a (n+4)+a (n+3) := by
      exact_mod_cast hn
    have ed : e n * (n+6:ℝ) = x (n+2)+2*x (n+1)+3*x n := div_mul_cancel₀ _ (by positivity)
    have A := xd (n+3)
    have B := xd (n+2)
    have C := xd (n+1)
    push_cast at A B C
    apply mul_right_cancel₀ (by positivity : (n:ℝ)+6 ≠ 0)
    linarith only [cast,ed,A,B,C,xd n]
  obtain ⟨z,z0,z1,z2,zs⟩ := integrate q
  obtain ⟨u,hu,us⟩ := tail_solution b lo e he
  let d := b^2-b-1
  have db : 0.51 ≤ d ∧ d ≤ 0.55 := by unfold d; constructor <;> nlinarith
  let D := b^2 + (b-1)*b + d
  have big : 4 ≤ D := by unfold D; nlinarith
  let c := (x 2+(b-1)*x 1+d*x 0-u 0)/D
  let y := fun n : ℕ => x n + (z n:ℝ) - c*b^n
  have recY (n : ℕ) : y (n+3) = y (n+2)+y (n+1)+y n - e n := by
    dsimp only [y]
    rw [zs]
    push_cast
    rw [pow_add, pow_add, pow_add, rootEq]
    linear_combination recX n
  have proj (n : ℕ) : y (n+2) + (b-1)*y (n+1) + d*y n = u n := by
    induction n with
    | zero =>
      have eq : c * D = x 2+(b-1)*x 1+d*x 0-u 0 := div_mul_cancel₀ _ (by linarith)
      simp only [y,z0,z1,z2,Nat.cast_zero,pow_zero]
      unfold D at eq
      linear_combination -eq
    | succ n ih =>
      have id : b*d = 1 := by unfold d; linear_combination rootEq
      change y (n+3)+(b-1)*y (n+2)+d*y (n+1) = u (n+1)
      unfold d at ih ⊢
      unfold d at id
      linear_combination recY n + b*ih + us n - y n * id
  have cb : -2 ≤ c ∧ c ≤ 2 := by
    have ub := (hu 0).2
    norm_num at ub
    have dp : 0 < D := by linarith
    have p : 0 ≤ (b-1)*x 1 := mul_nonneg (by linarith) (xb _).1
    have t : 0 ≤ d*x 0 := mul_nonneg (by linarith) (xb _).1
    have g : (b-1)*x 1 ≤ 1 := (mul_le_of_le_one_right (by linarith) (xb 1).2).trans (by linarith)
    have l : d*x 0 ≤ 1 := (mul_le_of_le_one_right (by linarith) (xb 0).2).trans (by linarith)
    unfold c
    rw [le_div_iff₀ dp, div_le_iff₀ dp]
    constructor <;> linarith [xb 2,(hu 0).1]
  have h0 : |y 0| ≤ 10 := by
    simp only [y,z0,Nat.cast_zero,pow_zero,abs_le]
    constructor <;> linarith [xb 0]
  have h1 : |y 1| ≤ 10 := by
    simp only [y,z1,Nat.cast_zero,pow_one,abs_le]
    constructor <;> nlinarith [xb 1]
  refine ⟨b,c,lo,hi,rootEq,fun n => ⟨z n,?_⟩⟩
  have h := stable b lo hi u y hu h0 h1 proj n
  have eq : (a (n+3) : ℝ) - (c * b^n - ((z n : ℤ) : ℝ))*(n+3) = y n * (n+3:ℝ) := by
    unfold y
    push_cast
    linear_combination -xd n
  rw [eq,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ n+3)]
  exact (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)+3 ≤ n+20) (abs_nonneg _)).trans h

/-- The error window forces the same integer lift on both sides. -/
lemma align (A m K : ℕ) (x : ℝ) (z w : ℤ) (am : A < m) (hk : 2 ≤ K)
    (hw : |(A : ℝ) - (x-w)*m| ≤ 10000)
    (hl : 10000 < (x-z)*m) (hu : K*(x-z) < 1) : K*A < 2*m := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ap : (0:ℝ) ≤ A := by positivity
  have ab : (A:ℝ) < m := by exact_mod_cast am
  have kp : (2:ℝ) ≤ K := by exact_mod_cast hk
  have ym : (K:ℝ)*((x-z)*m) < m := by
    rw [← mul_assoc]
    simpa using mul_lt_mul_of_pos_right hu mp
  have small : 2*((x-z)*m) < m :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right kp (by linarith only [hl])) ym
  rw [abs_le] at hw
  rcases lt_trichotomy w z with h | rfl | h
  · have gap : (w:ℝ)+1 ≤ z := by exact_mod_cast (show w+1 ≤ z by omega)
    linarith only [ab, hw.1, hl, mul_le_mul_of_nonneg_right gap mp.le]
  · have hA : (A:ℝ) < 2*((x-w)*m) := by linarith only [hw.2,hl]
    have : (K:ℝ)*A < 2*m := by
      linarith only [ym, mul_le_mul_of_nonneg_left hA.le (Nat.cast_nonneg K)]
    exact_mod_cast this
  · have gap : (z:ℝ)+1 ≤ w := by exact_mod_cast (show z+1 ≤ w by omega)
    linarith only [ap, hw.2, hl, small, mul_le_mul_of_nonneg_right gap mp.le]

lemma recAt (t : ℕ) (ht : 3 ≤ t) :
    a t = (a (t-1)+a (t-2)+a (t-3)) % t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_comm 3 n]
  exact a.eq_4 n

/-- Three small residues leave room for k unreduced additions. -/
lemma propagate (n k : ℕ) (small : ∀ i : ℕ, i ≤ 2 → 3^k*a (n+i+3) < n+3) :
    ∀ h : ℕ, 1 ≤ h → h ≤ k →
      a (n+5+h) = a (n+5+h-1)+a (n+5+h-2)+a (n+5+h-3) := by
  have bounds (h : ℕ) (hk : h ≤ k) :
      3^(k-h)*a (n+5+h) < n+3 ∧ 3^(k-h)*a (n+5+h-1) < n+3 ∧
      3^(k-h)*a (n+5+h-2) < n+3 ∧ (1 ≤ h →
        a (n+5+h) = a (n+5+h-1)+a (n+5+h-2)+a (n+5+h-3)) := by
    induction h with
    | zero => exact ⟨small 2 le_rfl, small 1 (by decide), small 0 (by decide), by omega⟩
    | succ h ih =>
      obtain ⟨A,B,C,_⟩ := ih (by omega)
      let p := 3^(k-(h+1))
      have pp : 1 ≤ p := by unfold p; exact Nat.one_le_pow _ _ (by decide)
      have pow : 3^(k-h) = p*3 := by
        rw [show k-h = k-(h+1)+1 by omega, pow_succ]
      rw [pow] at A B C
      let s := a (n+5+h)+a (n+5+h-1)+a (n+5+h-2)
      have b : p*s < n+3 := by unfold s; linarith only [A,B,C]
      have red : a (n+5+(h+1)) = s := by
        rw [recAt _ (by omega), show n+5+(h+1)-1 = n+5+h by omega,
          show n+5+(h+1)-2 = n+5+h-1 by omega, show n+5+(h+1)-3 = n+5+h-2 by omega]
        exact Nat.mod_eq_of_lt (show s < n+5+(h+1) by
          have : 1*s ≤ p*s := Nat.mul_le_mul_right s pp
          omega)
      rw [red, show n+5+(h+1)-1 = n+5+h by omega,
          show n+5+(h+1)-2 = n+5+h-1 by omega, show n+5+(h+1)-3 = n+5+h-2 by omega]
      refine ⟨b,?_,?_,fun _ => rfl⟩
      · change p * _ < _
        linarith only [A]
      · change p * _ < _
        linarith only [B]
  exact fun h hh hk => (bounds h hk).2.2.2 hh

lemma sufficient : H1 → H2 → OMA.R_oeis_a131971_R1_H2_R1.H2 := by
  rintro ⟨b,c,lo,hi,eq,approximation⟩ hit k _
  have pos : 0 < (3:ℕ)^k := by positivity
  obtain ⟨n,h⟩ := hit b c lo hi eq approximation (6*3^k) (by omega)
  refine ⟨n+5,by omega,propagate n k ?_⟩
  intro i hi
  obtain ⟨z,hl,hu⟩ := h i hi
  obtain ⟨w,hw⟩ := approximation (n+i)
  have bound := term_bound (n+i)
  have L := align _ _ (6*3^k) (c*b^(n+i)) z w bound (by omega)
    (by push_cast at hw ⊢; exact hw) (by push_cast at hl ⊢; exact hl) hu
  linarith only [L,hi,Nat.zero_le n]

lemma boundAt (m : ℕ) (hm : 3 ≤ m) : a m < m := by
  rw [recAt m hm]
  exact Nat.mod_lt _ (by omega)

lemma no_triple_zero (n : ℕ) : 0 < a n + a (n+1) + a (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : a n < n+3 := by
      by_cases l : 3 ≤ n
      · exact (boundAt _ l).trans (by omega)
      · interval_cases n <;> decide
    change 0 < a (n+1)+a (n+2)+a (n+3)
    by_cases b : a (n+1) + a (n+2) = 0
    · have u : a (n+2) + a (n+1) = 0 := by omega
      rw [a.eq_4 n,u,zero_add,Nat.mod_eq_of_lt h]
      omega
    · omega

lemma exponential (K : ℕ) : 12*K+12 ≤ 2^(4*K+4) := by
  induction K with
  | zero => decide
  | succ K ih =>
    rw [show 4*(K+1)+4 = 4*K+4+4 by omega, pow_add]
    omega

lemma interior (g k : ℕ) (hg : 2 ≤ g)
    (run : ∀ h : ℕ, 1 ≤ h → h ≤ k →
      a (g+h) = a (g+h-1)+a (g+h-2)+a (g+h-3))
    (K i : ℕ) (hi : i ≤ 2) (hk : 100+10*K ≤ k) :
    20000 < a (g+(31+i)) ∧ K*(a (g+(31+i))+10000) < g+(31+i) := by
  have first : 1 ≤ a (g+1) := by
    have nt := no_triple_zero (g-2)
    rw [show g-2+1 = g-1 by omega, show g-2+2 = g by omega] at nt
    rw [run 1 le_rfl (by omega),show g+1-1 = g by omega,
      show g+1-2 = g-1 by omega,show g+1-3 = g-2 by omega]
    omega
  have step (h : ℕ) (hh : h+1 ≤ k) : a (g+h) ≤ a (g+(h+1)) := by
    rw [run (h+1) (by omega) hh,show g+(h+1)-1 = g+h by omega]
    omega
  have growth (h j : ℕ) (endpt : h+2*j ≤ k) : 2^j * a (g+h) ≤ a (g+(h+2*j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      specialize ih (by omega)
      have st := step (h+2*j) (by omega)
      rw [pow_succ, mul_right_comm, run _ (by omega) endpt,
        show g+(h+2*(j+1))-1 = g+(h+2*j+1) by omega,
        show g+(h+2*(j+1))-2 = g+(h+2*j) by omega]
      omega
  have seed : 1 ≤ a (g+(1+i)) := by
    have s := step 1 (by omega)
    have t := step 2 (by omega)
    interval_cases i
    · exact first
    · exact first.trans s
    · exact (first.trans s).trans t
  have low : 20000 < a (g+(31+i)) := by
    have L := growth (1+i) 15 (by omega)
    rw [show 1+i+2*15 = 31+i by omega] at L
    omega
  refine ⟨low,?_⟩
  have L := growth (31+i) (4*K+4) (by omega)
  have last := L.trans_lt (boundAt _ (by omega))
  have lower := Nat.mul_le_mul_right (a (g+(31+i))) (exponential K)
  linarith only [last,lower,low,Nat.mul_le_mul_left K low.le,Nat.zero_le K]

/-- A long run supplies an interior triple which is large in absolute value
but small relative to the indices. Hence these returns are necessary too. -/
theorem equivalence : OMA.R_oeis_a131971_R1_H2_R1.H2 ↔ H2 := by
  refine ⟨?_,sufficient shadow⟩
  intro runs b c _ _ _ approx K _
  obtain ⟨g,hg,run⟩ := runs (100+10*K) (by omega)
  refine ⟨g+28,fun i hi => ?_⟩
  obtain ⟨z,hz⟩ := approx (g+28+i)
  obtain ⟨low,high⟩ := interior g _ hg run K i hi le_rfl
  rw [show g+(31+i) = g+28+i+3 by omega] at low high
  have L : (20000:ℝ) < a (g+28+i+3) := by exact_mod_cast low
  have U : (K:ℝ)*((a (g+28+i+3):ℝ)+10000) < ((g+28+i:ℕ):ℝ)+3 := by
    exact_mod_cast high
  rw [abs_le] at hz
  refine ⟨z,by linarith only [L,hz.2],?_⟩
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ ((g+28+i:ℕ):ℝ)+3)
  rw [mul_assoc,one_mul]
  linarith only [U,mul_le_mul_of_nonneg_left hz.1 (Nat.cast_nonneg K)]

theorem main : H1 → H2 → OMA.R_oeis_a131971_R1_H2_R1.H2 := sufficient


end OMA.R_oeis_a131971_R1_H2_R1_H2_R1

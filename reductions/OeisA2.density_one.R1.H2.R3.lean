import OMAReductions.R_OeisA2_density_one_R1

-- Reduction OeisA2.density_one.R1.H2.R3 of step OeisA2.density_one.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_OeisA2_density_one_R1_H2_R3

/-
## A feedback term for the expansion graph of the Kolakoski sequence

We measure the cost of a word by its length plus k times its discrepancy
(number of ones minus number of twos), with either sign of the latter.
Each input digit starts a block in the expansion graph. We charge part
of the cost of that input digit against the output block. This lets a
cycle have negative output cost if its own input cost is negative.

The infinite input word is also the output word. We first bound length
minus k times discrepancy by induction, then use that estimate to bound
length plus k times discrepancy. The strict multiplier inequality also
handles equality of the two prefix lengths. This gives both sides of
the density conjecture if the certificates exist at arbitrary precision.

The phase graph goes back to V. Chvátal, Notes on the
Kolakoski sequence (1993).
-- Source: https://users.encs.concordia.ca/~chvatal/93-84.pdf
The indexing of the recursive table follows @CharlesDardaman and @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d3a34c3650b511e01da7f62c48ea824b374ef22/proofs/OeisA2.density_one.R2.H2.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/OeisA2.density_one.R2.H2.R1.lean (via LTS Wiki)
-/
open OeisA2 Finset Filter

/-- At each depth, a prefix is a walk starting from vertex zero and
at most one partial output block. The weights include both length
and a signed multiple of discrepancy. -/
def H1 : Prop :=
  ∀ (k d : ℕ) (e : ℤ), (e = -1 ∨ e = 1) →
  ∀ T : ℕ → ℕ → ℕ × ℤ,
    (∀ i, T 0 i = (0, 1 + e*k*(if i%2=0 then 1 else -1))) →
    (∀ j i : ℕ,
      let x := T j i
      let y := T j (2*x.1 + i%2)
      T (j+1) (2*i) = (1-i%2+2*x.1,x.2) ∧
      T (j+1) (2*i+1) = (1-i%2+2*y.1,x.2+y.2)) →
    ∀ b : ℕ, ∃ a₀ ≤ b, ∃ s : ℕ → ℕ,
      s 0 = 0 ∧ (∀ j ≤ a₀, s j < 2^d) ∧
      (∀ j < a₀, s (j+1) = (T d (2*s j + (a (j+1)-1))).1) ∧
      (∑ j ∈ range a₀, (T d (2*s j + (a (j+1)-1))).2) ≤
        (b:ℤ) + e*k*(∑ j ∈ range b, if a (j+1)=1 then (1:ℤ) else -1) + (k:ℤ)*2^d

/-- Finite graph certificates. The right to charge a portion of the
input word's excess of ones can improve on the cycle bound for
unrestricted inputs. No information about the Kolakoski sequence
occurs in this hypothesis. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∃ m h B : ℤ, 0 ≤ h ∧ h < m ∧ 0 ≤ B ∧
    ∀ e : ℤ, (e = -1 ∨ e = 1) →
    ∃ (T : ℕ → ℕ → ℕ × ℤ) (V : ℕ → ℤ),
      (∀ i, T 0 i = (0, 1 + e*k*(if i%2=0 then 1 else -1))) ∧
      (∀ j i : ℕ,
        let x := T j i
        let y := T j (2*x.1 + i%2)
        T (j+1) (2*i) = (1-i%2+2*x.1,x.2) ∧
        T (j+1) (2*i+1) = (1-i%2+2*y.1,x.2+y.2)) ∧
      (∀ s < 2^d, 0 ≤ V s ∧ V s ≤ B) ∧
      ∀ i < 2^(d+1), V (i/2) + h*(1-(k:ℤ)*(if i%2=0 then 1 else -1)) ≤
        V (T d i).1 + m*(T d i).2

theorem absorb (m h C x y : ℤ) (hh : 0 ≤ h) (hm : h < m) (hc : 0 ≤ C)
    (link : h*y ≤ m*x+C) (prev : -C ≤ y ∨ y=x) : -C ≤ x := by
  by_contra! bad
  have neg : x < 0 := by omega
  have cmp : x ≤ y := by omega
  have p := mul_le_mul_of_nonneg_left cmp hh
  have q := mul_le_mul_of_nonpos_right (show h+1 ≤ m by omega) neg.le
  linarith

set_option maxHeartbeats 1300000 in
theorem affine (trace : H1) (cert : H2) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℤ, ∀ b : ℕ, (k:ℤ) * |∑ j ∈ range b, if a (j+1)=1 then (1:ℤ) else -1| ≤ b + C := by
  let D (b : ℕ) : ℤ := ∑ j ∈ range b, if a (j+1)=1 then (1:ℤ) else -1
  obtain ⟨d,m,h,B,hh,hm,hB,graphs⟩ := cert k hk
  let C := B + m*((k:ℤ)*2^d)
  have hp : 0 ≤ m := by omega
  have hc : 0 ≤ C := by unfold C; positivity
  have link (e : ℤ) (he : e = -1 ∨ e = 1) (b : ℕ) :
      ∃ r ≤ b, h*((r:ℤ) - k*D r) ≤ m*((b:ℤ) + e*k*D b) + C := by
    obtain ⟨T,V,base,step,pot,edge⟩ := graphs e he
    obtain ⟨r,hr,s,_,hs,walk,out⟩ := trace k d e he T base step b
    let i (j : ℕ) := 2*s j + (a (j+1)-1)
    have acc (n : ℕ) (hn : n ≤ r) :
        V (s 0) + h*((n:ℤ) - k*D n) ≤ V (s n) + m * ∑ j ∈ range n, (T d (i j)).2 := by
      induction n with
      | zero => simp [D]
      | succ j ih =>
        have hj : j < r := hn
        have ha := a_one_or_two (n:=j+1) (by omega)
        have hi : i j < 2^(d+1) := by
          have := hs j hj.le
          rw [pow_succ]
          unfold i
          omega
        have eq : i j % 2 = 0 ↔ a (j+1) = 1 := by unfold i; omega
        have u := edge (i j) hi
        rw [show i j / 2 = s j by unfold i; omega, if_congr eq rfl rfl,
          show (T d (i j)).1 = s (j+1) from (walk j hj).symm] at u
        have v := ih hj.le
        have add : D (j+1) = D j + (if a (j+1) = 1 then 1 else -1) := by
          unfold D
          rw [sum_range_succ]
        rw [add, sum_range_succ, Nat.cast_succ]
        linear_combination u + v
    have av := acc r le_rfl
    have ob : (∑ j ∈ range r, (T d (i j)).2) ≤ (b:ℤ) + e*k*D b + k*2^d := out
    refine ⟨r,hr,?_⟩
    unfold C
    linear_combination av + (pot (s 0) (hs 0 (Nat.zero_le r))).1 +
      (pot (s r) (hs r le_rfl)).2 + mul_le_mul_of_nonneg_left ob hp
  have below (b : ℕ) : -C ≤ (b:ℤ) - k*D b := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      obtain ⟨r,hr,l⟩ := link (-1) (Or.inl rfl) b
      rw [neg_one_mul,neg_mul,←sub_eq_add_neg] at l
      apply absorb m h C _ _ hh hm hc l
      rcases lt_or_eq_of_le hr with lt|eq
      · exact Or.inl (ih r lt)
      · exact Or.inr (by rw [eq])
  refine ⟨C,?_⟩
  intro b
  obtain ⟨r,hr,l⟩ := link 1 (Or.inr rfl) b
  rw [one_mul] at l
  have above := absorb m h C _ _ hh hm hc l (Or.inl (below r))
  change (k:ℤ) * |D b| ≤ b + C
  rw [←abs_of_nonneg (Nat.cast_nonneg k : (0:ℤ) ≤ k),←abs_mul,abs_le]
  constructor <;> linarith [below b]

-- Counting the official positive indices, keeping index zero separate.
-- Adapted from @drdedge's ncard_eq_disc_seq.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d3a34c3650b511e01da7f62c48ea824b374ef22/proofs/OeisA2.density_one.R2.H2.R1.H1.lean#L394-L423 (via LTS Wiki)
lemma count (b : ℕ) :
    2 * ((({n : ℕ | a n = 1} ∩ Set.Iio (b+1)).ncard : ℕ) : ℤ) - b =
      ∑ j ∈ range b, if a (j+1)=1 then (1:ℤ) else -1 := by
  have hs : ({n : ℕ | a n = 1} ∩ Set.Iio (b+1)).ncard =
      ((Finset.range (b+1)).filter (fun n => a n = 1)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext n; simp [Set.mem_Iio, Finset.mem_range, and_comm]
  rw [hs,card_filter,Nat.cast_sum,Finset.sum_range_succ',a_0]
  simp only [zero_ne_one, if_false, Nat.cast_zero, add_zero]
  rw [Finset.mul_sum]
  have h : (b:ℤ) = ∑ _j ∈ range b, (1:ℤ) := by simp
  rw [h,←sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> norm_num

theorem both (trace : H1) (cert : H2) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop,
      |({n : ℕ | a n = 1} : Set ℕ).partialDensity Set.univ b - 1/2| ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have kp : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have one : (1:ℝ) ≤ k*ε := ((div_lt_iff₀ he).mp hk).le
  obtain ⟨C,hC⟩ := affine trace cert k (by exact_mod_cast kp)
  obtain ⟨L,hL⟩ := exists_nat_gt ((C:ℝ)+k)
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop 0] with b bl bp
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  have hn := hC n
  rw [←count n] at hn
  let x := ({j : ℕ | a j = 1} ∩ Set.Iio (n+1)).ncard
  have bnd : (k:ℝ)*|2*(x:ℝ)-n| ≤ n+(C:ℝ) := by exact_mod_cast hn
  have hle : (C:ℝ)+k ≤ (n:ℝ)+1 := by
    rw [← Nat.cast_one (R:=ℝ),←Nat.cast_add]
    exact hL.le.trans (Nat.cast_le.mpr bl)
  have tol := mul_le_mul_of_nonneg_right one (by positivity : 0 ≤ (n:ℝ)+1)
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  change |(x:ℝ) / ((n+1:ℕ):ℝ) - 1/2| ≤ ε
  rw [Nat.cast_add,Nat.cast_one,abs_le]
  have pos : 0 < (n:ℝ)+1 := by positivity
  have left := mul_le_mul_of_nonneg_left (neg_le_abs (2*(x:ℝ)-n)) kp.le
  have right := mul_le_mul_of_nonneg_left (le_abs_self (2*(x:ℝ)-n)) kp.le
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ pos,←mul_le_mul_iff_right₀ kp]
    linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ pos,←mul_le_mul_iff_right₀ kp]
    linarith

theorem upper (trace : H1) (cert : H2) : OMA.R_OeisA2_density_one_R1.H1 := by
  intro ε he
  filter_upwards [both trace cert ε he] with b hb
  linarith [(abs_le.mp hb).2]

theorem main : H1 → H2 → OMA.R_OeisA2_density_one_R1.H2 := by
  intro trace cert ε he
  filter_upwards [both trace cert ε he] with b hb
  linarith [(abs_le.mp hb).1]

end OMA.R_OeisA2_density_one_R1_H2_R3

import OMAReductions.R_oeis_a290740_R1

/-!
# A finite difference formula for the weighted coefficients in OEIS A290740

Source: https://oeis.org/A290740 and George E. Andrews, The Bhargava-Adiga
Summation and Partitions, https://georgeandrews1.github.io/pdf/320.pdf.
The earlier desk notes of @theopavlove suggested telescoping the reciprocal
series. Here we work directly with formal coefficients and sum the defect
from a geometric tail by parts.

Fix N. Split the repeated odd factor of t1 into geometric layers j. In
degrees at most N, the layer series satisfy Fⱼ = Xʲ + (1-X^(2j+1)) Fⱼ₊₁.
Both terminal errors are kept until their coefficients are proved zero.
The defect G(j,s) from the coefficient of Xʲ/(1-X) vanishes for s < 3j+2.
Otherwise it is 1 + G(j+1,s) - G(j+1,s-2j-1).

Writing k = floor((N+1)/3), the unshifted contribution is k(k+1)/2.
Summation by parts leaves only floor((N-1)/5) boundary values in compress.
Projection to the first two indices turns the ordered triple count into a
square test on pairs with both indices at most sqrt(2N).

H1 is proved in transfer. H2 is the remaining integer inequality. The kernel
checks the first 31 indices. At N=31 a negative boundary value occurs, so
individual nonnegativity of the terms cannot be used for the tail.
-/

namespace OMA.R_oeis_a290740_R1_H2_R2
open OMA.S_oeis_a290740 PowerSeries Finset

lemma cancel (m : ℕ) :
    t1 m * ((∏ j ∈ range (m+1), (1 - X^(2*j+1))) * (1 - X^(2*m+1))) =
      (-1)^m * X^(m*(m+1)) := by
  unfold t1
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [map_prod]), mul_one]

lemma link (m : ℕ) :
    t1 (m+1) * (1-X^(2*(m+1)+1))^2 =
      -(X^(2*m+2) * (1-X^(2*m+1)) * t1 m) := by
  let d : PowerSeries ℚ := ∏ j ∈ range (m+1), (1-X^(2*j+1))
  have nz : d ≠ 0 := by
    intro h
    have he := congrArg constantCoeff h
    simp [d,map_prod] at he
  apply mul_right_cancel₀ nz
  have a := cancel (m+1)
  rw [prod_range_succ] at a
  have b := cancel m
  calc
    _ = (-1 : PowerSeries ℚ)^(m+1) * X^((m+1)*(m+1+1)) := by rw [← a]; unfold d; ring
    _ = -((X : PowerSeries ℚ)^(2*m+2) * ((-1 : PowerSeries ℚ)^m * X^(m*(m+1)))) := by
      rw [show (m+1)*(m+1+1) = (2*m+2)+m*(m+1) by ring,pow_add,pow_succ (-1)]
      ring
    _ = _ := by rw [← b]; unfold d; ring

lemma make_rows :
    ∃ U : ℕ → ℕ → PowerSeries ℚ,
      (∀ k m, U k m = X^(k*(2*m+1)) * ((1-X^(2*m+1)) * t1 m)) ∧
      (∀ k, U k 0 - U (k+1) 0 = X^k) ∧
      (∀ k m, U k (m+1) - U (k+1) (m+1) = -(X^(2*k+1) * U (k+1) m)) := by
  let U := fun k m => X^(k*(2*m+1)) * ((1-X^(2*m+1)) * t1 m)
  have diff (k m : ℕ) :
      U k m - U (k+1) m = X^(k*(2*m+1)) * (t1 m * (1-X^(2*m+1))^2) := by
    unfold U
    rw [add_mul,one_mul,pow_add]
    ring
  refine ⟨U,fun _ _ => rfl,?_,?_⟩
  · intro k
    have a := cancel 0
    norm_num [sq] at a
    rw [diff]
    norm_num [sq,a]
  · intro k m
    rw [diff,link]
    unfold U
    have pow : (X : PowerSeries ℚ)^(k*(2*(m+1)+1)) * X^(2*m+2) =
        X^(2*k+1)*X^((k+1)*(2*m+1)) := by
      rw [← pow_add,← pow_add,show k*(2*(m+1)+1)+(2*m+2) = 2*k+1+(k+1)*(2*m+1) by ring]
    linear_combination -((1-X^(2*m+1))*t1 m) * pow

lemma series_rows (N : ℕ) :
    ∃ f : ℕ → ℕ → ℚ,
      A290735 N = ∑ j ∈ range (N+1), f j N ∧
      (∀ j s, s < j → f j s = 0) ∧
      (∀ j s, s ≤ N → f j s - f (j+1) s =
        (if s = j then 1 else 0) -
        (if 2*j+1 ≤ s then f (j+1) (s-(2*j+1)) else 0)) := by
  obtain ⟨U,hu,base,step⟩ := make_rows
  let F := fun k => ∑ m ∈ range (N+1), U k m
  have van (k m s : ℕ) (lt : s < k*(2*m+1)) : coeff s (U k m) = 0 := by
    rw [hu,coeff_X_pow_mul',if_neg (by omega)]
  refine ⟨fun k s => coeff s (F k),?_,?_,?_⟩
  · unfold A290735 F
    simp only [map_sum]
    rw [sum_comm (s := range (N+1)) (t := range (N+1)) (f := fun j m => coeff N (U j m))]
    apply sum_congr rfl
    intro m _
    let v := fun k : ℕ => (X : PowerSeries ℚ)^(k*(2*m+1))*t1 m
    have row (k) : U k m = v k - v (k+1) := by
      unfold v
      rw [hu,add_mul,one_mul,pow_add]
      ring
    simp only [row,map_sub]
    rw [sum_range_sub' (fun i => coeff N (v i))]
    have z : coeff N (v (N+1)) = 0 := by
      unfold v
      rw [coeff_X_pow_mul',if_neg (by nlinarith)]
    simp [z,v]
  · intro j s sj
    dsimp only [F]
    rw [map_sum]
    exact sum_eq_zero fun m _ => van j m s (by nlinarith)
  · intro j s hs
    have identity : F j - F (j+1) =
        X^j - X^(2*j+1)*F (j+1) + X^(2*j+1)*U (j+1) N := by
      unfold F
      rw [← sum_sub_distrib, sum_range_succ', base]
      simp only [step,sum_neg_distrib,← mul_sum]
      rw [sum_range_succ]
      ring
    have z : coeff s (X^(2*j+1)*U (j+1) N) = 0 := by
      rw [coeff_X_pow_mul']
      split
      · exact van _ _ _ (by have := Nat.le_mul_of_pos_left (2*N+1) (by omega : 0 < j+1); omega)
      · rfl
    rw [← map_sub,identity,map_add,z,add_zero,map_sub,coeff_X_pow,coeff_X_pow_mul']

lemma table (N : ℕ) :
    let k := (N+1)/3
    let R := Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
      (fun i prev s => let j := k-1-i; if 3*j+2 ≤ s then 1+prev s-prev (s-(2*j+1)) else 0)
    let G := fun j : ℕ => R (k-j)
    (∀ j s : ℕ, s ≤ N → G j s = if 3*j+2 ≤ s then
      1 + G (j+1) s - G (j+1) (s-(2*j+1)) else 0) := by
  intro k R G j s hs
  unfold G
  by_cases l : j < k
  · rw [show k-j = k-1-j+1 by omega,show k-(j+1) = k-1-j by omega]
    change (if 3*(k-1-(k-1-j))+2 ≤ s then
      1+R (k-1-j) s-R (k-1-j) (s-(2*(k-1-(k-1-j))+1)) else 0) = _
    rw [show k-1-(k-1-j) = j by omega]
  · rw [if_neg (by unfold k at l; omega),show k-j = 0 by omega]
    rfl

lemma defect (N : ℕ) (G : ℕ → ℕ → ℤ) (row : (∀ j s : ℕ, s ≤ N → G j s = if 3*j+2 ≤ s then
      1 + G (j+1) s - G (j+1) (s-(2*j+1)) else 0)) :
    A290735 N = (N+1:ℚ) - ∑ j ∈ range (N+1), (G j N : ℚ) := by
  obtain ⟨f,total,van,diff⟩ := series_rows N
  have aux (k j : ℕ) (height : N < j+k) (s : ℕ) (hs : s ≤ N) :
      f j s = (if j ≤ s then 1 else 0) - (G j s : ℚ) := by
    induction k generalizing j s with
    | zero =>
      rw [van _ _ (by omega),row j s hs,if_neg (by omega),if_neg (by omega)]
      norm_num
    | succ k ih =>
      have eq := diff j s hs
      rw [ih (j+1) (by omega) s hs,ih (j+1) (by omega) _ (by omega)] at eq
      rw [row j s hs]
      by_cases l : 3*j+2 ≤ s
      · rw [if_pos l,if_pos (by omega)]
        rw [if_pos (by omega),if_neg (by omega),if_pos (by omega),if_pos (by omega)] at eq
        push_cast
        linarith
      · have z : G (j+1) s = 0 := by rw [row _ _ hs,if_neg (by omega)]
        have w : G (j+1) (s-(2*j+1)) = 0 := by rw [row _ _ (by omega),if_neg (by omega)]
        rw [z,w] at eq
        rw [if_neg l]
        split_ifs at * <;> first | omega | norm_num at *; linarith
  rw [total]
  calc
    _ = ∑ j ∈ range (N+1), ((1:ℚ) - G j N) := by
      apply sum_congr rfl
      intro j hj
      rw [aux (N+1) j (by omega) N le_rfl,if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]
    _ = _ := by simp [sum_sub_distrib]

lemma parts (f : ℕ → ℚ) (n : ℕ) :
    (∑ j ∈ range n, ((j:ℚ)+1)*(f j-f (j+1))) =
      (∑ j ∈ range n, f j) - n*f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    push_cast
    ring

lemma stair (k : ℕ) : 2*(∑ j ∈ range k, ((j:ℚ)+1)) = k*(k+1:ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast
    linarith

lemma compress (N : ℕ) (G : ℕ → ℕ → ℤ) (row : (∀ j s : ℕ, s ≤ N → G j s = if 3*j+2 ≤ s then
      1 + G (j+1) s - G (j+1) (s-(2*j+1)) else 0)) :
    2*A290735 N + (((N+1)/3:ℕ):ℚ)*((((N+1)/3:ℕ):ℚ)+1) =
      2*((N+1:ℚ) + ∑ j ∈ range ((N-1)/5), ((j:ℚ)+1)*G (j+1) (N-(2*j+1))) := by
  let k := (N+1)/3
  let l := (N-1)/5
  let F := fun j : ℕ => (G j N : ℚ)
  let W := fun j : ℕ => ((j:ℚ)+1)*G (j+1) (N-(2*j+1))
  have z : F k = 0 := by
    unfold F
    rw [row _ _ le_rfl,if_neg (by unfold k; omega)]
    simp
  have cut : (∑ j ∈ range k, F j) = ∑ j ∈ range (N+1), F j := by
    apply sum_subset (range_mono (by unfold k; omega))
    intro j _ out
    simp only [mem_range,k] at out
    unfold F
    rw [row _ _ le_rfl,if_neg (by omega)]
    simp
  have cut' : (∑ j ∈ range l, W j) = ∑ j ∈ range k, W j := by
    apply sum_subset (range_mono (by unfold l k; omega))
    intro j _ out
    simp only [mem_range,l] at out
    unfold W
    rw [row _ _ (by omega),if_neg (by omega)]
    simp
  have start := parts F k
  have step : (∑ j ∈ range k, ((j:ℚ)+1)*(F j-F (j+1))) =
      (∑ j ∈ range k, ((j:ℚ)+1)) - ∑ j ∈ range k, W j := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range,k] at hj
    unfold F W
    rw [row j N le_rfl,if_pos (by omega)]
    push_cast
    ring
  rw [step,z,mul_zero,sub_zero,cut,← cut'] at start
  rw [defect N G row]
  change 2*((N+1:ℚ) - ∑ j ∈ range (N+1), F j) + (k:ℚ)*(k+1) =
    2*((N+1:ℚ) + ∑ j ∈ range l, W j)
  linarith only [stair k,start]

lemma project (N : ℕ) :
    let tri := fun i : ℕ => i*(i+1)/2
    let r := range ((2*N).sqrt+1)
    let P := ((r ×ˢ r).filter (fun p =>
      let s := tri p.1 + tri p.2
      s ≤ N ∧ (8*(N-s)+1).sqrt^2 = 8*(N-s)+1)).card
    let u := range (N+1)
    ((u ×ˢ (u ×ˢ u)).filter (fun p =>
      tri p.1 + tri p.2.1 + tri p.2.2 = N)).card = P := by
  intro tri r P u
  have double (k : ℕ) : 2*tri k = k*(k+1) := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one k)
  have square (k : ℕ) : 8*tri k+1 = (2*k+1)*(2*k+1) := by
    nlinarith only [double k]
  have bound (k : ℕ) (h : tri k ≤ N) : k ∈ r ∧ k ∈ u := by
    have x : k*k ≤ 2*N := by nlinarith [double k]
    have y := Nat.le_sqrt.mpr x
    simp only [u,r,mem_range]
    constructor
    · omega
    · have : k ≤ tri k := by nlinarith [double k,Nat.le_self_pow (by decide : 2 ≠ 0) k]
      omega
  unfold P
  refine card_bij' (fun v _ => (v.1,v.2.1))
    (fun p _ => (p.1,p.2,(8*(N-(tri p.1+tri p.2))+1).sqrt/2)) ?_ ?_ ?_ ?_
  · rintro ⟨i,j,k⟩ h
    have eq : tri i + tri j + tri k = N := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(bound i (by omega)).1,(bound j (by omega)).1⟩,?_⟩
    dsimp only
    refine ⟨by omega,?_⟩
    rw [show N-(tri i+tri j) = tri k by omega,square,Nat.sqrt_eq,pow_two]
  · rintro ⟨i,j⟩ h
    obtain ⟨_,le,sq⟩ := mem_filter.mp h
    dsimp only at le sq ⊢
    let y := (8*(N-(tri i+tri j))+1).sqrt
    change y^2 = 8*(N-(tri i+tri j))+1 at sq
    have odd : y = 2*(y/2)+1 := by
      by_contra ne
      have even : y = 2*(y/2) := by omega
      have : y^2 = 4*(y/2)^2 := by nlinarith [congrArg (fun v : ℕ => v^2) even]
      omega
    have k : tri (y/2) = N-(tri i+tri j) := by
      have f := square (y/2)
      rw [← odd,← pow_two,sq] at f
      omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(bound i (by omega)).2,mem_product.mpr
      ⟨(bound j (by omega)).2,(bound (y/2) (by omega)).2⟩⟩,show tri i + tri j + tri (y/2) = N by omega⟩
  · rintro ⟨i,j,k⟩ h
    have eq : tri i + tri j + tri k = N := (mem_filter.mp h).2
    dsimp only
    rw [show N-(tri i+tri j) = tri k by omega,square,Nat.sqrt_eq,show (2*k+1)/2 = k by omega]
  · exact fun _ _ => rfl

def H1 : Prop := ∀ N : ℕ,
    let k := (N+1)/3
    let R := Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
      (fun i prev s => let j := k-1-i; if 3*j+2 ≤ s then 1+prev s-prev (s-(2*j+1)) else 0)
    let G := fun j : ℕ => R (k-j)
    2*A290735 N + (k:ℚ)*(k+1) =
      2*((N+1:ℚ) + ∑ j ∈ range ((N-1)/5), ((j:ℚ)+1)*(Int.cast (G (j+1) (N-(2*j+1))) : ℚ))

def H2 : Prop := ∀ N : ℕ, 31 ≤ N →
    let k := (N+1)/3
    let R := Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
      (fun i prev s => let j := k-1-i; if 3*j+2 ≤ s then 1+prev s-prev (s-(2*j+1)) else 0)
    let G := fun j : ℕ => R (k-j)
    let tri := fun i : ℕ => i*(i+1)/2
    let r := range ((2*N).sqrt+1)
    let P := ((r ×ˢ r).filter (fun p =>
      let s := tri p.1 + tri p.2
      s ≤ N ∧ (8*(N-s)+1).sqrt^2 = 8*(N-s)+1)).card
    (P:ℤ) + (k:ℤ)*(k+1) <
      2*((N+1:ℤ) + ∑ j ∈ range ((N-1)/5), ((j:ℤ)+1)*G (j+1) (N-(2*j+1)))

theorem transfer : H1 := by
  intro N
  let k := (N+1)/3
  let R := Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun i prev s => let j := k-1-i; if 3*j+2 ≤ s then 1+prev s-prev (s-(2*j+1)) else 0)
  let G := fun j : ℕ => R (k-j)
  exact compress N G (table N)

set_option maxHeartbeats 2000000 in
lemma initial : ∀ i : Fin 31,
    let N := i.val
    let k := (N+1)/3
    let R := Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
      (fun i prev s => let j := k-1-i; if 3*j+2 ≤ s then 1+prev s-prev (s-(2*j+1)) else 0)
    let G := fun j : ℕ => R (k-j)
    let tri := fun i : ℕ => i*(i+1)/2
    let r := range ((2*N).sqrt+1)
    let P := ((r ×ˢ r).filter (fun p =>
      let s := tri p.1 + tri p.2
      s ≤ N ∧ (8*(N-s)+1).sqrt^2 = 8*(N-s)+1)).card
    (P:ℤ) + (k:ℤ)*(k+1) <
      2*((N+1:ℤ) + ∑ j ∈ range ((N-1)/5), ((j:ℤ)+1)*G (j+1) (N-(2*j+1))) := by
  decide +kernel

lemma reformulate (N : ℕ) (G : ℕ → ℕ → ℤ) :
    let tri := fun i : ℕ => i*(i+1)/2
    let r := range ((2*N).sqrt+1)
    let P := ((r ×ˢ r).filter (fun p =>
      let s := tri p.1 + tri p.2
      s ≤ N ∧ (8*(N-s)+1).sqrt^2 = 8*(N-s)+1)).card
    let k := (N+1)/3
    let u := range (N+1)
    let T := ((u ×ˢ (u ×ˢ u)).filter
      (fun p => tri p.1 + tri p.2.1 + tri p.2.2 = N)).card
    2*A290735 N + (k:ℚ)*(k+1) =
      2*((N+1:ℚ) + ∑ j ∈ range ((N-1)/5), ((j:ℚ)+1)*G (j+1) (N-(2*j+1))) →
    ((T:ℚ) < 2*A290735 N ↔
      (P:ℤ) + (k:ℤ)*(k+1) <
        2*((N+1:ℤ) + ∑ j ∈ range ((N-1)/5), ((j:ℤ)+1)*G (j+1) (N-(2*j+1)))) := by
  intro tri r P k u T eq
  have h : T = P := project N
  rw [h,← add_lt_add_iff_right ((k:ℚ)*(k+1)),eq]
  norm_cast

theorem sufficient : H1 → H2 → OMA.R_oeis_a290740_R1.H2 := by
  intro first second N _
  let k := (N+1)/3
  let R := Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun i prev s => let j := k-1-i; if 3*j+2 ≤ s then 1+prev s-prev (s-(2*j+1)) else 0)
  let G := fun j : ℕ => R (k-j)
  by_cases l : 31 ≤ N
  · exact (reformulate N G (first N)).mpr (second N l)
  · exact (reformulate N G (first N)).mpr (initial ⟨N,by omega⟩)

theorem equivalence : OMA.R_oeis_a290740_R1.H2 ↔ H2 := by
  refine ⟨?_,sufficient transfer⟩
  intro bound N hn
  let k := (N+1)/3
  let R := Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun i prev s => let j := k-1-i; if 3*j+2 ≤ s then 1+prev s-prev (s-(2*j+1)) else 0)
  let G := fun j : ℕ => R (k-j)
  exact (reformulate N G (transfer N)).mp (bound N (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a290740_R1.H2 := sufficient


end OMA.R_oeis_a290740_R1_H2_R2
